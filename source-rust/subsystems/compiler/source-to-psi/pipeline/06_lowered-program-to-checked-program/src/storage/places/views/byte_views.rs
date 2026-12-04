//! A byte view borrows existing storage without creating ownership or access.
//! Authenticate that storage when lending an array or reading a descriptor;
//! check slice bounds against the descriptor measured immediately before use.

use super::super::{Shape, Storage};
use arena::IdTable;
use semantic_vocabulary::{
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_check_tables::{Checked, Construct, ProgramPoint};
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, Operation, OperationKind, StructuralAccess,
    StructuralArgument, StructuralMultiplicity, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

/// What a `WholeRepresentation` formation measured and how it scales.
pub(in crate::storage::places) struct RepresentationCount {
    pub(in crate::storage::places) source_length: ValueId,
    pub(in crate::storage::places) factor: u64,
    pub(in crate::storage::places) source_extent: terminal_semantics::CollectionExtent,
}

pub(in crate::storage::places) fn count_type() -> ScalarType {
    ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is valid"),
    )
}

pub(in crate::storage::places) fn is_plain_byte_element(
    element: &StructuralTypeDeclaration,
) -> bool {
    element.requires.is_empty()
        && element.scalar_restriction.is_none()
        && matches!(element.shape, StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
            if !integer.is_address()
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && integer.bits() == Some(8))
}

impl<'a> Storage<'a> {
    /// A byte read observes the descriptor immediately before the instruction.
    fn byte_operand_predicate(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &super::super::Lineage,
        operation: &Operation,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let concerns = Construct::Operation(operation.id);
        let (block, after) = self
            .graph
            .locate(terminal_check_tables::ProgramPoint::AfterOperation(
                operation.id,
            ))
            .map_err(crate::Unbound::Refused)?;
        let before = after.checked_sub(1).ok_or(crate::Unbound::Unsupported(
            "a byte observation has no instruction position",
        ))?;
        self.byte_source_at(
            references,
            tables,
            predicate,
            actual,
            concerns,
            (block, before),
        )
    }

    /// Retain a predicate result only when its subject has a stable meaning:
    /// literal truth, or this activation's shared input bytes. Other current
    /// contents cannot become a permanent equation across later writes.
    pub(in crate::storage::places) fn stable_byte_predicate_equation(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        operation: &Operation,
    ) -> Checked<Option<Proposition>> {
        let OperationKind::ByteSequencePredicate { operand, .. } = &operation.kind else {
            return Ok(None);
        };
        let concerns = Construct::Operation(operation.id);
        let Some(observation) = terminal_semantics::structural_effect_leaf_observation(operation)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
        else {
            return Ok(None);
        };
        let root_type = self.root_type(operand.source(), concerns)?;
        let Some(mut equation) = terminal_semantics::byte_predicate_equation(
            &observation,
            root_type,
            &self.module.types.structural_types,
        ) else {
            return Ok(None);
        };
        let Proposition::Equal(result, ScalarTerm::ByteSequencePredicate { predicate, .. }) =
            &mut equation
        else {
            return Ok(None);
        };
        let result = std::mem::replace(result, ScalarTerm::Boolean(false));
        let predicate = *predicate;
        let actual = self.argument(&self.byte_operand_argument(operand, concerns)?, concerns)?;
        let subject = match self
            .byte_operand_predicate(references, tables, predicate, &actual, operation)
        {
            Ok(subject) => subject,
            Err(crate::Unbound::Refused(refusal)) => return Err(refusal),
            Err(crate::Unbound::Unsupported(_) | crate::Unbound::Unproved(_)) => return Ok(None),
        };
        let stable = match &subject {
            ScalarTerm::Boolean(_) => true,
            ScalarTerm::ByteSequencePredicate { root, path, .. } if path.is_empty() => {
                terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.lowered.structural_parameters,
                    *root,
                )
                .is_some_and(|formal| formal.access == StructuralAccess::SharedBorrow)
            }
            _ => false,
        };
        Ok(stable.then_some(Proposition::Equal(result, subject)))
    }

    /// A byte read instantiates only elementwise consequences of its source
    /// predicate. UTF-8 alone supplies no bound of 127 on an individual byte.
    pub(in crate::storage::places) fn byte_read_predicate_premises(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        use semantic_vocabulary::{ByteSequencePredicate, IntegerSign, IntegerType, IntegerValue};
        let source = match &operation.kind {
            OperationKind::ByteSequenceRead { source, .. } => source.clone(),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            } => {
                let mut path = path.clone();
                let root = self.root_type(*source, Construct::Operation(operation.id))?;
                let declaration = terminal_semantics::projected_field_declaration(
                    self.types.iter(),
                    root,
                    &path,
                    *field,
                )
                .ok_or_else(|| {
                    self.foreign(
                        Construct::Operation(operation.id),
                        "a byte read names no declared field",
                    )
                })?;
                path.push(StructuralPathSegment::Field(declaration.identity));
                StructuralArgument {
                    place: *source,
                    path,
                    access: StructuralAccess::SharedBorrow,
                }
            }
            _ => return Ok(Vec::new()),
        };
        let concerns = Construct::Operation(operation.id);
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a byte read has no scalar result"))?;
        if result.scalar_type != ScalarType::Integer(byte) {
            return Err(self.foreign(concerns, "a byte read has another result carrier"));
        }
        let actual = self.argument(&source, concerns)?;
        let mut premises = Vec::new();
        for (predicate, bound, lower) in [
            (ByteSequencePredicate::AsciiOnly, 127u8, false),
            (ByteSequencePredicate::NoNul, 1u8, true),
        ] {
            let condition = match self
                .byte_operand_predicate(references, tables, predicate, &actual, operation)
            {
                Ok(term) => term,
                Err(crate::Unbound::Refused(refused)) => return Err(refused),
                Err(_) => {
                    let mut required = terminal_psi::ByteSequencePredicateSet::EMPTY;
                    required.insert(predicate);
                    if !terminal_semantics::byte_sequence_argument_predicates(
                        self.module,
                        self.lowered,
                        &source,
                    )
                    .is_some_and(|known| known.implies(required))
                    {
                        continue;
                    }
                    ScalarTerm::Boolean(true)
                }
            };
            let read = ScalarTerm::value(result.id, result.scalar_type);
            let limit = ScalarTerm::integer(byte, IntegerValue::Unsigned(u128::from(bound)))
                .expect("a byte bound is representable");
            let consequence = if lower {
                Proposition::LessOrEqual(limit, read)
            } else {
                Proposition::LessOrEqual(read, limit)
            };
            premises.push(Proposition::Implication {
                premise: Box::new(Proposition::Equal(condition, ScalarTerm::Boolean(true))),
                conclusion: Box::new(consequence),
            });
        }
        Ok(premises)
    }

    pub(in crate::storage::places) fn byte_shape(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<StructuralTypeShape> {
        let root = self.root_type(root, concerns)?;
        terminal_semantics::runtime_structural_path_tip(self.type_index, root, path)
            .map(|declaration| declaration.shape.clone())
            .or_else(|| {
                terminal_semantics::runtime_structural_field(self.type_index, root, path)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .map(StructuralTypeShape::ByteSequence)
            })
            .ok_or_else(|| {
                self.unsupported(concerns, "a byte view without its exact descriptor type")
            })
    }

    /// A slice call borrows the array's real storage. Formation and normal
    /// return use the same rule, so the callee cannot establish a stronger
    /// array type or gain authority that its caller did not lend.
    pub(in crate::storage::places) fn byte_array_presentation(
        &self,
        argument: &StructuralArgument,
        parameter: &terminal_psi::StructuralParameterDeclaration,
        concerns: Construct,
    ) -> Checked<bool> {
        let actual_type = self.root_type(argument.place, concerns)?;
        let Some(selected) = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            actual_type,
            &argument.path,
        ) else {
            return Ok(false);
        };
        let (
            terminal_psi::StructuralTypeShape::FixedArray { element, .. },
            terminal_psi::StructuralTypeShape::ByteSequence(_),
        ) = (
            &selected.shape,
            &self.declaration(parameter.structural_type, concerns)?.shape,
        )
        else {
            return Ok(false);
        };
        let backing =
            self.collection_backing_source(argument, parameter.position, Some(*element), concerns)?;
        if terminal_semantics::fixed_byte_array_loan(
            self.types.iter(),
            self.module.types.structural_domains.iter(),
            &backing,
            argument,
            parameter,
        )
        .is_none()
        {
            return Err(self.unsupported(
                concerns,
                "an array loan without byte-view type, extent and qualification correspondence",
            ));
        }
        Ok(true)
    }

    /// A call and a new view can borrow the same array. Check its original
    /// input or result here before either route decides how to carry the view.
    fn collection_backing_source(
        &self,
        argument: &StructuralArgument,
        position: u32,
        erased_element: Option<semantic_vocabulary::StructuralTypeId>,
        concerns: Construct,
    ) -> Checked<std::borrow::Cow<'_, terminal_psi::StructuralParameterDeclaration>> {
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(argument.place, concerns)?,
            &argument.path,
        )
        .ok_or_else(|| self.foreign(concerns, "array backing lost its typed storage path"))?;
        let backing =
            terminal_semantics::structural_argument_source(self.lowered, argument.place, position)
                .ok_or_else(|| {
                    self.foreign(concerns, "an array loan lost its actual root contract")
                })?;
        let unclaimed = !self
            .lowered
            .entry_claims
            .iter()
            .any(|claim| claim.input == argument.place)
            && !self
                .lowered
                .content_entry_claims
                .iter()
                .any(|claim| claim.input.root == argument.place)
            && self
                .lowered
                .producing_operation(argument.place)
                .is_none_or(|(operation, _)| {
                    operation.result.as_structural().is_some_and(|result| {
                        result.claims.is_empty() && result.qualification_establishments.is_empty()
                    })
                });
        let element_admitted = match erased_element {
            Some(element) => {
                self.declared_requires(element).is_some_and(<[_]>::is_empty)
                    && self
                        .declaration(element, concerns)?
                        .scalar_restriction
                        .is_none()
            }
            None => true,
        };
        if !unclaimed
            || !self
                .declared_requires(selected.id)
                .is_some_and(<[_]>::is_empty)
            || !element_admitted
        {
            return Err(self.unsupported(
                concerns,
                "an array view without plain element storage and unclaimed backing",
            ));
        }
        Ok(backing)
    }

    /// Forming a view retains the array's storage and creates a descriptor;
    /// the separate loan judgment still checks authority and the view's lifetime.
    pub(in crate::storage::places) fn array_view_formation(
        &self,
        operation: &Operation,
    ) -> Checked<terminal_semantics::CollectionExtent> {
        use terminal_psi::{ElementViewRegion, StructuralPathQualification};
        let concerns = Construct::Operation(operation.id);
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
            _ => return Err(self.foreign(concerns, "array view has no formation operation")),
        };
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "array view has no descriptor result"))?;
        let whole_representation = matches!(region, ElementViewRegion::WholeRepresentation { .. });
        // byte_views.md: `WholeRepresentation` "supplies no mutable access".
        if whole_representation && access != StructuralAccess::SharedBorrow {
            return Err(self.unsupported(
                concerns,
                "an exclusive whole-representation view without establishment and handback evidence",
            ));
        }
        if destination != result.place
            || source.access != access
            || !(region == ElementViewRegion::WholeCollection || whole_representation)
            || result.multiplicity != multiplicity
            || !result.qualifications.is_empty()
            || (whole_representation && !result.projected_qualifications.is_empty())
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || !self
                .declared_requires(result.structural_type)
                .is_some_and(<[_]>::is_empty)
            || self
                .declaration(result.structural_type, concerns)?
                .scalar_restriction
                .is_some()
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "array view changes its descriptor type, access or ownership",
            ));
        }
        // A `u8` array forms its borrowed byte descriptor; another element
        // type forms an `ElementView` naming that exact element declaration
        // (byte_views.md, "Collection view establishment"). Both accesses use
        // the same exact backing judgment; the loan checker separately proves
        // that an exclusive formation has no competing live borrower.
        let typed = match self.declaration(result.structural_type, concerns)?.shape {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(declared),
            }) if declared == access => false,
            StructuralTypeShape::ElementView {
                element: declared,
                access: Some(declared_access),
            } if declared == element && declared_access == access => true,
            _ => {
                return Err(self.foreign(
                    concerns,
                    "array view changes its descriptor type, access or ownership",
                ));
            }
        };
        if whole_representation {
            return self
                .representation_count(operation)
                .map(|count| count.source_extent);
        }
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(source.place, concerns)?,
            &source.path,
        )
        .ok_or_else(|| self.foreign(concerns, "array view lost its captured storage"))?;
        let backing =
            terminal_semantics::collection_backing(self.types.iter(), selected.id, element)
                .ok_or_else(|| {
                    self.foreign(concerns, "collection view changes its element type")
                })?;
        // The element's own defaults follow its declared identity through a
        // typed view. A byte descriptor exposes a different account of storage.
        let keeps_element = typed
            && matches!(
                selected.shape,
                StructuralTypeShape::ElementView { element: actual, .. }
                    | StructuralTypeShape::FixedArray { element: actual, .. } if element == actual
            );
        let actual = self.collection_backing_source(
            source,
            0,
            (!keeps_element).then_some(element),
            concerns,
        )?;
        let (whole, projected) = StructuralPathQualification::select_restorable(
            &actual.qualifications,
            &actual.projected_qualifications,
            &source.path,
        )
        .ok_or_else(|| {
            self.unsupported(
                concerns,
                "a collection view cannot discard an enclosing qualification",
            )
        })?;
        // A shared byte view observes the qualified backing without moving
        // its default or granting it to the descriptor. The storage windows
        // still require that backing's predicates at this read. A typed
        // window separately transports the domains below every element.
        let shared_predicate_backing = access == StructuralAccess::SharedBorrow
            && !typed
            && whole.iter().all(|id| {
                self.module
                    .types
                    .structural_domains
                    .binary_search_by_key(id, |domain| domain.id)
                    .ok()
                    .and_then(|index| self.module.types.structural_domains.get(index))
                    .is_some_and(|domain| {
                        domain.carrier == selected.id && domain.is_pure_predicate()
                    })
            });
        if (!whole.is_empty() && !shared_predicate_backing)
            || projected
                .iter()
                .any(|row| !typed || !row.is_element_membership())
            || !actual.additional_input_qualifications.is_empty()
        {
            return Err(self.unsupported(
                concerns,
                "collection view cannot preserve these backing qualifications",
            ));
        }
        if backing.storage == terminal_semantics::CollectionStorage::Borrowed {
            if !self.storage_access(source.place, &source.path, concerns, access)?
                || !terminal_semantics::descriptor_reborrow_shapes_match(
                    &selected.shape,
                    source.access,
                    Some(access),
                    &self.declaration(result.structural_type, concerns)?.shape,
                    access,
                )
            {
                return Err(self.unsupported(
                    concerns,
                    "collection view needs its exact plain backing and access",
                ));
            }
            return Ok(backing.extent);
        }
        if !matches!(selected.shape, StructuralTypeShape::FixedArray { element: actual, .. } if actual == element)
        {
            return Err(self.foreign(concerns, "array view changes its element type"));
        }
        if matches!(
            backing.extent,
            terminal_semantics::CollectionExtent::Parameter { .. }
                | terminal_semantics::CollectionExtent::Application(_)
        ) {
            let is_byte = is_plain_byte_element(self.declaration(element, concerns)?);
            if typed == is_byte
                || source.path.iter().any(|segment| {
                    matches!(
                        segment,
                        terminal_psi::StructuralPathSegment::FixedRange { .. }
                            | terminal_psi::StructuralPathSegment::AllElements
                            | terminal_psi::StructuralPathSegment::RepresentationView { .. }
                    )
                })
            {
                return Err(self.unsupported(
                    concerns,
                    "symbolic collection view needs its exact whole backing and element descriptor",
                ));
            }
            // The selected array itself is the complete backing. A symbolic
            // extent has no closed byte window to manufacture or enumerate.
            return Ok(backing.extent);
        }
        let window = if typed {
            // A typed view of a raw byte array would hide the byte
            // descriptor that its element identity requires.
            if terminal_semantics::fixed_byte_extent(self.types.iter(), selected.id).is_some() {
                return Err(self.foreign(concerns, "a byte array forms a typed element view"));
            }
            terminal_semantics::fixed_collection_storage_window(
                self.types.iter(),
                actual.structural_type,
                &source.path,
            )
        } else {
            // Explicit descriptor establishment can retain a real empty
            // collection. The raw-call presentation helper separately needs
            // nonempty byte backing and must not decide this operation.
            terminal_semantics::fixed_collection_storage_window(
                self.types.iter(),
                actual.structural_type,
                &source.path,
            )
            .filter(|window| {
                terminal_semantics::fixed_byte_extent(self.types.iter(), selected.id)
                    == Some(window.backing_length)
            })
        }
        .ok_or_else(|| {
            self.unsupported(
                concerns,
                "internal compiler error: array view is missing its whole-array storage scope",
            )
        })?;
        if window.backing_path != source.path
            || window.offset != 0
            || window.length != window.backing_length
        {
            return Err(self.unsupported(
                concerns,
                "array view needs its whole plain backing without qualification loss",
            ));
        }
        Ok(terminal_semantics::CollectionExtent::Fixed(window.length))
    }

    /// A `WholeRepresentation` view re-views the complete captured window of
    /// an existing shared descriptor (byte_views.md, "Collection view
    /// establishment"). The shared geometry judgment decides tiling for
    /// every element layout: both elements have total, padding-free
    /// representations, the target's size divides the source's, and the
    /// target needs no stronger alignment. The captured `source_length` must
    /// be this exact descriptor's measurement directly before the formation,
    /// so the scaled count names the window the view keeps. The returned
    /// `source_extent` is the source descriptor's own extent, never the
    /// re-view's count; `extent_contents` scales it.
    ///
    /// Only a borrowed descriptor is re-viewed here: an inline array has no
    /// captured length observation to authenticate.
    pub(in crate::storage::places) fn representation_count(
        &self,
        operation: &Operation,
    ) -> Checked<RepresentationCount> {
        use terminal_psi::ElementViewRegion;
        let concerns = Construct::Operation(operation.id);
        let OperationKind::EstablishElementView {
            source,
            element,
            region: region @ ElementViewRegion::WholeRepresentation { source_length, .. },
            ..
        } = &operation.kind
        else {
            return Err(self.foreign(
                concerns,
                "a whole-representation count requested for another operation",
            ));
        };
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(source.place, concerns)?,
            &source.path,
        )
        .ok_or_else(|| self.foreign(concerns, "a re-view lost its captured source"))?;
        let Some(terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
            backing,
            source: source_layout,
            target: target_layout,
        }) = terminal_semantics::element_view_shape_region_geometry(
            self.types.iter(),
            &selected.shape,
            *element,
            *region,
            source.access,
        )
        else {
            return Err(self.unsupported(
                concerns,
                "a whole-representation view whose target elements do not exactly tile its source elements",
            ));
        };
        let StructuralTypeShape::ElementView {
            element: source_element,
            ..
        } = selected.shape
        else {
            return Err(self.unsupported(
                concerns,
                "a whole-representation view needs a readable borrowed source view",
            ));
        };
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "a whole-representation view lost its result"))?;
        let result_type = self.declaration(result.structural_type, concerns)?;
        let element_type = self.declaration(*element, concerns)?;
        // Physical leaves determine tiling, but a byte descriptor still names
        // the canonical byte element rather than any one-byte record wrapper.
        if terminal_semantics::collection_backing(
            [result_type, element_type].into_iter(),
            result_type.id,
            element_type.id,
        )
        .is_none()
        {
            return Err(self.foreign(concerns, "a byte view re-views elements that are not bytes"));
        }
        let actual = self.collection_backing_source(source, 0, Some(source_element), concerns)?;
        if !self
            .declared_requires(*element)
            .is_some_and(<[_]>::is_empty)
            || self
                .declaration(*element, concerns)?
                .scalar_restriction
                .is_some()
        {
            return Err(self.unsupported(
                concerns,
                "an array view without plain element storage and unclaimed backing",
            ));
        }
        let (whole, projected) = terminal_psi::StructuralPathQualification::select_restorable(
            &actual.qualifications,
            &actual.projected_qualifications,
            &source.path,
        )
        .ok_or_else(|| {
            self.unsupported(
                concerns,
                "a collection view cannot discard an enclosing qualification",
            )
        })?;
        if !whole.is_empty()
            || !projected.is_empty()
            || !actual.additional_input_qualifications.is_empty()
        {
            return Err(self.unsupported(
                concerns,
                "collection view needs its whole plain backing without qualification loss",
            ));
        }
        if backing.storage != terminal_semantics::CollectionStorage::Borrowed
            || !self.storage_access(
                source.place,
                &source.path,
                concerns,
                StructuralAccess::SharedBorrow,
            )?
        {
            return Err(self.unsupported(
                concerns,
                "a whole-representation view needs a readable borrowed source view",
            ));
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let measured = after
            .checked_sub(2)
            .and_then(|position| self.block(block).ok()?.operations.get(position))
            .is_some_and(|measurement| {
                matches!(&measurement.kind,
                    OperationKind::ElementViewLength { source: measured }
                    | OperationKind::ByteSequenceLength { source: measured }
                        if terminal_semantics::same_descriptor_coordinate(measured, source))
                    && measurement.result.scalar_ref().is_some_and(|result| {
                        result.id == *source_length && result.scalar_type == count_type()
                    })
            });
        if !measured {
            return Err(self.unsupported(
                concerns,
                "a whole-representation view whose source length is not its view's measurement directly before it",
            ));
        }
        let factor = source_layout
            .size
            .checked_div(target_layout.size)
            .filter(|factor| *factor != 0)
            .ok_or_else(|| self.foreign(concerns, "a re-view has no tiling factor"))?;
        Ok(RepresentationCount {
            source_length: *source_length,
            factor,
            source_extent: backing.extent,
        })
    }

    /// The obligation a `WholeRepresentation` view owns: its converted count
    /// `source_length * factor` fits `u64` (byte_views.md: "A separate
    /// obligation proves the converted count fits `u64`").
    pub(in crate::storage::places) fn representation_count_goal(
        &self,
        operation: &Operation,
    ) -> Checked<Proposition> {
        self.array_view_formation(operation)?;
        let count = self.representation_count(operation)?;
        terminal_semantics::whole_representation_count_goal(count.source_length, count.factor)
            .ok_or_else(|| {
                self.foreign(
                    Construct::Operation(operation.id),
                    "a re-view has no canonical count goal",
                )
            })
    }

    /// The views observed by the two existing pure byte operations. This
    /// roster drives both storage reads and their exact measurement checks.
    pub(in crate::storage::places) fn byte_observation_operands<'op>(
        &self,
        operation: &'op Operation,
    ) -> Checked<[Option<&'op terminal_psi::control_flow::ByteSequenceOperand>; 2]> {
        match &operation.kind {
            OperationKind::ByteSequenceEqual { left, right } => Ok([Some(left), Some(right)]),
            OperationKind::ByteSequencePredicate { operand, .. } => Ok([Some(operand), None]),
            _ => Err(self.foreign(
                Construct::Operation(operation.id),
                "byte observations requested for another operation",
            )),
        }
    }

    /// Byte equality and predicates observe current bytes and store nothing.
    /// Every operand still owes its own readable descriptor and directly
    /// preceding length observation; a known Boolean never waives either.
    pub(in crate::storage::places) fn observed_byte_views(
        &self,
        operation: &Operation,
    ) -> Checked<()> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        let concerns = Construct::Operation(operation.id);
        let operands = self.byte_observation_operands(operation)?;
        if operation.result.scalar_ref().is_none_or(|result| {
            result.scalar_type != ScalarType::Boolean || result.qualifications != Default::default()
        }) {
            return Err(self.foreign(concerns, "a byte observation must produce a plain bool"));
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let operations = &self.block(block)?.operations;
        let count = operands.iter().flatten().count();
        for (ordinal, operand) in operands.into_iter().flatten().enumerate() {
            let actual = self.byte_operand_argument(operand, concerns)?;
            if actual.access != StructuralAccess::SharedBorrow {
                return Err(self.unsupported(concerns, "a byte observation without shared access"));
            }
            self.readable_byte_view(operation, actual.place, &actual.path)?;
            // `after` counts this operation. There is one measurement per
            // operand, in order, and no operation between them and the read.
            let measured = after.checked_sub(count + 1 - ordinal)
                .and_then(|position| operations.get(position))
                .is_some_and(|measurement| {
                    let same = match (operand, &measurement.kind) {
                        (ByteSequenceOperand::Whole { source, .. }, OperationKind::ByteSequenceLength { source: observed }) => source == observed,
                        (ByteSequenceOperand::Field { source, field, .. }, OperationKind::StructuralByteSequenceFieldLength { source: root, path, field: observed }) => source.place == *root && source.path == *path && field == observed,
                        _ => false,
                    };
                    same && measurement.result.scalar_ref().is_some_and(|result| {
                        result.id == operand.length()
                            && matches!(result.scalar_type, ScalarType::Integer(integer)
                                if Ok(integer) == semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64))
                    })
                });
            if !measured {
                return Err(self.unsupported(concerns, "a byte observation whose length is not its view's measurement directly before it"));
            }
        }
        Ok(())
    }

    /// A rank observes one descriptor binding at a specified block cut.
    /// Payload-only calls may keep that binding; replacement and unresolved
    /// overlapping writes may not reuse its earlier observation.
    pub(crate) fn rank_descriptor_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
    ) -> Checked<bool> {
        self.rank_storage_kept(references, source, block, from, until, true)
    }

    /// A rank observes one scalar field at a specified block cut. Any write to
    /// that field, its enclosing place, or a reference-bearing prefix invalidates
    /// reusing its earlier observation.
    pub(crate) fn rank_scalar_field_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
    ) -> Checked<bool> {
        self.rank_storage_kept(references, source, block, from, until, false)
    }

    fn rank_storage_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
        extent: bool,
    ) -> Checked<bool> {
        let concerns = Construct::Block(block);
        let raw = self.argument(source, concerns)?;
        let access = self.backing_access(references, &raw, block, from, concerns)?;
        let observed = access.storage;
        let prefixes = access.pointers;
        let leaf = extent.then(|| {
            let mut leaf = observed.place.clone();
            leaf.segments
                .push(terminal_check_tables::bindings::Segment::Extent);
            leaf
        });
        for row in &self.log {
            if row.block != block || row.position <= from || row.position > until {
                continue;
            }
            if prefixes
                .iter()
                .any(|prefix| crate::places::overlap(&self.field_overlaps, &row.backing, prefix))
            {
                return Ok(false);
            }
            if crate::places::overlap(&self.field_overlaps, &row.backing, &observed) {
                let preserved = match &leaf {
                    Some(leaf) => self.call_preserves_extent(
                        references,
                        super::super::Asked::Contents(leaf),
                        row,
                        concerns,
                    )?,
                    None => false,
                };
                if !preserved {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Both forms describe one readable operand. Field IDs are resolved by
    /// the same declared-carrier owner used for field reads and measurements.
    pub(in crate::storage::places) fn byte_operand_argument(
        &self,
        operand: &terminal_psi::control_flow::ByteSequenceOperand,
        concerns: Construct,
    ) -> Checked<StructuralArgument> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        let source = operand.argument();
        if source.access != StructuralAccess::SharedBorrow {
            return Err(self.unsupported(concerns, "a byte comparison without shared read access"));
        }
        match operand {
            ByteSequenceOperand::Whole { source, .. } => Ok(source.clone()),
            ByteSequenceOperand::Field { source, field, .. } => {
                self.byte_field_argument(source.place, &source.path, *field, concerns)
            }
        }
    }

    /// A field operation carries a local field ID beside its enclosing path.
    /// Resolve that ID only in the selected carrier before using the ordinary
    /// descriptor access and observation rules.
    pub(in crate::storage::places) fn byte_field_argument(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: semantic_vocabulary::StructuralFieldId,
        concerns: Construct,
    ) -> Checked<StructuralArgument> {
        let carrier = self.stored_at(root, path, concerns)?;
        let fields = match self.shape(&carrier, concerns)? {
            Shape::Typed(owner) => self.declaration(owner, concerns)?.shape.direct_fields(),
            Shape::Payload(case) => Some(case.fields.as_slice()),
            _ => None,
        }
        .ok_or_else(|| self.foreign(concerns, "a byte field has no record or payload carrier"))?;
        let field = fields
            .iter()
            .find(|candidate| candidate.id == field)
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a byte field is not declared by its selected carrier",
                )
            })?;
        if field.field_type.byte_sequence_carrier().is_none() {
            return Err(self.foreign(concerns, "a byte field has another carrier"));
        }
        let mut path = path.to_vec();
        path.push(StructuralPathSegment::Field(field.identity));
        Ok(StructuralArgument {
            place: root,
            path,
            access: StructuralAccess::SharedBorrow,
        })
    }

    pub(in crate::storage::places) fn readable_byte_view(
        &self,
        operation: &Operation,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let shape = self.byte_shape(root, path, concerns)?;
        let readable = matches!(
            shape,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None
                    | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            })
        );
        if !readable
            || !self.storage_access(root, path, concerns, StructuralAccess::SharedBorrow)?
        {
            return Err(self.unsupported(
                concerns,
                "a byte read without a readable descriptor occurrence",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn writable_byte_view(
        &self,
        operation: &Operation,
        destination: &StructuralArgument,
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let root = destination.place;
        let path = &destination.path;
        let source = terminal_semantics::structural_argument_source(self.lowered, root, 0)
            .ok_or_else(|| {
                self.foreign(concerns, "a byte store lost its descriptor declaration")
            })?;
        let mutable = match self.byte_shape(root, path, concerns)? {
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ) => true,
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
            ) => path.is_empty(),
            _ => false,
        };
        if destination.access != StructuralAccess::MutableBorrow
            || !mutable
            || !self.storage_access(root, path, concerns, StructuralAccess::MutableBorrow)?
            || source.access == StructuralAccess::Owned
                && source.multiplicity != StructuralMultiplicity::Affine
            || !source.qualifications.is_empty()
            || !source.projected_qualifications.is_empty()
            || !source.additional_input_qualifications.is_empty()
            || !self
                .declared_requires(source.structural_type)
                .is_some_and(<[_]>::is_empty)
        {
            return Err(self.unsupported(
                concerns,
                "a byte store without an unqualified exclusive descriptor",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn subslice(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
    ) -> Checked<()> {
        let (source, typed) = match &operation.kind {
            OperationKind::ByteSequenceSubslice { source, .. } => (source, false),
            OperationKind::ElementViewSubslice { source, .. } => (source, true),
            _ => unreachable!(),
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "a subslice has no descriptor result"))?;
        let destination = &self.declaration(result.structural_type, concerns)?.shape;
        let access = terminal_semantics::descriptor_results::descriptor_value_access(
            self.types.iter(),
            result.structural_type,
            result.multiplicity,
        )
        .filter(|access| {
            matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
        })
        .ok_or_else(|| self.foreign(concerns, "a subslice has no descriptor permission"))?;
        let multiplicity = if access == StructuralAccess::MutableBorrow {
            StructuralMultiplicity::Affine
        } else {
            StructuralMultiplicity::Unrestricted
        };
        if result.multiplicity != multiplicity
            || !result.qualifications.is_empty()
            || (!typed && !result.projected_qualifications.is_empty())
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "a subslice must produce its declared descriptor with the requested access and ownership",
            ));
        }
        let selected = self.byte_shape(source.place, &source.path, concerns)?;
        let element = match selected {
            StructuralTypeShape::ElementView { element, .. } if typed => Some(element),
            _ => None,
        };
        let is_descriptor = |shape: &StructuralTypeShape| {
            if typed {
                matches!(
                    shape,
                    StructuralTypeShape::ElementView {
                        element: selected,
                        access: declared,
                    } if Some(*selected) == element && declared.is_none_or(|declared| access.admits_referent(declared))
                )
            } else {
                matches!(shape, StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView { access: declared })
                    if declared.is_none_or(|declared| access.admits_referent(declared)))
            }
        };
        if !is_descriptor(&selected)
            || !is_descriptor(destination)
            || source.access != access
            || !self.storage_access(source.place, &source.path, concerns, access)?
            || !terminal_semantics::descriptor_reborrow_shapes_match(
                &selected,
                source.access,
                Some(access),
                destination,
                access,
            )
        {
            return Err(self.unsupported(
                concerns,
                "a subslice without matching source and result access",
            ));
        }
        self.authenticated_view_backing(
            references,
            operation,
            source,
            typed,
            element,
            access,
            &is_descriptor,
        )?;
        // Storage::uses separately proves the selected descriptor is available
        // on every arrival; the descriptor graph above identifies its backing.
        if !matches!(
            self.shape(&self.argument(source, concerns)?, concerns)?,
            Shape::Typed(_) | Shape::View
        ) {
            return Err(self.foreign(concerns, "a subslice source is not a descriptor"));
        }
        Ok(())
    }

    /// Every arrival of the view `source` reaches backing this machine may
    /// lend with `access`: an incoming view parameter, a fixed array or
    /// bounded bytes it measured, or (shared bytes) a literal.
    #[allow(clippy::too_many_arguments)]
    fn authenticated_view_backing(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
        source: &terminal_psi::StructuralArgument,
        typed: bool,
        element: Option<semantic_vocabulary::StructuralTypeId>,
        access: StructuralAccess,
        is_descriptor: &dyn Fn(&StructuralTypeShape) -> bool,
    ) -> Checked<()> {
        use terminal_semantics::descriptor_results::DescriptorCallOrigin;
        let concerns = Construct::Operation(operation.id);
        let location = self
            .argument(source, concerns)?
            .descriptor_location()
            .ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "a subslice source without an exact descriptor location",
                )
            })?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let position = u32::try_from(after - 1).map_err(|_| {
            self.foreign(concerns, "a subslice position exceeds its descriptor graph")
        })?;
        let origins = references
            .source_origins(self.machine, (block, position), &location)
            .filter(|origins| !origins.is_empty())
            .ok_or_else(|| {
                self.unsupported(concerns, "a subslice without established shared backing")
            })?;
        for origin in origins {
            let authenticated = match origin {
                DescriptorCallOrigin::Argument {
                    source: backing,
                    projection,
                } => {
                    if matches!(
                        self.root_kind(backing, concerns)?,
                        StructuralPlaceKind::Parameter { .. }
                    ) {
                        let shape = self.byte_shape(backing, &projection.path, concerns)?;
                        let valid = is_descriptor(&shape)
                            || match shape {
                                StructuralTypeShape::ElementView {
                                    element,
                                    access: declared,
                                } if typed => {
                                    declared
                                        .is_none_or(|available| access.admits_referent(available))
                                        && self
                                            .view_arrives_with_element(source, element, concerns)?
                                }
                                _ => false,
                            };
                        if valid
                            && self.storage_access(backing, &projection.path, concerns, access)?
                        {
                            continue;
                        }
                    }
                    let enclosing = projection.enclosing_storage().ok_or_else(|| {
                        self.unsupported(concerns, "a shared subslice has no captured backing path")
                    })?;
                    let root = self.root_type(backing, concerns)?;
                    let declaration = terminal_semantics::runtime_structural_path_tip(
                        self.type_index,
                        root,
                        &enclosing.path,
                    );
                    let matching_backing = match declaration.map(|declaration| &declaration.shape) {
                        Some(StructuralTypeShape::FixedArray {
                            element: backing_element,
                            length,
                        }) => {
                            // The view already measured this array. Its const
                            // parameter belongs to this activation, and the
                            // separate bounds proof checks the chosen range.
                            let local_extent = match length {
                                ArrayExtent::Literal(length) => *length != 0,
                                ArrayExtent::Parameter { owner, .. } => *owner == self.machine,
                                ArrayExtent::Application(_) => true,
                            };
                            let matching_element = match element {
                                Some(element) => {
                                    *backing_element == element
                                        || self.view_arrives_with_element(
                                            source,
                                            *backing_element,
                                            concerns,
                                        )?
                                }
                                None => is_plain_byte_element(
                                    self.declaration(*backing_element, concerns)?,
                                ),
                            };
                            local_extent && matching_element
                        }
                        Some(StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BoundedView { .. },
                        )) => !typed,
                        _ => false,
                    };
                    matching_backing
                        && self.storage_access(backing, &enclosing.path, concerns, access)?
                }
                DescriptorCallOrigin::Literal { machine, place }
                    if !typed && access == StructuralAccess::SharedBorrow =>
                {
                    self.module
                        .machine(machine)
                        .and_then(|machine| machine.structural_place(place))
                        .is_some_and(|place| {
                            matches!(place.kind, StructuralPlaceKind::ByteSequenceLiteral { .. })
                        })
                }
                _ => false,
            };
            if !authenticated {
                return Err(self.unsupported(
                    concerns,
                    "a subslice without authenticated backing and access",
                ));
            }
        }
        Ok(())
    }

    /// A reference to a view's whole window as `[T; N]`: one affine
    /// unqualified carrier, formed from a view of `T` with the reference's
    /// own access, shared or mutable, whose every arrival reaches
    /// authenticated backing.
    pub(in crate::storage::places) fn fixed_array_view(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
    ) -> Checked<()> {
        let OperationKind::ElementViewFixedArray { source, extent, .. } = &operation.kind else {
            unreachable!()
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation.result.as_structural().ok_or_else(|| {
            self.foreign(concerns, "a fixed-array reference has no carrier result")
        })?;
        let StructuralTypeShape::Reference {
            referent,
            access: access @ (StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
        } = self.declaration(result.structural_type, concerns)?.shape
        else {
            return Err(self.unsupported(
                concerns,
                "a fixed-array reference that is neither shared nor mutable",
            ));
        };
        let StructuralTypeShape::FixedArray {
            element: array_element,
            length,
        } = self.declaration(referent, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a fixed-array reference to no fixed array"));
        };
        if result.multiplicity != StructuralMultiplicity::Affine
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || length.literal() != Some(*extent)
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "a fixed-array reference must produce one affine carrier of its stated extent",
            ));
        }
        let selected = self.byte_shape(source.place, &source.path, concerns)?;
        let (typed, element) = match selected {
            StructuralTypeShape::ElementView { element, .. } => (true, Some(element)),
            _ => (false, None),
        };
        let matching_element = match element {
            Some(element) => element == array_element,
            None => is_plain_byte_element(self.declaration(array_element, concerns)?),
        };
        let is_descriptor = |shape: &StructuralTypeShape| {
            if typed {
                matches!(
                    shape,
                    StructuralTypeShape::ElementView {
                        element: selected,
                        access: declared,
                    } if Some(*selected) == element && declared.is_none_or(|declared| access.admits_referent(declared))
                )
            } else {
                matches!(shape, StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView { access: declared })
                    if declared.is_none_or(|declared| access.admits_referent(declared)))
            }
        };
        if !matching_element
            || !is_descriptor(&selected)
            || source.access != access
            || !self.storage_access(source.place, &source.path, concerns, access)?
        {
            return Err(self.unsupported(
                concerns,
                "a fixed-array reference without a matching view of its access",
            ));
        }
        self.authenticated_view_backing(
            references,
            operation,
            source,
            typed,
            element,
            access,
            &is_descriptor,
        )?;
        if !matches!(
            self.shape(&self.argument(source, concerns)?, concerns)?,
            Shape::Typed(_) | Shape::View
        ) {
            return Err(self.foreign(concerns, "a fixed-array reference source is not a view"));
        }
        Ok(())
    }

    /// The fixed-array reference owes its view's measured length equal to
    /// its extent; the measurement is the operation directly before it.
    pub(in crate::storage::places) fn fixed_array_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let OperationKind::ElementViewFixedArray { source, length, .. } = &operation.kind else {
            unreachable!()
        };
        let concerns = Construct::Operation(operation.id);
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let measured = after
            .checked_sub(2)
            .and_then(|position| self.block(block).ok()?.operations.get(position))
            .is_some_and(|measurement| {
                let same_source = match &measurement.kind {
                    OperationKind::ByteSequenceLength { source: measured } => measured == source,
                    OperationKind::ElementViewLength { source: measured } => {
                        terminal_semantics::same_descriptor_coordinate(measured, source)
                    }
                    _ => false,
                };
                same_source
                    && measurement
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.id == *length)
            });
        if !measured || types.get(*length).copied() != Some(count_type()) {
            return Err(self.unsupported(
                concerns,
                "a fixed-array reference whose length is not its view's measurement directly before it",
            ));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a fixed-array reference has no canonical extent goal",
                )
            })
    }

    pub(in crate::storage::places) fn subslice_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let (source, start, end, length, typed) = match &operation.kind {
            OperationKind::ByteSequenceSubslice {
                source,
                start,
                end,
                length,
                ..
            } => (source, *start, *end, *length, false),
            OperationKind::ElementViewSubslice {
                source,
                start,
                end,
                length,
                ..
            } => (source, *start, *end, *length, true),
            _ => unreachable!(),
        };
        let concerns = Construct::Operation(operation.id);
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let measured = after
            .checked_sub(2)
            .and_then(|position| self.block(block).ok()?.operations.get(position))
            .is_some_and(|measurement| {
                let same_source = match (&measurement.kind, typed) {
                    (OperationKind::ByteSequenceLength { source: measured }, false) => {
                        measured == source
                    }
                    (OperationKind::ElementViewLength { source: measured }, true) => {
                        terminal_semantics::same_descriptor_coordinate(measured, source)
                    }
                    _ => false,
                };
                same_source
                    && measurement
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.id == length)
            });
        if !measured {
            return Err(self.unsupported(
                concerns,
                "a subslice whose length is not its view's measurement directly before it",
            ));
        }
        let count = count_type();
        if [start, end, length]
            .iter()
            .any(|value| types.get(*value).copied() != Some(count))
        {
            return Err(self.foreign(concerns, "a subslice endpoint or length is not a u64"));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| self.foreign(concerns, "a subslice has no canonical bounds goal"))
    }

    /// The reaching-storage walk has already followed copies at their capture
    /// points and required the same producer on every incoming path. Rebase
    /// this length observation onto that producer, not an equal-sized view.
    pub(in crate::storage::places) fn extent_equation(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &terminal_check_tables::MachineTables,
        measurement: &Operation,
        producer: OperationId,
        trace: &super::super::Reaching,
    ) -> Checked<Option<Proposition>> {
        let concerns = Construct::Operation(measurement.id);
        let Some(result) = measurement.result.scalar_ref() else {
            return Err(self.foreign(concerns, "a length measurement has no scalar result"));
        };
        let Some(extent) = self.extent_contents(
            references,
            tables,
            producer,
            ProgramPoint::AfterOperation(measurement.id),
            result.scalar_type,
            trace,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(result.id, result.scalar_type),
            extent,
        )))
    }

    // An endpoint SSA name in a loop may now denote a later occurrence than
    // the descriptor captured. Until that occurrence correspondence is known,
    // keep the descriptor available but learn no equation from its old bounds.
    fn repeated_extent(&self, producer: OperationId) -> Checked<bool> {
        let (origin, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        let mut seen = vec![false; self.graph.block_count()];
        let mut pending = self.graph.predecessors(origin)?.to_vec();
        while let Some(block) = pending.pop() {
            if block == origin {
                return Ok(true);
            }
            let at = super::super::index(block.get());
            if !std::mem::replace(&mut seen[at], true) {
                pending.extend_from_slice(self.graph.predecessors(block)?);
            }
        }
        Ok(false)
    }

    /// Substituting a call contract asks what this exact descriptor contains;
    /// it does not manufacture a length measurement or its bounds evidence.
    pub(in crate::storage::places) fn extent_contents(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &terminal_check_tables::MachineTables,
        producer: OperationId,
        at: ProgramPoint,
        scalar: ScalarType,
        trace: &super::super::Reaching,
    ) -> Checked<Option<semantic_vocabulary::ScalarTerm>> {
        use semantic_vocabulary::{IntegerValue, ScalarTerm};
        let concerns = Construct::Operation(producer);
        if scalar != count_type()
            || !self
                .graph
                .dominates(ProgramPoint::AfterOperation(producer), at)?
        {
            return Ok(None);
        }
        let ScalarType::Integer(integer) = scalar else {
            unreachable!()
        };
        let mut producer = producer;
        let mut history = self.snapshot_budget();
        loop {
            history.remaining = history.remaining.checked_sub(1).ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "collection extent correspondence exceeds its traversal budget",
                )
            })?;
            let term = match &self.operation(producer, concerns)?.kind {
                OperationKind::EstablishByteSequenceLiteral { bytes, .. } => {
                    ScalarTerm::integer(integer, IntegerValue::Unsigned(bytes.len() as u128))
                }
                // The re-view holds `source_length * factor` target elements of
                // the window it captured; the count goal keeps that product exact.
                OperationKind::EstablishElementView {
                    region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                    ..
                } => {
                    if (!self.current_extent(producer, trace)?
                        || !self.current_extent(producer, &history)?)
                        && self.repeated_extent(producer)?
                    {
                        return Ok(None);
                    }
                    let formation = self.operation(producer, concerns)?;
                    self.array_view_formation(formation)?;
                    let count = self.representation_count(formation)?;
                    ScalarTerm::exact_integer_multiply(
                        integer,
                        ScalarTerm::value(count.source_length, scalar),
                        ScalarTerm::integer(
                            integer,
                            IntegerValue::Unsigned(u128::from(count.factor)),
                        )
                        .map_err(|error| {
                            self.foreign(
                                concerns,
                                &format!("re-view factor has invalid scalar semantics: {error:?}"),
                            )
                        })?,
                    )
                }
                OperationKind::EstablishElementView { source, .. }
                | OperationKind::EstablishMutableElementView { source, .. } => {
                    match self.array_view_formation(self.operation(producer, concerns)?)? {
                        terminal_semantics::CollectionExtent::Fixed(length) => {
                            ScalarTerm::integer(integer, IntegerValue::Unsigned(length as u128))
                        }
                        terminal_semantics::CollectionExtent::StoredLength => {
                            if (!self.current_extent(producer, trace)?
                                || !self.current_extent(producer, &history)?)
                                && self.repeated_extent(producer)?
                            {
                                return Ok(None);
                            }
                            let mut leaf = self.argument(source, concerns)?;
                            leaf.segments
                                .push(terminal_check_tables::bindings::Segment::Extent);
                            let (block, after) =
                                self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                            match self.reaching(
                                references,
                                tables,
                                super::super::Asked::Contents(&leaf),
                                (block, after - 1),
                                &mut history,
                                concerns,
                            )? {
                                super::super::Reached::Extent(previous) => {
                                    producer = previous;
                                    continue;
                                }
                                super::super::Reached::Value(value) => {
                                    let actual =
                                        tables.values.checked(value, self.machine, concerns)?;
                                    if actual.scalar_type != scalar {
                                        return Err(self.foreign(
                                            concerns,
                                            "collection extent has another scalar type",
                                        ));
                                    }
                                    return Ok(Some(ScalarTerm::value(value, scalar)));
                                }
                                _ => return Ok(None),
                            }
                        }
                        terminal_semantics::CollectionExtent::Parameter { owner, value } => {
                            return self
                                .declared_extent_term(
                                    ArrayExtent::Parameter { owner, value },
                                    tables,
                                    concerns,
                                )
                                .map(Some);
                        }
                        terminal_semantics::CollectionExtent::Application(application) => {
                            return self
                                .declared_extent_term(
                                    ArrayExtent::Application(application),
                                    tables,
                                    concerns,
                                )
                                .map(Some);
                        }
                        terminal_semantics::CollectionExtent::LiveLength { .. } => {
                            return Err(self
                                .unsupported(concerns, "collection view has no captured length"));
                        }
                    }
                }
                // A sequence literal's descriptor holds exactly its elements. Only
                // an element sequence has an extent leaf to ask about; a fixed
                // array's length is its type's (`Held::extent_of`).
                OperationKind::EstablishStructuralArray { elements } => {
                    ScalarTerm::integer(integer, IntegerValue::Unsigned(elements.len() as u128))
                }
                OperationKind::ByteSequenceSubslice { start, end, .. }
                | OperationKind::ElementViewSubslice { start, end, .. } => {
                    if (!self.current_extent(producer, trace)?
                        || !self.current_extent(producer, &history)?)
                        && self.repeated_extent(producer)?
                    {
                        return Ok(None);
                    }
                    ScalarTerm::exact_integer_subtract(
                        integer,
                        ScalarTerm::value(*end, scalar),
                        ScalarTerm::value(*start, scalar),
                    )
                }
                _ => return Ok(None),
            }
            .map_err(|error| {
                self.foreign(
                    concerns,
                    &format!("descriptor extent has invalid scalar semantics: {error:?}"),
                )
            })?;
            return Ok(Some(term));
        }
    }
}
