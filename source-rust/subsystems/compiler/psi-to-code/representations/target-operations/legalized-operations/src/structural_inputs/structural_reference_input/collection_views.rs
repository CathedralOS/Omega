// Resolves native storage geometry, element strides, and representation-recast scaling for collection and element views.

use super::*;

/// A view takes the address of the owned array without transferring its
/// elements. Their linear obligations stay with the owner across the loan.
pub fn linear_array_backing(declaration: &terminal_psi::StructuralTypeDeclaration) -> bool {
    declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        && !declaration.owns_linear_claim
        && matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
}

/// A view borrows a collection inside an owned linear aggregate without
/// transferring its elements or claims. The aggregate itself must not carry
/// a root linear claim, and every live result claim must be provably disjoint
/// from the borrowed field path.
pub fn linear_collection_backing_disjoint<'a>(
    declarations: impl terminal_semantics::StructuralDeclarations<'a>,
    declaration: &terminal_psi::StructuralTypeDeclaration,
    claims: &[terminal_psi::StructuralResultClaimBinding],
    field_path: &[terminal_psi::StructuralPathSegment],
) -> bool {
    if declaration.multiplicity != terminal_psi::StructuralMultiplicity::Linear
        || declaration.owns_linear_claim
    {
        return false;
    }
    if matches!(declaration.shape, StructuralTypeShape::FixedArray { .. }) {
        return claims.is_empty();
    }
    !field_path.is_empty()
        && claims.iter().all(|claim| {
            terminal_semantics::structural_claim_paths_may_overlap(
                declarations.clone(),
                declaration.id,
                &claim.path,
                field_path,
            ) == Some(false)
        })
}

pub struct ProjectedCollection<'types> {
    pub shape: std::borrow::Cow<'types, StructuralTypeShape>,
    pub offset: u32, // Byte offset from the enclosing storage region root.
    pub elements: Vec<RuntimeElement>,
    pub pointer_slots: Vec<PointerSlot>,
    pub byte_size: u32,
    pub owned_sequence: Option<calling_conventions::terminal_layout::OwnedSequenceLayout>,
}

pub fn projected_collection<'types>(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<ProjectedCollection<'types>> {
    if formal.is_some_and(|formal| {
        formal.structural_type != root
            || formal.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
    }) {
        return None;
    }
    let geometry = projection_at(
        root,
        formal,
        path,
        declarations,
        |root| {
            let shape = &find_structural_type(declarations, root)?.shape;
            let owned_sequence =
                if matches!(shape, StructuralTypeShape::ElementView { access: None, .. })
                    && formal.is_some_and(|formal| {
                        formal.access == terminal_psi::StructuralAccess::Owned
                    })
                {
                    Some(declarations.owned_sequence(root).ok()?)
                } else {
                    None
                };
            let storage = declarations
                .formal_storage_shape(root, formal?.access)
                .ok()?;
            Some((
                std::borrow::Cow::Borrowed(shape),
                storage.byte_size,
                owned_sequence,
            ))
        },
        |root, path| {
            reference_geometry(root, path, declarations, |root, path| {
                let (storage, offset, elements) =
                    project_storage(root, path.iter().map(Projection::from), declarations)?;
                let shape = collection_shape(&storage, declarations)?;
                let owned_sequence = if matches!(
                    &*shape,
                    StructuralTypeShape::ElementView { access: None, .. }
                ) {
                    let StructuralFieldType::Structural(identity) = &*storage else {
                        return None;
                    };
                    Some(declarations.owned_sequence(*identity).ok()?)
                } else {
                    None
                };
                let size = match path.last() {
                    Some(StructuralPathSegment::Field(_)) => {
                        let field = terminal_semantics::runtime_structural_field(
                            declarations.indexed(),
                            root,
                            path,
                        )?;
                        declarations
                            .field_storage_shape(field, root)
                            .ok()?
                            .byte_size
                    }
                    _ => field_shape(&storage, declarations, root)?.byte_size,
                };
                Some(((shape, size, owned_sequence), offset, elements))
            })
        },
    )?;
    let (shape, byte_size, owned_sequence) = geometry.selected;
    geometry.readable.then_some(ProjectedCollection {
        shape,
        offset: geometry.byte_offset,
        elements: geometry.elements,
        pointer_slots: geometry.pointer_slots,
        byte_size,
        owned_sequence,
    })
}

pub struct CollectionViewGeometry {
    pub offset: u32,
    pub live_length_header: u32, // Byte offset of the first element past the live-length header (8 by default, or `owned.elements_offset`).
    pub elements: Vec<RuntimeElement>,
    pub pointer_slots: Vec<PointerSlot>,
    pub extent: terminal_semantics::CollectionExtent,
    pub stride: u32,       // Aligned element stride in bytes.
    pub length_scale: u64, // Element count multiplier when viewing a whole representation at a smaller element size.
    pub storage: terminal_semantics::CollectionStorage,
}

pub fn collection_view_geometry(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<CollectionViewGeometry> {
    collection_view_region_geometry(
        source,
        argument,
        view_type,
        declarations,
        terminal_psi::ElementViewRegion::WholeCollection,
    )
}
pub fn collection_view_region_geometry(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
    region: terminal_psi::ElementViewRegion,
) -> Option<CollectionViewGeometry> {
    collection_view_region_geometry_with_claims(
        source,
        argument,
        view_type,
        declarations,
        region,
        None,
    )
}

pub fn collection_view_region_geometry_with_claims(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
    region: terminal_psi::ElementViewRegion,
    home_claims: Option<&[terminal_psi::StructuralResultClaimBinding]>,
) -> Option<CollectionViewGeometry> {
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};
    let (field_path, byte_window) = match argument.path.last() {
        Some(StructuralPathSegment::FixedRange { start, end }) => (
            &argument.path[..argument.path.len() - 1],
            Some((*start, *end)),
        ),
        _ => (&argument.path[..], None),
    };
    if source.place != argument.place
        || !matches!(
            (source.access, argument.access),
            (
                StructuralAccess::MutableBorrow,
                terminal_psi::reading_borrow_pair_pattern!(),
            ) | (
                StructuralAccess::SharedBorrow,
                StructuralAccess::SharedBorrow
            ) | (
                StructuralAccess::Owned,
                StructuralAccess::SharedBorrow | terminal_psi::mutating_access_pair_pattern!(),
            )
        )
        || !(source.multiplicity == StructuralMultiplicity::Unrestricted
            || ((source.multiplicity == StructuralMultiplicity::Affine
                || (source.multiplicity == StructuralMultiplicity::Linear
                    && find_structural_type(declarations, source.structural_type).is_some_and(
                        |declaration| match home_claims {
                            Some(claims) => linear_collection_backing_disjoint(
                                declarations.indexed(),
                                declaration,
                                claims,
                                field_path,
                            ),
                            None => linear_array_backing(declaration),
                        },
                    )))
                && source.access == StructuralAccess::Owned
                && matches!(
                    argument.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                ))
            || (source.multiplicity == StructuralMultiplicity::Affine
                && matches!(
                    source.access,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                ))
            || activation_claim_bytes(source, declarations))
    {
        return None;
    }
    let view_shape = &find_structural_type(declarations, view_type)?.shape;
    let view_element = match view_shape {
        StructuralTypeShape::ElementView {
            element: view_element,
            ..
        } => Some(*view_element),
        shape @ StructuralTypeShape::ByteSequence(_) if shape.is_borrowed_byte_carrier() => None,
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
        | StructuralTypeShape::TypeParameter => return None,
    };
    if !terminal_semantics::descriptor_source_projection_accessible(
        declarations.indexed(),
        source.structural_type,
        source.multiplicity,
        source.access,
        field_path,
        argument.access,
    ) {
        return None;
    }
    let collection = projected_collection(
        source.structural_type,
        Some(source),
        field_path,
        declarations,
    )?;
    let collection_shape = collection.shape;
    let offset = collection.offset;
    let elements = collection.elements;
    let element = view_element.or_else(|| {
        declarations.iter().find_map(|declaration| {
            (declaration.scalar_restriction.is_none()
                && matches!(declaration.shape,
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
            if Ok(integer) == semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned, 8)))
            .then_some(declaration.id)
            .filter(|element| {
                terminal_semantics::element_view_shape_region_geometry(
                    declarations.indexed(),
                    &collection_shape,
                    *element,
                    region,
                    argument.access,
                )
                .is_some()
            })
        })
    })?;
    let geometry = terminal_semantics::element_view_shape_region_geometry(
        declarations.indexed(),
        &collection_shape,
        element,
        region,
        argument.access,
    )?;
    if region == terminal_psi::ElementViewRegion::WholeCollection
        && !typed_collection_layout_matches(
            &collection_shape,
            element,
            argument.access,
            declarations,
        )
    {
        return None;
    }
    let mut representation_source_stride = None;
    let mut length_scale = 1;
    let (backing, representation) = match geometry {
        terminal_semantics::ElementViewRegionGeometry::WholeCollection(backing) => {
            if let Some(owned) = collection.owned_sequence {
                (
                    terminal_semantics::CollectionBacking {
                        extent: terminal_semantics::CollectionExtent::LiveLength {
                            capacity: owned.capacity,
                        },
                        storage: terminal_semantics::CollectionStorage::Inline,
                    },
                    None,
                )
            } else {
                (backing, None)
            }
        }
        terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
            backing,
            source: source_layout,
            target: target_layout,
        } => {
            if collection.owned_sequence.is_some()
                || byte_window.is_some()
                || argument.access != StructuralAccess::SharedBorrow
            {
                return None;
            }
            length_scale = whole_representation_length_scale(
                &collection_shape,
                &source_layout,
                element,
                &target_layout,
                declarations,
            )?;
            match backing.extent {
                terminal_semantics::CollectionExtent::Fixed(count) => {
                    count.checked_mul(length_scale)?;
                }
                terminal_semantics::CollectionExtent::StoredLength => {}
                terminal_semantics::CollectionExtent::Parameter { .. }
                | terminal_semantics::CollectionExtent::Application(_)
                | terminal_semantics::CollectionExtent::LiveLength { .. } => return None,
            }
            representation_source_stride = Some(source_layout.size);
            (backing, Some(target_layout))
        }
        terminal_semantics::ElementViewRegionGeometry::RepresentationBytes {
            byte_extent,
            element: layout,
        } => {
            if byte_window.is_some() {
                return None;
            }
            let storage = if matches!(&*collection_shape, StructuralTypeShape::ByteSequence(_)) {
                terminal_semantics::CollectionStorage::Borrowed
            } else {
                terminal_semantics::CollectionStorage::Inline
            };
            (
                terminal_semantics::CollectionBacking {
                    extent: terminal_semantics::CollectionExtent::Fixed(byte_extent),
                    storage,
                },
                Some(layout),
            )
        }
    };
    if backing.storage == terminal_semantics::CollectionStorage::Borrowed
        && (byte_window.is_some()
            || (view_element.is_some()
                && representation.is_none()
                && backing.extent != terminal_semantics::CollectionExtent::StoredLength))
    {
        return None;
    }
    let extent = backing.extent;
    terminal_semantics::collection_view_descriptor(
        view_shape,
        Some(extent),
        region,
        &argument.path,
        find_structural_type(declarations, element),
    )?;
    let element_shape = shape(element, declarations)?;
    let element_stride = align(element_shape.byte_size, element_shape.alignment)?;
    if collection
        .owned_sequence
        .is_some_and(|owned| owned.stride != element_stride)
    {
        return None;
    }
    let live_length_header = collection
        .owned_sequence
        .map_or(8, |owned| owned.elements_offset);
    if let Some(layout) = &representation
        && (layout.size != u64::from(element_stride)
            || layout.alignment != u64::from(element_shape.alignment)
            || layout.leaves.iter().any(|leaf| {
                element_leaf_geometry(element, &leaf.path, leaf.scalar_type, declarations)
                    .is_none_or(|(offset, _)| u64::from(offset) != leaf.offset)
            }))
    {
        return None;
    }
    let (window_offset, element_count, extent) = match (byte_window, extent) {
        (Some((start, end)), terminal_semantics::CollectionExtent::Fixed(length))
            if start <= end && end <= length =>
        {
            let byte_offset = start.checked_mul(u64::from(element_stride))?;
            (
                u32::try_from(byte_offset).ok()?,
                end - start,
                terminal_semantics::CollectionExtent::Fixed(end - start),
            )
        }
        (Some(_), _) => return None,
        (None, terminal_semantics::CollectionExtent::LiveLength { capacity }) => (
            live_length_header,
            capacity,
            terminal_semantics::CollectionExtent::LiveLength { capacity },
        ),
        (None, terminal_semantics::CollectionExtent::Fixed(length)) => (
            0,
            length,
            terminal_semantics::CollectionExtent::Fixed(length),
        ),
        (
            None,
            terminal_semantics::CollectionExtent::Parameter { .. }
            | terminal_semantics::CollectionExtent::Application(_),
        ) => return None,
        (None, terminal_semantics::CollectionExtent::StoredLength) => {
            (0, 0, terminal_semantics::CollectionExtent::StoredLength)
        }
    };
    let offset = offset.checked_add(window_offset)?;
    let storage_size = match backing.storage {
        terminal_semantics::CollectionStorage::Inline => {
            if let Some(source_stride) = representation_source_stride {
                element_count.checked_mul(source_stride)?
            } else if representation.is_some() {
                element_count
            } else {
                element_count.checked_mul(u64::from(element_stride))?
            }
        }
        // Borrowed views occupy 16 bytes `(ptr, len)` when carrying a stored
        // length, or an 8-byte pointer alone when the extent is statically fixed.
        terminal_semantics::CollectionStorage::Borrowed => {
            if extent == terminal_semantics::CollectionExtent::StoredLength {
                16
            } else {
                8
            }
        }
    };
    let selected_size = collection.byte_size;
    let end = u64::from(window_offset).checked_add(storage_size)?;
    if end > u64::from(selected_size) {
        return None;
    }
    Some(CollectionViewGeometry {
        offset,
        live_length_header,
        elements,
        pointer_slots: collection.pointer_slots,
        extent,
        stride: element_stride,
        length_scale,
        storage: backing.storage,
    })
}

pub fn whole_representation_length_scale(
    collection: &StructuralTypeShape,
    source_layout: &terminal_semantics::RepresentationElementLayout,
    target: StructuralTypeId,
    target_layout: &terminal_semantics::RepresentationElementLayout,
    declarations: &NativeGeometry<'_>,
) -> Option<u64> {
    let source = match collection {
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => *element,
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return None,
    };
    if source_layout.size == 0
        || target_layout.size == 0
        || !source_layout.size.is_multiple_of(target_layout.size)
        || source_layout.alignment < target_layout.alignment
    {
        return None;
    }
    for (element, layout) in [(source, source_layout), (target, target_layout)] {
        let realized = shape(element, declarations)?;
        if u64::from(realized.byte_size) != layout.size
            || u64::from(realized.alignment) != layout.alignment
            || layout.leaves.iter().any(|leaf| {
                element_leaf_geometry(element, &leaf.path, leaf.scalar_type, declarations)
                    .is_none_or(|(offset, _)| u64::from(offset) != leaf.offset)
            })
        {
            return None;
        }
    }
    Some(source_layout.size / target_layout.size)
}

/// An owned activation claim is a linear borrowed byte view over activation
/// storage; borrowing its bytes reads the stored descriptor without moving
/// the claim.
fn activation_claim_bytes(
    source: &terminal_psi::StructuralParameterDeclaration,
    declarations: &NativeGeometry<'_>,
) -> bool {
    source.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        && source.access == terminal_psi::StructuralAccess::Owned
        && find_structural_type(declarations, source.structural_type).is_some_and(|declaration| {
            declaration.owns_linear_claim && declaration.shape.is_borrowed_byte_carrier()
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredRecordStorage, ClaimId, IntegerSign, IntegerType, ScalarType,
    };
    use terminal_psi::{
        ArrayExtent, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralResultClaimBinding, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    fn test_declaration(
        id: u32,
        multiplicity: StructuralMultiplicity,
        owns_linear_claim: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            shape,
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim,
            no_code_affine_cleanup: false,
            multiplicity,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    fn field(id: u32, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type,
            inline_carrier: None,
            storage: None,
        }
    }

    #[test]
    fn linear_collection_backing_accepts_disjoint_record_field_and_fails_closed() {
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let claim_leaf = test_declaration(
            1,
            StructuralMultiplicity::Linear,
            true,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::MutableBorrow),
            }),
        );
        let data_array = test_declaration(
            2,
            StructuralMultiplicity::Unrestricted,
            false,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(4).unwrap(),
                length: ArrayExtent::Literal(4),
            },
        );
        let element = test_declaration(
            4,
            StructuralMultiplicity::Unrestricted,
            false,
            StructuralTypeShape::PrimitiveScalar(u64_type),
        );
        let record = test_declaration(
            3,
            StructuralMultiplicity::Linear,
            false,
            StructuralTypeShape::Record {
                fields: vec![
                    field(
                        10,
                        StructuralFieldType::Structural(StructuralTypeId::new(2).unwrap()),
                    ),
                    field(
                        20,
                        StructuralFieldType::Structural(StructuralTypeId::new(1).unwrap()),
                    ),
                ],
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 40,
                    byte_alignment: 8,
                }),
            },
        );
        let linear_array = test_declaration(
            5,
            StructuralMultiplicity::Linear,
            false,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(2),
            },
        );
        let mut root_claim_record = record.clone();
        root_claim_record.id = StructuralTypeId::new(6).unwrap();
        root_claim_record.owns_linear_claim = true;
        let types = [
            claim_leaf,
            data_array,
            record.clone(),
            element,
            linear_array.clone(),
            root_claim_record.clone(),
        ];
        let claim = StructuralResultClaimBinding {
            claim: ClaimId::new(1).unwrap(),
            path: [StructuralPathSegment::Field(TerminalIdentityIndex(20))].into(),
        };
        let disjoint_path = [StructuralPathSegment::Field(TerminalIdentityIndex(10))];
        let overlapping_path = [StructuralPathSegment::Field(TerminalIdentityIndex(20))];
        let non_static_path = [
            StructuralPathSegment::Field(TerminalIdentityIndex(10)),
            StructuralPathSegment::RuntimeIndex {
                index: semantic_vocabulary::ValueId::new(1).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            },
        ];

        assert!(linear_collection_backing_disjoint(
            types.iter(),
            &record,
            std::slice::from_ref(&claim),
            &disjoint_path,
        ));
        assert!(linear_collection_backing_disjoint(
            types.iter(),
            &record,
            &[],
            &disjoint_path,
        ));
        assert!(!linear_collection_backing_disjoint(
            types.iter(),
            &record,
            std::slice::from_ref(&claim),
            &overlapping_path,
        ));
        assert!(!linear_collection_backing_disjoint(
            types.iter(),
            &record,
            std::slice::from_ref(&claim),
            &[],
        ));
        assert!(!linear_collection_backing_disjoint(
            types.iter(),
            &record,
            std::slice::from_ref(&claim),
            &non_static_path,
        ));
        assert!(!linear_collection_backing_disjoint(
            types.iter(),
            &root_claim_record,
            &[],
            &disjoint_path,
        ));
        assert!(linear_collection_backing_disjoint(
            types.iter(),
            &linear_array,
            &[],
            &[],
        ));
        assert!(!linear_collection_backing_disjoint(
            types.iter(),
            &linear_array,
            std::slice::from_ref(&claim),
            &[],
        ));
    }
}
