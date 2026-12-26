// Classifies collection backing storage (`Inline` vs. `Borrowed`), extent representation, and view descriptor length sources for fixed arrays, element views, and byte sequences.

use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId};
use terminal_psi::{ByteSequenceCarrier, StructuralTypeDeclaration, StructuralTypeShape};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionStorage {
    Inline,
    Borrowed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionExtent {
    Parameter {
        owner: semantic_vocabulary::MachineId,
        value: semantic_vocabulary::ValueId,
    },
    Application(semantic_vocabulary::ScalarApplicationId), // Target-dependent layout/application extent.
    Fixed(u64),                                            // Compile-time constant element count.
    LiveLength {
        capacity: u64, // `BoundedOwned` byte sequence: runtime length in `0..=capacity`.
    },
    StoredLength, // Dynamic view (`ElementView` or `BorrowedView`) carrying its length in the descriptor.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CollectionBacking {
    pub extent: CollectionExtent,
    pub storage: CollectionStorage,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionViewDescriptor {
    StoredLength,
    DeclaredLength(u64),
}

pub(crate) fn is_unrestricted_unsigned_byte(declaration: &StructuralTypeDeclaration) -> bool {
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

pub fn collection_view_descriptor(
    shape: &StructuralTypeShape,
    extent: Option<CollectionExtent>,
    region: terminal_psi::ElementViewRegion,
    source_path: &[terminal_psi::StructuralPathSegment],
    element: Option<&StructuralTypeDeclaration>,
) -> Option<CollectionViewDescriptor> {
    match shape {
        StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }) => {
            Some(CollectionViewDescriptor::StoredLength)
        }
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity, ..
        }) if extent == Some(CollectionExtent::Fixed(*capacity))
            && element.is_some_and(is_unrestricted_unsigned_byte)
            && region == terminal_psi::ElementViewRegion::WholeCollection
            && !matches!(
                source_path.last(),
                Some(terminal_psi::StructuralPathSegment::FixedRange { .. })
            ) =>
        {
            Some(CollectionViewDescriptor::DeclaredLength(*capacity))
        }
        _ => None,
    }
}

pub fn collection_backing<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    collection: StructuralTypeId,
    element: StructuralTypeId,
) -> Option<CollectionBacking> {
    let declaration = types.unique(collection)?;
    collection_shape_backing(types, &declaration.shape, element)
}

pub(crate) fn collection_backing_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    collection: StructuralTypeId,
    element: StructuralTypeId,
) -> Option<CollectionBacking> {
    collection_backing(types, collection, element)
}

fn collection_shape_backing<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    shape: &StructuralTypeShape,
    element: StructuralTypeId,
) -> Option<CollectionBacking> {
    collection_shape_backing_with(shape, element, |id| {
        types
            .find_declaration(id)
            .is_some_and(is_unrestricted_unsigned_byte)
    })
}

fn collection_shape_backing_with(
    shape: &StructuralTypeShape,
    element: StructuralTypeId,
    is_unsigned_byte_scalar: impl FnOnce(StructuralTypeId) -> bool,
) -> Option<CollectionBacking> {
    match *shape {
        StructuralTypeShape::ElementView {
            element: actual, ..
        } if actual == element => Some(CollectionBacking {
            extent: CollectionExtent::StoredLength,
            storage: CollectionStorage::Borrowed,
        }),
        StructuralTypeShape::FixedArray {
            element: actual,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if actual == element => Some(CollectionBacking {
            extent: CollectionExtent::Fixed(length),
            storage: CollectionStorage::Inline,
        }),
        StructuralTypeShape::FixedArray {
            element: actual,
            length: terminal_psi::ArrayExtent::Parameter { owner, value },
        } if actual == element => Some(CollectionBacking {
            extent: CollectionExtent::Parameter { owner, value },
            storage: CollectionStorage::Inline,
        }),
        StructuralTypeShape::FixedArray {
            element: actual,
            length: terminal_psi::ArrayExtent::Application(application),
        } if actual == element => Some(CollectionBacking {
            extent: CollectionExtent::Application(application),
            storage: CollectionStorage::Inline,
        }),
        StructuralTypeShape::ByteSequence(carrier) if is_unsigned_byte_scalar(element) => {
            Some(CollectionBacking {
                extent: match carrier {
                    ByteSequenceCarrier::BoundedOwned { capacity } => {
                        CollectionExtent::LiveLength { capacity }
                    }
                    ByteSequenceCarrier::BoundedView { capacity, .. } => {
                        CollectionExtent::Fixed(capacity)
                    }
                    ByteSequenceCarrier::BorrowedView { .. } => CollectionExtent::StoredLength,
                },
                storage: match carrier {
                    ByteSequenceCarrier::BoundedOwned { .. } => CollectionStorage::Inline,
                    _ => CollectionStorage::Borrowed,
                },
            })
        }
        _ => None,
    }
}

pub(crate) fn collection_shape_view_backing<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    shape: &StructuralTypeShape,
    element: StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> Option<CollectionBacking> {
    if let Some(backing) = collection_shape_backing(types.clone(), shape, element) {
        return Some(backing);
    }
    let StructuralTypeShape::FixedArray {
        element: source,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = *shape
    else {
        return None;
    };
    crate::element_representation_relation(types, source, element, access)?;
    Some(CollectionBacking {
        extent: CollectionExtent::Fixed(length),
        storage: CollectionStorage::Inline,
    })
}

pub fn collection_view_preserves_coordinates<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    collection: StructuralTypeId,
    element: StructuralTypeId,
    region: terminal_psi::ElementViewRegion,
) -> bool {
    matches!(region, terminal_psi::ElementViewRegion::WholeCollection)
        && collection_backing(types, collection, element).is_some()
}

pub(crate) fn collection_view_preserves_coordinates_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    collection: StructuralTypeId,
    element: StructuralTypeId,
    region: terminal_psi::ElementViewRegion,
) -> bool {
    collection_view_preserves_coordinates(types, collection, element, region)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundedIntegerType, IntegerType, IntegerValue, Proposition};
    use terminal_psi::{
        ElementViewRegion, StructuralFieldType, StructuralMultiplicity, TerminalIdentityIndex,
    };

    fn ty(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn decl(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: ty(raw),
            identity: TerminalIdentityIndex(raw as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn byte_collection_backing_and_descriptors_require_unrestricted_u8_elements() {
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_scalar = ScalarType::Integer(u8_type);
        let nonzero_u8 = BoundedIntegerType::new(
            u8_type,
            IntegerValue::Unsigned(1),
            IntegerValue::Unsigned(255),
        )
        .unwrap();

        let plain_u8 = decl(1, StructuralTypeShape::PrimitiveScalar(u8_scalar));
        let mut bounded_u8 = decl(2, StructuralTypeShape::PrimitiveScalar(u8_scalar));
        bounded_u8.scalar_restriction = Some(StructuralFieldType::BoundedInteger(
            std::sync::Arc::new(nonzero_u8),
        ));
        let mut requires_u8 = decl(3, StructuralTypeShape::PrimitiveScalar(u8_scalar));
        requires_u8.requires.push(Proposition::Truth);
        let mut linear_u8 = decl(4, StructuralTypeShape::PrimitiveScalar(u8_scalar));
        linear_u8.owns_linear_claim = true;

        let bounded_view_shape =
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                capacity: 8,
                access: None,
            });
        let byte_seq = decl(5, bounded_view_shape.clone());
        let types = [plain_u8, bounded_u8, requires_u8, linear_u8, byte_seq];

        assert!(collection_backing(types.iter(), ty(5), ty(1)).is_some());
        assert!(collection_backing(types.iter(), ty(5), ty(2)).is_none());
        assert!(collection_backing(types.iter(), ty(5), ty(3)).is_none());
        assert!(collection_backing(types.iter(), ty(5), ty(4)).is_none());

        assert_eq!(
            collection_view_descriptor(
                &bounded_view_shape,
                Some(CollectionExtent::Fixed(8)),
                ElementViewRegion::WholeCollection,
                &[],
                Some(&types[0]),
            ),
            Some(CollectionViewDescriptor::DeclaredLength(8))
        );
        for restricted in [&types[1], &types[2], &types[3]] {
            assert_eq!(
                collection_view_descriptor(
                    &bounded_view_shape,
                    Some(CollectionExtent::Fixed(8)),
                    ElementViewRegion::WholeCollection,
                    &[],
                    Some(restricted),
                ),
                None
            );
        }
    }
}
