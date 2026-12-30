// Classifies ElementView region geometry (whole collection, whole
// representation reinterpretation, or byte-extent view) and derives
// overflow-free element-count goals.

use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    ByteSequenceCarrier, ElementViewRegion, StructuralPathSegment, StructuralTypeShape,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepresentationScalarLeaf {
    pub path: Vec<StructuralPathSegment>, // Path from the element root to this scalar leaf.
    pub offset: u64,                      // Byte offset from the element root.
    pub scalar_type: ScalarType,          // Unrestricted scalar (never Boolean or bounded integer).
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepresentationElementLayout {
    pub size: u64,                             // Total byte size; nonzero.
    pub alignment: u64,                        // Byte alignment of the element root.
    pub leaves: Vec<RepresentationScalarLeaf>, // Sorted by ascending byte offset.
}

impl RepresentationElementLayout {
    pub(crate) fn is_tightly_tiled(&self) -> bool {
        let mut end = 0;
        for leaf in &self.leaves {
            if leaf.offset != end {
                return false;
            }
            let Some(width) = crate::storage::element_representation::scalar_size(leaf.scalar_type)
            else {
                return false;
            };
            let Some(next) = end.checked_add(width) else {
                return false;
            };
            end = next;
        }
        end == self.size
    }
}

// Reject booleans and bounded integers because reinterpreting arbitrary raw
// bytes through a representation view could materialize bit patterns outside
// their valid value sets.
pub fn representation_element_layout<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    element: StructuralTypeId,
) -> Option<RepresentationElementLayout> {
    let layout = crate::element_representation_layout(types, element)?;
    if layout.leaves.iter().any(|leaf| {
        leaf.bounds.is_some()
            || leaf.scalar_type == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
    }) {
        return None;
    }
    Some(RepresentationElementLayout {
        size: layout.size,
        alignment: layout.alignment,
        leaves: layout
            .leaves
            .into_iter()
            .map(|leaf| RepresentationScalarLeaf {
                path: leaf.path,
                offset: leaf.offset,
                scalar_type: leaf.scalar_type,
            })
            .collect(),
    })
}

pub fn representation_byte_extent<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    collection: StructuralTypeId,
) -> Option<u64> {
    let row = types.unique(collection)?;
    representation_shape_byte_extent(types, &row.shape)
}

fn representation_shape_byte_extent<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    shape: &StructuralTypeShape,
) -> Option<u64> {
    match shape {
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            let element = types.unique(*element)?;
            crate::storage::collection_backing::is_unrestricted_unsigned_byte(element)
                .then_some(*length)
        }
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity, ..
        }) => Some(*capacity),
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub enum ElementViewRegionGeometry {
    WholeCollection(crate::CollectionBacking),
    WholeRepresentation {
        backing: crate::CollectionBacking,
        source: RepresentationElementLayout,
        target: RepresentationElementLayout,
    },
    RepresentationBytes {
        byte_extent: u64,
        element: RepresentationElementLayout,
    },
}
pub fn element_view_shape_region_geometry<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    shape: &StructuralTypeShape,
    element: StructuralTypeId,
    region: ElementViewRegion,
    access: terminal_psi::StructuralAccess,
) -> Option<ElementViewRegionGeometry> {
    match region {
        ElementViewRegion::WholeCollection => {
            crate::storage::collection_backing::collection_shape_view_backing(
                types, shape, element, access,
            )
            .map(ElementViewRegionGeometry::WholeCollection)
        }
        ElementViewRegion::WholeRepresentation { .. } => {
            if access != terminal_psi::StructuralAccess::SharedBorrow {
                return None;
            }
            let source_element = match shape {
                StructuralTypeShape::ElementView { element, .. }
                | StructuralTypeShape::FixedArray { element, .. } => *element,
                _ => return None,
            };
            let backing = crate::storage::collection_backing::collection_shape_view_backing(
                types.clone(),
                shape,
                source_element,
                access,
            )?;
            let source = representation_element_layout(types.clone(), source_element)?;
            if source.size == 0 || !source.is_tightly_tiled() {
                return None;
            }
            let target = representation_element_layout(types, element)?;
            if target.size == 0
                || !source.size.is_multiple_of(target.size)
                || source.alignment < target.alignment
                || !source.alignment.is_multiple_of(target.alignment)
                || !target.is_tightly_tiled()
            {
                return None;
            }
            Some(ElementViewRegionGeometry::WholeRepresentation {
                backing,
                source,
                target,
            })
        }
        ElementViewRegion::RepresentationBytes { .. } => {
            Some(ElementViewRegionGeometry::RepresentationBytes {
                byte_extent: representation_shape_byte_extent(types.clone(), shape)?,
                element: representation_element_layout(types, element)?,
            })
        }
    }
}
fn word() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid")
}
fn literal(value: u64) -> ScalarTerm {
    ScalarTerm::integer(word(), IntegerValue::Unsigned(u128::from(value))).expect("u64 literal")
}
fn value(value: ValueId) -> ScalarTerm {
    ScalarTerm::value(value, ScalarType::Integer(word()))
}
// Require `source_length <= u64::MAX / factor` so the reinterpreted element
// count `source_length * factor` cannot wrap in u64 arithmetic.
pub fn whole_representation_count_goal(source_length: ValueId, factor: u64) -> Option<Proposition> {
    if factor == 0 {
        return None;
    }
    Some(Proposition::LessOrEqual(
        value(source_length),
        literal(u64::MAX / factor),
    ))
}
/// The count goal a shared `WholeRepresentation` formation owns, from
/// the source collection's shape: `source_length * factor` fits `u64`,
/// where `factor` is how many target elements tile one source element.
pub fn whole_representation_region_goal<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    shape: &StructuralTypeShape,
    element: StructuralTypeId,
    region: ElementViewRegion,
    access: terminal_psi::StructuralAccess,
) -> Option<Proposition> {
    let ElementViewRegion::WholeRepresentation { source_length, .. } = region else {
        return None;
    };
    let Some(ElementViewRegionGeometry::WholeRepresentation { source, target, .. }) =
        element_view_shape_region_geometry(types, shape, element, region, access)
    else {
        return None;
    };
    whole_representation_count_goal(source_length, source.size.checked_div(target.size)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundedIntegerType, IntegerValue, Proposition};
    use terminal_psi::{
        ArrayExtent, StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
        TerminalIdentityIndex,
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
    fn representation_byte_extent_rejects_restricted_byte_arrays() {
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

        let array_of = |id, elem| {
            decl(
                id,
                StructuralTypeShape::FixedArray {
                    element: ty(elem),
                    length: ArrayExtent::Literal(16),
                },
            )
        };
        let types = [
            plain_u8,
            bounded_u8,
            requires_u8,
            linear_u8,
            array_of(5, 1),
            array_of(6, 2),
            array_of(7, 3),
            array_of(8, 4),
        ];

        assert_eq!(representation_byte_extent(types.iter(), ty(5)), Some(16));
        assert_eq!(representation_byte_extent(types.iter(), ty(6)), None);
        assert_eq!(representation_byte_extent(types.iter(), ty(7)), None);
        assert_eq!(representation_byte_extent(types.iter(), ty(8)), None);
    }
}
