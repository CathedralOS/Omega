// Flattens structural element layouts to scalar leaves and checks bit-pattern
// compatibility for representation-view conversions.

use semantic_vocabulary::{BoundedIntegerType, IntegerValue, ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralFieldType, StructuralPathSegment, StructuralTypeShape,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElementRepresentationLeaf {
    pub path: Vec<StructuralPathSegment>, // Path from the element root to this scalar leaf.
    pub offset: u64, // Byte offset from the element root, reconciled via reference_storage_projection.
    pub scalar_type: ScalarType,
    pub bounds: Option<BoundedIntegerType>, // Present only for bounded integer fields.
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElementRepresentationLayout {
    pub size: u64, // Total byte size; nonzero when returned by element_representation_layout.
    pub alignment: u64, // Byte alignment of the element root.
    pub leaves: Vec<ElementRepresentationLeaf>, // Sorted by ascending byte offset.
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElementRepresentationRelation {
    pub source_layout: ElementRepresentationLayout,
    pub target_layout: ElementRepresentationLayout,
}

pub(crate) fn scalar_size(scalar: ScalarType) -> Option<u64> {
    match scalar {
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => Some(1),
        ScalarType::Integer(integer)
            if !integer.is_address() && matches!(integer.bits(), Some(8 | 16 | 32 | 64)) =>
        {
            Some(u64::from(integer.bits()? / 8))
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some(4),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some(8),
        _ => None,
    }
}
fn align(value: u64, alignment: u64) -> Option<u64> {
    value
        .checked_add(alignment.checked_sub(1)?)
        .map(|value| value / alignment * alignment)
}
fn scalar_layout(
    scalar: ScalarType,
    bounds: Option<BoundedIntegerType>,
) -> Option<ElementRepresentationLayout> {
    let size = scalar_size(scalar)?;
    Some(ElementRepresentationLayout {
        size,
        alignment: size,
        leaves: vec![ElementRepresentationLeaf {
            path: Vec::new(),
            offset: 0,
            scalar_type: scalar,
            bounds,
        }],
    })
}
pub(crate) fn element_representation_layout<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    element: StructuralTypeId,
) -> Option<ElementRepresentationLayout> {
    fn visit<'a>(
        types: impl crate::StructuralDeclarations<'a>,
        element: StructuralTypeId,
        active: &mut Vec<StructuralTypeId>,
        budget: &mut usize,
    ) -> Option<ElementRepresentationLayout> {
        *budget = budget.checked_sub(1)?;
        if active.len() >= 128 || active.contains(&element) {
            return None;
        }
        let row = types.unique(element)?;
        if row.owns_linear_claim
            || !row.requires.is_empty()
            || (row.scalar_restriction.is_some()
                && !matches!(row.shape, StructuralTypeShape::PrimitiveScalar(_)))
        {
            return None;
        }
        active.push(element);
        let mut layout = match &row.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => match &row.scalar_restriction {
                None => scalar_layout(*scalar, None)?,
                Some(StructuralFieldType::BoundedInteger(bounds))
                    if ScalarType::Integer(bounds.integer_type()) == *scalar =>
                {
                    scalar_layout(*scalar, Some(**bounds))?
                }
                Some(_) => return None,
            },
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let child = visit(types.clone(), *element, active, budget)?;
                let stride = align(child.size, child.alignment)?;
                let count = usize::try_from(*length)
                    .ok()?
                    .checked_mul(child.leaves.len())?;
                *budget = budget.checked_sub(count)?;
                let mut leaves = Vec::new();
                leaves.try_reserve_exact(count).ok()?;
                for index in 0..*length {
                    for leaf in &child.leaves {
                        let mut path = Vec::with_capacity(1 + leaf.path.len());
                        path.push(StructuralPathSegment::FixedIndex(index));
                        path.extend_from_slice(&leaf.path);
                        leaves.push(ElementRepresentationLeaf {
                            path,
                            offset: stride.checked_mul(index)?.checked_add(leaf.offset)?,
                            scalar_type: leaf.scalar_type,
                            bounds: leaf.bounds,
                        });
                    }
                }
                ElementRepresentationLayout {
                    size: stride.checked_mul(*length)?,
                    alignment: child.alignment,
                    leaves,
                }
            }
            StructuralTypeShape::Record { fields, storage }
                if !matches!(
                    storage,
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                        | terminal_psi::StructuralRecordStorage::Accessor(_)
                ) =>
            {
                let mut leaves = Vec::new();
                for field in fields {
                    if field.relevance.is_erased() {
                        return None;
                    }
                    let child = match &field.field_type {
                        StructuralFieldType::Scalar(scalar) => scalar_layout(*scalar, None)?,
                        StructuralFieldType::BoundedInteger(bounds) => scalar_layout(
                            ScalarType::Integer(bounds.integer_type()),
                            Some(**bounds),
                        )?,
                        StructuralFieldType::IeeeFloat(format) => {
                            scalar_layout(ScalarType::IeeeFloat(*format), None)?
                        }
                        StructuralFieldType::Structural(child) => {
                            visit(types.clone(), *child, active, budget)?
                        }
                        _ => return None,
                    };
                    *budget = budget.checked_sub(child.leaves.len())?;
                    leaves.try_reserve(child.leaves.len()).ok()?;
                    for leaf in child.leaves {
                        let mut path = Vec::with_capacity(1 + leaf.path.len());
                        path.push(StructuralPathSegment::Field(field.identity));
                        path.extend(leaf.path);
                        leaves.push(ElementRepresentationLeaf {
                            path,
                            offset: leaf.offset,
                            scalar_type: leaf.scalar_type,
                            bounds: leaf.bounds,
                        });
                    }
                }
                ElementRepresentationLayout {
                    size: 0,
                    alignment: 1,
                    leaves,
                }
            }
            _ => return None,
        };
        let (size, alignment) = crate::reference_storage_layout(types.clone(), element)?;
        for leaf in &mut layout.leaves {
            let projection =
                crate::reference_storage_projection(types.clone(), element, &leaf.path)?;
            if projection.logical_scalar != leaf.scalar_type
                || projection.stored_scalar != leaf.scalar_type
            {
                return None;
            }
            leaf.offset = projection.byte_offset;
        }
        layout.size = size;
        layout.alignment = alignment;
        if layout.leaves.len() > 1 && !layout.leaves.is_sorted_by_key(|leaf| leaf.offset) {
            layout.leaves.sort_by_key(|leaf| leaf.offset);
        }
        active.pop();
        (layout.size != 0 && !layout.leaves.is_empty()).then_some(layout)
    }
    visit(types, element, &mut Vec::new(), &mut 16384)
}

// Two's-complement signed ranges that straddle zero wrap around the unsigned
// bit-pattern boundary (e.g. -1..=1 in 8 bits is [0, 1] U [255, 255]), so we
// represent a leaf's valid bit patterns as at most two inclusive u64 intervals.
#[derive(Clone, Copy, PartialEq, Eq)]
struct BitIntervals {
    items: [(u64, u64); 2], // Inclusive unsigned bit-pattern intervals; only items[..len] are live.
    len: usize,             // Always 1 or 2.
}

impl BitIntervals {
    const fn one(range: (u64, u64)) -> Self {
        Self {
            items: [range, (0, 0)],
            len: 1,
        }
    }

    const fn two(first: (u64, u64), second: (u64, u64)) -> Self {
        Self {
            items: [first, second],
            len: 2,
        }
    }

    fn as_slice(&self) -> &[(u64, u64)] {
        &self.items[..self.len]
    }
}

fn bit_intervals(leaf: &ElementRepresentationLeaf) -> Option<BitIntervals> {
    let bits = scalar_size(leaf.scalar_type)?.checked_mul(8)?;
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let Some(bounds) = leaf.bounds else {
        return Some(BitIntervals::one((
            0,
            if leaf.scalar_type == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            {
                1
            } else {
                mask
            },
        )));
    };
    if leaf.scalar_type != ScalarType::Integer(bounds.integer_type()) {
        return None;
    }
    let intervals = match (bounds.minimum(), bounds.maximum()) {
        (IntegerValue::Unsigned(minimum), IntegerValue::Unsigned(maximum)) => {
            BitIntervals::one((u64::try_from(minimum).ok()?, u64::try_from(maximum).ok()?))
        }
        (IntegerValue::Signed(minimum), IntegerValue::Signed(maximum)) => {
            let minimum = i64::try_from(minimum).ok()?;
            let maximum = i64::try_from(maximum).ok()?;
            if minimum < 0 && maximum >= 0 {
                let first = (0, maximum as u64);
                let second = ((minimum as u64) & mask, mask);
                if first.1.saturating_add(1) >= second.0 {
                    BitIntervals::one((first.0, second.1))
                } else {
                    BitIntervals::two(first, second)
                }
            } else {
                BitIntervals::one(((minimum as u64) & mask, (maximum as u64) & mask))
            }
        }
        _ => return None,
    };
    Some(intervals)
}
pub fn element_representation_relation<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    source: StructuralTypeId,
    target: StructuralTypeId,
    access: StructuralAccess,
) -> Option<ElementRepresentationRelation> {
    if !matches!(access, terminal_psi::reading_borrow_pair_pattern!()) {
        return None;
    }
    let source_layout = element_representation_layout(types.clone(), source)?;
    let target_layout = element_representation_layout(types, target)?;
    if source_layout.size != target_layout.size
        || source_layout.alignment != target_layout.alignment
        || source_layout.leaves.len() != target_layout.leaves.len()
    {
        return None;
    }
    for (source, target) in source_layout.leaves.iter().zip(&target_layout.leaves) {
        if source.offset != target.offset
            || scalar_size(source.scalar_type)? != scalar_size(target.scalar_type)?
        {
            return None;
        }
        let source = bit_intervals(source)?;
        let target = bit_intervals(target)?;
        // Shared views only read, so every valid source bit pattern must be
        // valid in the target. Mutable views can also write back through the
        // target, so both sides must admit the exact same set of bit patterns.
        if !source.as_slice().iter().all(|(low, high)| {
            target
                .as_slice()
                .iter()
                .any(|(other_low, other_high)| other_low <= low && high <= other_high)
        }) || (access == StructuralAccess::MutableBorrow && source != target)
        {
            return None;
        }
    }
    Some(ElementRepresentationRelation {
        source_layout,
        target_layout,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::BindingRelevance;
    use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
    use terminal_psi::{
        StructuralFieldDeclaration, StructuralMultiplicity, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn single_field_record(id: u64, field_type: StructuralFieldType) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    id: StructuralFieldId::new(id).unwrap(),
                    identity: TerminalIdentityIndex(100 + id as u32),
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                    field_type,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        }
    }

    #[test]
    fn element_representation_rejects_atomic_and_atomic_bounded_fields() {
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let bounds = BoundedIntegerType::new(
            u32_type,
            IntegerValue::Unsigned(0u64.into()),
            IntegerValue::Unsigned(10u64.into()),
        )
        .unwrap();
        let plain_scalar = single_field_record(
            1,
            StructuralFieldType::Scalar(ScalarType::Integer(u32_type)),
        );
        let plain_bounded = single_field_record(
            2,
            StructuralFieldType::BoundedInteger(std::sync::Arc::new(bounds)),
        );
        let plain_bounded_copy = single_field_record(
            3,
            StructuralFieldType::BoundedInteger(std::sync::Arc::new(bounds)),
        );
        let atomic_scalar = single_field_record(
            4,
            StructuralFieldType::Atomic(ScalarType::Integer(u32_type)),
        );
        let atomic_bounded = single_field_record(
            5,
            StructuralFieldType::AtomicBoundedInteger(std::sync::Arc::new(bounds)),
        );
        let types = [
            plain_scalar,
            plain_bounded,
            plain_bounded_copy,
            atomic_scalar,
            atomic_bounded,
        ];
        let id = |raw| StructuralTypeId::new(raw).unwrap();

        assert!(
            element_representation_relation(
                types.iter(),
                id(2),
                id(1),
                StructuralAccess::SharedBorrow
            )
            .is_some()
        );
        assert!(
            element_representation_relation(
                types.iter(),
                id(2),
                id(1),
                StructuralAccess::MutableBorrow
            )
            .is_none()
        );
        assert!(
            element_representation_relation(
                types.iter(),
                id(2),
                id(3),
                StructuralAccess::MutableBorrow
            )
            .is_some()
        );

        for access in [
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
        ] {
            for (source, target) in [
                (1, 4),
                (4, 1),
                (4, 4),
                (1, 5),
                (5, 1),
                (2, 5),
                (5, 2),
                (5, 5),
            ] {
                assert!(
                    element_representation_relation(types.iter(), id(source), id(target), access)
                        .is_none(),
                    "expected atomic representation relation ({source} -> {target}, {access:?}) to be rejected"
                );
            }
        }
    }

    #[test]
    fn element_representation_enforces_scalar_restrictions_requires_claims_and_access_storage() {
        use semantic_vocabulary::{
            AuthoredRecordStorage, Proposition, ScalarRefinement, ScalarTerm,
        };

        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let bounds = BoundedIntegerType::new(
            u32_type,
            IntegerValue::Unsigned(1u64.into()),
            IntegerValue::Unsigned(10u64.into()),
        )
        .unwrap();
        let refined = ScalarRefinement::new(
            u32_scalar,
            Proposition::LessOrEqual(
                ScalarTerm::integer(u32_type, IntegerValue::Unsigned(1)).unwrap(),
                ScalarTerm::value(ScalarRefinement::SUBJECT, u32_scalar),
            ),
        )
        .unwrap();
        let primitive = |id, scalar_restriction| StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction,
            shape: StructuralTypeShape::PrimitiveScalar(u32_scalar),
        };
        let authored = AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        };

        let plain_prim = primitive(1, None);
        let bounded_prim = primitive(
            2,
            Some(StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                bounds,
            ))),
        );
        let refined_prim = primitive(
            3,
            Some(StructuralFieldType::RefinedScalar(std::sync::Arc::new(
                refined,
            ))),
        );
        let mut requires_record = single_field_record(4, StructuralFieldType::Scalar(u32_scalar));
        requires_record.requires.push(Proposition::Truth);
        let mut linear_record = single_field_record(5, StructuralFieldType::Scalar(u32_scalar));
        linear_record.owns_linear_claim = true;
        let mut access_view_record =
            single_field_record(6, StructuralFieldType::Scalar(u32_scalar));
        if let StructuralTypeShape::Record { storage, .. } = &mut access_view_record.shape {
            *storage = StructuralRecordStorage::AccessView(authored);
        }
        let mut accessor_record = single_field_record(7, StructuralFieldType::Scalar(u32_scalar));
        if let StructuralTypeShape::Record { storage, .. } = &mut accessor_record.shape {
            *storage = StructuralRecordStorage::Accessor(authored);
        }

        let types = [
            plain_prim,
            bounded_prim,
            refined_prim,
            requires_record,
            linear_record,
            access_view_record,
            accessor_record,
        ];
        let id = |raw| StructuralTypeId::new(raw).unwrap();

        // Bounded primitive scalar weakens under SharedBorrow, but cannot strengthen or widen mutably.
        assert!(
            element_representation_relation(
                types.iter(),
                id(2),
                id(1),
                StructuralAccess::SharedBorrow
            )
            .is_some()
        );
        assert!(
            element_representation_relation(
                types.iter(),
                id(1),
                id(2),
                StructuralAccess::SharedBorrow
            )
            .is_none()
        );
        assert!(
            element_representation_relation(
                types.iter(),
                id(2),
                id(1),
                StructuralAccess::MutableBorrow
            )
            .is_none()
        );
        // Raw-byte representation_element_layout must also reject bounded primitive scalars.
        assert!(crate::representation_element_layout(types.iter(), id(1)).is_some());
        assert!(crate::representation_element_layout(types.iter(), id(2)).is_none());

        // Refined primitive scalar, requires/linear records, and access-view/accessor records fail closed.
        for rejected in [3, 4, 5, 6, 7] {
            assert!(
                element_representation_layout(types.iter(), id(rejected)).is_none(),
                "expected type {rejected} to be rejected by element_representation_layout"
            );
        }
    }
}
