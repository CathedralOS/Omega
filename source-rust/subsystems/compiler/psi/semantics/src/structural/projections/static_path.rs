// Support module for `structural`: evaluates constant/bounded runtime indices,
// path overlap predicates, canonical path tips, and qualification carriers.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerValue, Proposition, ScalarTerm, ScalarType,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    OperationKind, StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalMachine,
};

pub fn constant_runtime_index(machine: &TerminalMachine, index: ValueId) -> Option<u64> {
    let producer = exactly_one(machine.operations(), |operation| {
        operation
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == index)
    })?;
    let OperationKind::IntegerConstant { value } = producer.kind else {
        return None;
    };
    runtime_index_value(value)
}

fn runtime_index_value(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
        IntegerValue::Signed(value) => u64::try_from(value).ok(),
    }
}

pub(crate) fn runtime_index_bound(
    index: ValueId,
    index_type: ScalarType,
    extent: u64,
) -> Option<Proposition> {
    let integer_type = index_type.as_integer()?;
    if integer_type.is_address() {
        return None;
    }
    let extent_value = match integer_type.sign() {
        IntegerSign::Signed => IntegerValue::Signed(i128::from(extent)),
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(extent)),
    };
    // When the extent exceeds the carrier, every nonnegative index fits.
    let upper = if integer_type.admits(extent_value) {
        Some(Proposition::LessThan(
            ScalarTerm::value(index, index_type),
            ScalarTerm::integer(integer_type, extent_value).ok()?,
        ))
    } else {
        None
    };
    if integer_type.sign() == IntegerSign::Unsigned {
        return Some(upper.unwrap_or(Proposition::Truth));
    }
    let lower = Proposition::LessOrEqual(
        ScalarTerm::integer(integer_type, IntegerValue::Signed(0)).ok()?,
        ScalarTerm::value(index, index_type),
    );
    Some(match upper {
        Some(upper) => Proposition::Conjunction(vec![lower, upper]),
        None => lower,
    })
}

pub fn runtime_index_selects(value: IntegerValue, extent: u64) -> Option<u64> {
    runtime_index_value(value).filter(|&selected| selected < extent)
}

#[test]
fn runtime_index_selection_preserves_the_full_integer() {
    use IntegerValue::{Signed, Unsigned};

    let maximum = u128::from(u64::MAX);
    assert_eq!(runtime_index_selects(Signed(-1), u64::MAX), None);
    assert_eq!(runtime_index_selects(Signed(0), 0), None);
    assert_eq!(runtime_index_selects(Unsigned(0), 1), Some(0));
    assert_eq!(runtime_index_selects(Unsigned(7), 7), None);
    assert_eq!(
        runtime_index_selects(Signed(1_i128 << 63), u64::MAX),
        Some(1_u64 << 63)
    );
    assert_eq!(runtime_index_value(Unsigned(maximum)), Some(u64::MAX));
    assert_eq!(runtime_index_selects(Unsigned(maximum), u64::MAX), None);
    assert_eq!(runtime_index_selects(Unsigned(maximum + 1), 1), None);
    assert_eq!(runtime_index_selects(Signed(1_i128 << 64), 1), None);
}

#[test]
fn runtime_index_bounds_keep_only_representable_comparisons() {
    use IntegerSign::{Signed, Unsigned};
    use semantic_vocabulary::{IntegerType, MachineId, WidthParameter};

    let index = ValueId::new((1_u64 << 32) + 7).unwrap();
    let bound = |integer, extent| runtime_index_bound(index, ScalarType::Integer(integer), extent);
    let subject = |integer| ScalarTerm::value(index, ScalarType::Integer(integer));
    let lower = |integer| {
        Proposition::LessOrEqual(
            ScalarTerm::integer(integer, IntegerValue::Signed(0)).unwrap(),
            subject(integer),
        )
    };
    let upper = |integer, limit| {
        Proposition::LessThan(
            subject(integer),
            ScalarTerm::integer(integer, limit).unwrap(),
        )
    };

    let byte = IntegerType::new(Unsigned, 8).unwrap();
    assert_eq!(
        bound(byte, 255),
        Some(upper(byte, IntegerValue::Unsigned(255)))
    );
    assert_eq!(bound(byte, 256), Some(Proposition::Truth));
    let bit = IntegerType::new(Signed, 1).unwrap();
    assert_eq!(
        bound(bit, 0),
        Some(Proposition::Conjunction(vec![
            lower(bit),
            upper(bit, IntegerValue::Signed(0)),
        ]))
    );
    assert_eq!(bound(bit, 1), Some(lower(bit)));
    let word = IntegerType::new(Signed, 64).unwrap();
    assert_eq!(bound(word, 1_u64 << 63), Some(lower(word)));
    for integer in [
        IntegerType::new(Signed, 65).unwrap(),
        IntegerType::unbounded(Signed),
    ] {
        assert_eq!(
            bound(integer, u64::MAX),
            Some(Proposition::Conjunction(vec![
                lower(integer),
                upper(integer, IntegerValue::Signed(i128::from(u64::MAX))),
            ]))
        );
    }
    let width = WidthParameter {
        owner: MachineId::new(1).unwrap(),
        value: index,
    };
    assert_eq!(
        bound(IntegerType::parameterized(Unsigned, width), 8),
        Some(Proposition::Truth)
    );
    assert_eq!(bound(IntegerType::parameterized(Signed, width), 8), None);
    assert_eq!(bound(IntegerType::address(64).unwrap(), 8), None);
    assert_eq!(
        runtime_index_bound(
            index,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            8
        ),
        None
    );
}

pub fn structural_paths_select_same_location(
    left: &[StructuralPathSegment],
    right: &[StructuralPathSegment],
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| match (left, right) {
                (
                    StructuralPathSegment::RuntimeIndex { index: left, .. },
                    StructuralPathSegment::RuntimeIndex { index: right, .. },
                ) => left == right,
                _ => left == right,
            })
}

/// The right path may chain a borrowed base and projection suffix. Compare
/// them in one pass so a view or distinct cases can decide the result early.
pub fn structural_paths_may_overlap<'a>(
    left: &[StructuralPathSegment],
    right: impl IntoIterator<Item = &'a StructuralPathSegment>,
) -> bool {
    for (left, right) in left.iter().zip(right) {
        if matches!(left, StructuralPathSegment::RepresentationView { .. })
            || matches!(right, StructuralPathSegment::RepresentationView { .. })
        {
            return true;
        }
        if let (StructuralPathSegment::Case(left), StructuralPathSegment::Case(right)) =
            (left, right)
            && left != right
        {
            return true;
        }
        let overlaps = match (left, right) {
            (
                StructuralPathSegment::AllElements,
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedRange { .. },
            )
            | (
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedRange { .. },
                StructuralPathSegment::AllElements,
            ) => true,
            (
                StructuralPathSegment::FixedRange {
                    start: left_start,
                    end: left_end,
                },
                StructuralPathSegment::FixedRange {
                    start: right_start,
                    end: right_end,
                },
            ) => {
                left_start >= left_end
                    || right_start >= right_end
                    || (left_start < right_end && right_start < left_end)
            }
            (
                StructuralPathSegment::FixedRange { start, end },
                StructuralPathSegment::FixedIndex(index),
            )
            | (
                StructuralPathSegment::FixedIndex(index),
                StructuralPathSegment::FixedRange { start, end },
            ) => start >= end || (start <= index && index < end),
            (StructuralPathSegment::RuntimeIndex { .. }, _)
            | (_, StructuralPathSegment::RuntimeIndex { .. }) => true,
            _ => left == right,
        };
        if !overlaps {
            return false;
        }
    }
    true
}

#[test]
fn split_paths_preserve_case_view_and_range_decisions() {
    use StructuralPathSegment::{Case, FixedIndex, FixedRange, Referent, RepresentationView};
    let first = Case(semantic_vocabulary::StructuralCaseId::new(1).unwrap());
    let second = Case(semantic_vocabulary::StructuralCaseId::new(2).unwrap());
    let view = RepresentationView {
        structural_type: StructuralTypeId::new(1).unwrap(),
        stored_scalar: None,
    };
    let left = [first.clone(), FixedRange { start: 2, end: 5 }];
    for (right, expected) in [
        ([first.clone(), FixedIndex(4)], true),
        ([first, FixedIndex(5)], false),
        ([second, FixedIndex(5)], true),
        ([view, FixedIndex(5)], true),
        ([Referent, FixedIndex(4)], false),
    ] {
        for split in 0..=right.len() {
            let (base, suffix) = right.split_at(split);
            assert_eq!(
                structural_paths_may_overlap(&left, base.iter().chain(suffix)),
                expected
            );
        }
    }
    assert!(structural_paths_may_overlap(&left, &[]));
    assert!(structural_paths_may_overlap(
        &left[..1],
        left[..1].iter().chain(&[FixedIndex(5)])
    ));
}

pub fn canonical_structural_path_tip<'a>(
    declarations: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    canonical_projection_declaration(declarations, root, path, None, None, |_| {})
}

pub fn canonical_case_leaf_type<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<StructuralTypeId> {
    path.iter()
        .any(|segment| matches!(segment, CanonicalStructuralPathSegment::Case(_)))
        .then_some(())?;
    canonical_projection_type(types, root, path, None)
}

pub fn canonical_structural_storage_path<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<Vec<StructuralPathSegment>> {
    let mut storage = Vec::with_capacity(path.len());
    canonical_projection_type(types, root, path, Some(&mut storage))?;
    Some(storage)
}

pub(crate) fn canonical_storage_dependencies<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    dependencies: &mut impl Extend<StructuralTypeId>,
    include_root: bool,
) -> Option<()> {
    canonical_projection_declaration(types, root, path, None, Some(include_root), |id| {
        dependencies.extend(std::iter::once(id))
    })?;
    Some(())
}

/// Visit the exact owned carrier at each inline prefix until the path
/// crosses a referent, an inactive case, or a non-inline element.
pub fn visit_canonical_inline_carriers<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
    mut carrier: &'a StructuralTypeDeclaration,
    path: &[CanonicalStructuralPathSegment],
    mut visit: impl FnMut(usize, &'a StructuralTypeDeclaration),
) -> Option<()> {
    for (index, step) in path.iter().enumerate() {
        let next = match (step, &carrier.shape) {
            (
                CanonicalStructuralPathSegment::Field(identity),
                terminal_psi::record_or_mixed_shape_pattern!(fields),
            ) => {
                let field = exactly_one(fields.iter(), |field| field.id == *identity)?;
                if field.relevance.is_erased() {
                    return None;
                }
                match &field.field_type {
                    StructuralFieldType::Structural(child) => declaration(*child)?,
                    leaf if leaf.byte_sequence_carrier().is_some() => {
                        types.inline_carrier(field)?
                    }
                    leaf => types.leaf_declaration(&leaf.canonical_leaf_type()?)?,
                }
            }
            (CanonicalStructuralPathSegment::Field(_), _) => return None,
            (
                CanonicalStructuralPathSegment::FixedIndex(slot),
                StructuralTypeShape::FixedArray { element, length },
            ) => {
                if !length.literal().is_some_and(|length| *slot < length) {
                    return None;
                }
                declaration(*element)?
            }
            _ => break,
        };
        carrier = next;
        visit(index + 1, carrier);
    }
    Some(())
}

pub(crate) fn canonical_projection_type<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    storage: Option<&mut Vec<StructuralPathSegment>>,
) -> Option<StructuralTypeId> {
    canonical_projection_declaration(types, root, path, storage, None, |_| {})
        .map(|selected| selected.id)
}

fn canonical_projection_declaration<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    mut root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    mut storage: Option<&mut Vec<StructuralPathSegment>>,
    include_root: Option<bool>,
    mut on_dependency: impl FnMut(StructuralTypeId),
) -> Option<&'a StructuralTypeDeclaration> {
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for (ordinal, segment) in path.iter().enumerate() {
        if let Some(include_root) = include_root
            && (include_root || ordinal > 0)
        {
            on_dependency(root);
        }
        match segment {
            CanonicalStructuralPathSegment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Reference { referent, .. } = &types.unique(root)?.shape
                else {
                    return None;
                };
                if let Some(storage) = storage.as_mut() {
                    storage.push(StructuralPathSegment::Referent);
                }
                root = *referent;
            }
            CanonicalStructuralPathSegment::Case(identity) => {
                if case_fields.is_some() {
                    return None;
                }
                let cases = types.unique(root)?.shape.sum_cases()?;
                case_fields = Some(&exactly_one(cases.iter(), |case| case.id == *identity)?.fields);
                if let Some(storage) = storage.as_mut() {
                    storage.push(StructuralPathSegment::Case(*identity));
                }
            }
            CanonicalStructuralPathSegment::Field(identity) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => types.unique(root)?.shape.direct_fields()?,
                };
                let field = exactly_one(fields.iter(), |field| field.id == *identity)?;
                if field.relevance.is_erased() {
                    return None;
                }
                let child = match &field.field_type {
                    StructuralFieldType::Structural(child) => *child,
                    leaf if leaf.byte_sequence_carrier().is_some() => {
                        // The carrier row on this field identifies the stored descriptor.
                        types.inline_carrier(field)?.id
                    }
                    leaf => types.leaf_declaration(&leaf.canonical_leaf_type()?)?.id,
                };
                if let Some(storage) = storage.as_mut() {
                    storage.push(StructuralPathSegment::Field(field.identity));
                }
                root = child;
            }
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                root = match &types.unique(root)?.shape {
                    StructuralTypeShape::FixedArray { element, length }
                        if length
                            .literal()
                            .map_or(include_root.is_some(), |length| *index < length) =>
                    {
                        *element
                    }
                    StructuralTypeShape::ElementView { element, .. } => *element,
                    _ => return None,
                };
                if let Some(storage) = storage.as_mut() {
                    storage.push(StructuralPathSegment::FixedIndex(*index));
                }
            }
        }
    }
    if case_fields.is_some() && include_root.is_none() {
        return None;
    }
    let selected = types.unique(root)?;
    if let Some(include_root) = include_root
        && (include_root || !path.is_empty())
    {
        on_dependency(selected.id);
    }
    Some(selected)
}

pub fn structural_memberships_disjoint_from_write(
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[terminal_psi::StructuralPathQualification],
    written: &[StructuralPathSegment],
) -> bool {
    whole.is_empty()
        && projected
            .iter()
            .all(|row| !structural_paths_may_overlap(&row.path, written))
}

pub fn qualification_path_carrier<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    mut root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let mut cursor = path;
    loop {
        let count = cursor
            .iter()
            .position(|step| matches!(step, StructuralPathSegment::AllElements))
            .unwrap_or(cursor.len());
        let declaration =
            crate::runtime_structural_path_tip(types.clone(), root, &cursor[..count])?;
        if count == cursor.len() {
            return Some(declaration.id);
        }
        root = match declaration.shape {
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => element,
            _ => return None,
        };
        cursor = &cursor[count + 1..];
    }
}
