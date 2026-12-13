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
    let subject = ScalarTerm::value(index, index_type);
    let mut conjuncts = Vec::with_capacity(2);
    if integer_type.sign() == IntegerSign::Signed {
        conjuncts.push(Proposition::LessOrEqual(
            ScalarTerm::integer(integer_type, IntegerValue::Signed(0)).ok()?,
            subject.clone(),
        ));
    }
    let extent_value = match integer_type.sign() {
        IntegerSign::Signed => IntegerValue::Signed(i128::from(extent)),
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(extent)),
    };
    if integer_type.admits(extent_value) {
        conjuncts.push(Proposition::LessThan(
            subject,
            ScalarTerm::integer(integer_type, extent_value).ok()?,
        ));
    }
    Some(match conjuncts.len() {
        0 => Proposition::Truth,
        1 => conjuncts.pop().expect("one conjunct"),
        _ => Proposition::Conjunction(conjuncts),
    })
}

pub fn runtime_index_selects(value: IntegerValue, extent: u64) -> Option<u64> {
    let selected = match value {
        IntegerValue::Unsigned(value) => u64::try_from(value).ok()?,
        IntegerValue::Signed(value) => u64::try_from(value).ok()?,
    };
    (selected < extent).then_some(selected)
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
    let declaration = |identity| declarations.unique(identity);
    canonical_projection_declaration_with_lookup(
        declarations.clone(),
        declaration,
        root,
        path,
        None,
        None,
    )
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
    let declaration = |identity| types.unique(identity);
    let mut record = |id| dependencies.extend(std::iter::once(id));
    canonical_projection_type_with_lookup(
        types.clone(),
        declaration,
        root,
        path,
        None,
        Some((include_root, &mut record)),
    )?;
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
    let declaration = |identity| types.unique(identity);
    canonical_projection_declaration_with_lookup(
        types.clone(),
        declaration,
        root,
        path,
        storage,
        None,
    )
    .map(|selected| selected.id)
}

fn canonical_projection_type_with_lookup<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    storage: Option<&mut Vec<StructuralPathSegment>>,
    dependencies: Option<(bool, &mut dyn FnMut(StructuralTypeId))>,
) -> Option<StructuralTypeId> {
    canonical_projection_declaration_with_lookup(
        types,
        declaration,
        root,
        path,
        storage,
        dependencies,
    )
    .map(|selected| selected.id)
}

fn canonical_projection_declaration_with_lookup<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
    mut root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    mut storage: Option<&mut Vec<StructuralPathSegment>>,
    mut dependencies: Option<(bool, &mut dyn FnMut(StructuralTypeId))>,
) -> Option<&'a StructuralTypeDeclaration> {
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for (ordinal, segment) in path.iter().enumerate() {
        if let Some((include_root, dependencies)) = dependencies.as_mut()
            && (*include_root || ordinal > 0)
        {
            dependencies(root);
        }
        match segment {
            CanonicalStructuralPathSegment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Reference { referent, .. } = &declaration(root)?.shape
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
                let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) = &declaration(root)?.shape
                else {
                    return None;
                };
                case_fields = Some(&exactly_one(cases.iter(), |case| case.id == *identity)?.fields);
                if let Some(storage) = storage.as_mut() {
                    storage.push(StructuralPathSegment::Case(*identity));
                }
            }
            CanonicalStructuralPathSegment::Field(identity) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &declaration(root)?.shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields,
                        _ => return None,
                    },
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
                root = match &declaration(root)?.shape {
                    StructuralTypeShape::FixedArray { element, length }
                        if length
                            .literal()
                            .map_or(dependencies.is_some(), |length| *index < length) =>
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
    if !(case_fields.is_none() || dependencies.is_some()) {
        return None;
    }
    let selected = declaration(root)?;
    if let Some((include_root, dependencies)) = dependencies
        && (include_root || !path.is_empty())
    {
        dependencies(selected.id);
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
