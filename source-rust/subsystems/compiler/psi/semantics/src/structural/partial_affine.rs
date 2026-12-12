use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    find_structural_case, find_structural_type,
};

fn is_partial_affine_path(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    !path.is_empty()
        && path.iter().all(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Case(_)
            )
        })
        && crate::runtime_structural_path_tip(types.iter(), root, path).is_some()
}

fn contains_sorted_path(
    sorted: &[Vec<StructuralPathSegment>],
    target: &[StructuralPathSegment],
) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match target.cmp(first.as_slice()) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    match target.cmp(sorted[last_index].as_slice()) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index]
        .binary_search_by(|entry| entry.as_slice().cmp(target))
        .is_ok()
}

/// Tests typed coverage of a receiving region, not allocation or access
/// authority. A live sibling or missing ancestor cannot be erased by a
/// store into this region. Callers retain their own home and loan checks.
/// `missing` must be strictly sorted in lexicographic order.
pub(crate) fn structural_region_is_vacant(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    missing: &[Vec<StructuralPathSegment>],
    region: &[StructuralPathSegment],
    admitted_case: &dyn Fn(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> bool {
    let Some(selected) = crate::runtime_structural_path_tip(types.iter(), root, region) else {
        return false;
    };
    if missing.iter().any(|absent| {
        crate::structural_paths_may_overlap(absent, region) && !absent.starts_with(region)
    }) {
        return false;
    }
    if contains_sorted_path(missing, region) {
        return true;
    }
    let children: Vec<&[StructuralPathSegment]> = missing
        .iter()
        .filter_map(|absent| absent.strip_prefix(region))
        .collect();
    // The counting pass proves an empty typed complement before any
    // output is allocated or untouched array elements are enumerated.
    let region_len = region.len();
    let mut selected_path = region.to_vec();
    let mut admit = |path: &[StructuralPathSegment], case| {
        selected_path.truncate(region_len);
        selected_path.extend_from_slice(path);
        admitted_case(&selected_path, case)
    };
    partition_slices(types, selected.id, &children, None, 0, &mut admit)
        .is_some_and(|residuals| residuals.is_empty())
}

pub(crate) fn partial_affine_residuals(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved_paths: &[Vec<StructuralPathSegment>],
    max_residuals: usize,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    partition(
        types,
        root_type,
        moved_paths,
        None,
        max_residuals,
        &mut |_, _| false,
    )
}

/// Keeps only live residuals within the requested regions. Reconverging
/// arrivals use the successor's vacancies as regions and their own moves
/// as exclusions. The existing typed walk retains declaration order and
/// proves the output bound before enumerating array elements.
#[cfg(test)]
pub(crate) fn partial_affine_residuals_in_regions(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved_paths: &[Vec<StructuralPathSegment>],
    regions: &[Vec<StructuralPathSegment>],
    max_residuals: usize,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    partial_affine_residuals_in_regions_with_cases(
        types,
        root_type,
        moved_paths,
        regions,
        max_residuals,
        &mut |_, _| false,
    )
}

pub(crate) fn partial_affine_residuals_in_regions_with_cases(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved_paths: &[Vec<StructuralPathSegment>],
    regions: &[Vec<StructuralPathSegment>],
    max_residuals: usize,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    partition(
        types,
        root_type,
        moved_paths,
        Some(regions),
        max_residuals,
        admitted_case,
    )
}

fn partition(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved_paths: &[Vec<StructuralPathSegment>],
    regions: Option<&[Vec<StructuralPathSegment>]>,
    max_residuals: usize,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    let moved = moved_paths.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let regions = regions.map(|paths| paths.iter().map(Vec::as_slice).collect::<Vec<_>>());
    partition_slices(
        types,
        root_type,
        &moved,
        regions.as_deref(),
        max_residuals,
        admitted_case,
    )
}

/// Partition `root_type` using strictly lexicographically sorted `moved` and
/// optional `regions` path slices. Because inputs are sorted, strict order and
/// prefix overlap are checked in O(N) over adjacent pairs instead of O(N^2).
fn partition_slices(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved: &[&[StructuralPathSegment]],
    regions: Option<&[&[StructuralPathSegment]]>,
    max_residuals: usize,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    find_structural_type(types, root_type)?;
    let valid = |paths: &[&[StructuralPathSegment]], allow_root: bool| {
        paths.iter().all(|path| {
            allow_root && path.is_empty() || is_partial_affine_path(types, root_type, path)
        }) && paths
            .windows(2)
            .all(|pair| pair[0] < pair[1] && !pair[1].starts_with(pair[0]))
    };
    if moved.is_empty() && regions.is_none()
        || !valid(moved, regions.is_some())
        || regions.is_some_and(|paths| !valid(paths, true))
    {
        return None;
    }
    if moved.iter().any(|path| path.is_empty()) || regions.is_some_and(<[_]>::is_empty) {
        return Some(Vec::new());
    }
    let regions = regions.filter(|paths| !paths.iter().any(|path| path.is_empty()));
    if moved.is_empty() && regions.is_none() {
        return (max_residuals != 0).then(|| vec![(Vec::new(), root_type)]);
    }
    let mut residuals = Vec::new();
    let mut prefix = Vec::new();
    let count = visit(
        types,
        root_type,
        moved,
        regions,
        &mut prefix,
        max_residuals,
        &mut residuals,
        false,
        admitted_case,
    )?;
    if count > max_residuals {
        return None;
    }
    residuals.try_reserve_exact(count).ok()?;
    prefix.clear();
    let emitted = visit(
        types,
        root_type,
        moved,
        regions,
        &mut prefix,
        max_residuals,
        &mut residuals,
        true,
        admitted_case,
    )?;
    (emitted == count && residuals.len() == count).then_some(residuals)
}

// A direct move or cleanup scope names a whole element. Nested paths and
// wider arrays still need the typed walk.
fn direct_array_mask(
    length: u64,
    moved: &[&[StructuralPathSegment]],
    regions: Option<&[&[StructuralPathSegment]]>,
) -> Option<u64> {
    if !(1..=64).contains(&length) {
        return None;
    }
    let mask = |paths: &[&[StructuralPathSegment]]| {
        paths.iter().try_fold(0u64, |bits, path| match *path {
            [StructuralPathSegment::FixedIndex(index)] if *index < length => {
                Some(bits | (1u64 << index))
            }
            _ => None,
        })
    };
    let requested = match regions {
        Some(paths) => mask(paths)?,
        None => u64::MAX >> (64 - length),
    };
    Some(requested & !mask(moved)?)
}

fn visit(
    types: &[StructuralTypeDeclaration],
    current: StructuralTypeId,
    moved: &[&[StructuralPathSegment]],
    regions: Option<&[&[StructuralPathSegment]]>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    if regions.is_some_and(<[_]>::is_empty) {
        return Some(0);
    }
    let declaration = find_structural_type(types, current)?;
    let mut count = 0usize;
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            if fields.is_empty() {
                return None;
            }
            count = fields_residuals(
                types,
                fields,
                moved,
                regions,
                prefix,
                max_residuals,
                residuals,
                emit,
                admitted_case,
            )?;
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if *length != 0 => {
            if let Some(mut remaining) = direct_array_mask(*length, moved, regions) {
                count = remaining.count_ones() as usize;
                if count > max_residuals {
                    return None;
                }
                if emit {
                    if residuals.len().checked_add(count)? > max_residuals {
                        return None;
                    }
                    while remaining != 0 {
                        let index = 63 - remaining.leading_zeros();
                        remaining ^= 1u64 << index;
                        let mut path = Vec::with_capacity(prefix.len() + 1);
                        path.extend_from_slice(prefix);
                        path.push(StructuralPathSegment::FixedIndex(u64::from(index)));
                        residuals.push((path, *element));
                    }
                }
                return Some(count);
            }
            let mut touched = moved
                .iter()
                .map(|path| match path.first()? {
                    StructuralPathSegment::FixedIndex(index) if index < length => Some(*index),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            touched.sort_unstable();
            touched.dedup();
            if !emit && regions.is_none() {
                count = usize::try_from(*length).ok()?.checked_sub(touched.len())?;
            }
            let requested = if let Some(regions) = regions {
                let mut req = regions
                    .iter()
                    .map(|path| match path.first()? {
                        StructuralPathSegment::FixedIndex(index) if index < length => Some(*index),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                req.sort_unstable();
                req.dedup();
                req
            } else {
                touched
            };
            let indexes = (0..if emit && regions.is_none() {
                *length
            } else {
                0
            })
                .rev()
                .chain(
                    requested
                        .into_iter()
                        .rev()
                        .filter(|_| regions.is_some() || !emit),
                );
            for index in indexes {
                count = count.checked_add(child(
                    types,
                    *element,
                    StructuralPathSegment::FixedIndex(index),
                    moved,
                    regions,
                    prefix,
                    max_residuals,
                    residuals,
                    emit,
                    admitted_case,
                )?)?;
                if count > max_residuals {
                    return None;
                }
            }
        }
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            // A common-field cleanup does not observe the case. Retain
            // the payload namespace only when the receiving scope asks
            // for it; a requested payload still needs actual membership.
            let payload_regions = regions.map(|paths| {
                paths
                    .iter()
                    .copied()
                    .filter(|path| matches!(path.first(), Some(StructuralPathSegment::Case(_))))
                    .collect::<Vec<_>>()
            });
            if payload_regions
                .as_ref()
                .is_none_or(|paths| !paths.is_empty())
            {
                let selected_case = moved
                    .iter()
                    .find_map(|path| match path.first() {
                        Some(StructuralPathSegment::Case(case)) => Some(*case),
                        _ => None,
                    })
                    .or_else(|| {
                        let mut matching =
                            cases.iter().filter(|case| admitted_case(prefix, case.id));
                        let case = matching.next()?;
                        matching.next().is_none().then_some(case.id)
                    })?;
                let selected = find_structural_case(cases, selected_case)?;
                if moved.iter().any(|path| match path.first() {
                    Some(StructuralPathSegment::Case(case)) => *case != selected_case,
                    Some(StructuralPathSegment::Field(_)) => {
                        declaration.shape.direct_fields().is_none()
                    }
                    _ => true,
                }) {
                    return None;
                }
                let payload_moves = moved
                    .iter()
                    .filter_map(|path| {
                        matches!(path.first(), Some(StructuralPathSegment::Case(_)))
                            .then_some(&path[1..])
                    })
                    .collect::<Vec<_>>();
                prefix.push(StructuralPathSegment::Case(selected_case));
                let case_regions = region_children(
                    payload_regions.as_deref(),
                    StructuralPathSegment::Case(selected_case),
                );
                count = fields_residuals(
                    types,
                    &selected.fields,
                    &payload_moves,
                    case_regions.as_deref(),
                    prefix,
                    max_residuals,
                    residuals,
                    emit,
                    admitted_case,
                )?;
                prefix.pop();
            }
            if let Some(common) = declaration.shape.direct_fields() {
                let common_moves = moved
                    .iter()
                    .copied()
                    .filter(|path| matches!(path.first(), Some(StructuralPathSegment::Field(_))))
                    .collect::<Vec<_>>();
                count = count.checked_add(fields_residuals(
                    types,
                    common,
                    &common_moves,
                    regions,
                    prefix,
                    max_residuals,
                    residuals,
                    emit,
                    admitted_case,
                )?)?;
            }
        }
        _ => return None,
    }
    (count <= max_residuals).then_some(count)
}

fn fields_residuals(
    types: &[StructuralTypeDeclaration],
    fields: &[terminal_psi::StructuralFieldDeclaration],
    moved: &[&[StructuralPathSegment]],
    regions: Option<&[&[StructuralPathSegment]]>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let mut count = 0_usize;
    for field in fields.iter().rev() {
        let segment = StructuralPathSegment::Field(field.identity);
        // A scoped cleanup does not inspect presentation or erasure of
        // sibling storage it was not asked to dispose.
        let field_regions = region_children(regions, segment.clone());
        if field_regions.as_ref().is_some_and(Vec::is_empty) {
            continue;
        }
        if field.relevance.is_erased() {
            return None;
        }
        let child_type = match &field.field_type {
            StructuralFieldType::Structural(child) => Some(*child),
            scalar if scalar.scalar_type().is_some() => None,
            bytes => match bytes.byte_sequence_carrier()? {
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => None,
                _ => Some(crate::inline_carrier_declaration(types.iter(), field)?.id),
            },
        };
        if let Some(child_type) = child_type {
            count = count.checked_add(child_with_regions(
                types,
                child_type,
                segment,
                moved,
                field_regions,
                prefix,
                max_residuals,
                residuals,
                emit,
                admitted_case,
            )?)?;
        }
    }
    (count <= max_residuals).then_some(count)
}

fn region_children<'a>(
    regions: Option<&[&'a [StructuralPathSegment]]>,
    segment: StructuralPathSegment,
) -> Option<Vec<&'a [StructuralPathSegment]>> {
    let paths = regions?
        .iter()
        .filter_map(|path| {
            let (head, tail) = path.split_first()?;
            (*head == segment).then_some(tail)
        })
        .collect::<Vec<_>>();
    (!paths.iter().any(|path| path.is_empty())).then_some(paths)
}

#[allow(clippy::too_many_arguments)]
fn child(
    types: &[StructuralTypeDeclaration],
    child_type: StructuralTypeId,
    segment: StructuralPathSegment,
    moved: &[&[StructuralPathSegment]],
    regions: Option<&[&[StructuralPathSegment]]>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let regions = region_children(regions, segment.clone());
    if regions.as_ref().is_some_and(Vec::is_empty) {
        return Some(0);
    }
    child_with_regions(
        types,
        child_type,
        segment,
        moved,
        regions,
        prefix,
        max_residuals,
        residuals,
        emit,
        admitted_case,
    )
}

#[allow(clippy::too_many_arguments)]
fn child_with_regions(
    types: &[StructuralTypeDeclaration],
    child_type: StructuralTypeId,
    segment: StructuralPathSegment,
    moved: &[&[StructuralPathSegment]],
    regions: Option<Vec<&[StructuralPathSegment]>>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut dyn FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let descendants = moved
        .iter()
        .filter_map(|path| {
            let (head, tail) = path.split_first()?;
            (head == &segment).then_some(tail)
        })
        .collect::<Vec<_>>();
    prefix.push(segment);
    let count = if descendants.is_empty() && regions.is_none() {
        if emit {
            if residuals.len() == max_residuals {
                return None;
            }
            residuals.push((prefix.clone(), child_type));
        }
        1
    } else if descendants.iter().all(|path| !path.is_empty()) {
        visit(
            types,
            child_type,
            &descendants,
            regions.as_deref(),
            prefix,
            max_residuals,
            residuals,
            emit,
            admitted_case,
        )?
    } else if descendants.len() != 1 {
        return None;
    } else {
        0
    };
    prefix.pop();
    Some(count)
}
