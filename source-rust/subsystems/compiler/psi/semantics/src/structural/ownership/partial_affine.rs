// Support module for `structural`: computes live affine residuals and tests
// region vacancy after partial moves out of records, sums, and fixed arrays.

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

/// Tests typed coverage of a receiving region, not allocation or access
/// authority. A live sibling or missing ancestor cannot be erased by a
/// store into this region. Callers retain their own home and loan checks.
/// `missing` must be strictly sorted in lexicographic order.
pub(crate) fn structural_region_is_vacant(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    missing: &[Vec<StructuralPathSegment>],
    region: &[StructuralPathSegment],
    admitted_case: &impl Fn(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> bool {
    let Some(selected) = crate::runtime_structural_path_tip(types.iter(), root, region) else {
        return false;
    };
    // The storage walk normally supplies paths relative to the selected
    // root. For a nested region, its descendants form one contiguous run.
    let descendants = if region.is_empty() {
        missing
    } else {
        let mut span = 0..0;
        for (index, absent) in missing.iter().enumerate() {
            if absent.starts_with(region) {
                if span.is_empty() {
                    span.start = index;
                } else if span.end != index {
                    return false;
                }
                span.end = index + 1;
            } else if crate::structural_paths_may_overlap(absent, region) {
                // Even an exact match cannot override an overlapping path.
                return false;
            }
        }
        &missing[span]
    };
    if descendants
        .first()
        .is_some_and(|path| path.len() == region.len())
    {
        return true;
    }
    partition_slices(
        types,
        selected.id,
        descendants,
        None,
        region,
        0,
        &mut |path, case| admitted_case(path, case),
    )
    .is_some_and(|residuals| residuals.is_empty())
}

pub(crate) fn partial_affine_residuals(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved_paths: &[Vec<StructuralPathSegment>],
    max_residuals: usize,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    partition_slices(
        types,
        root_type,
        moved_paths,
        None,
        &[],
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
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    partition_slices(
        types,
        root_type,
        moved_paths,
        Some(regions),
        &[],
        max_residuals,
        admitted_case,
    )
}

type StructuralPaths = [Vec<StructuralPathSegment>];

/// Each input path starts with `root_path`. Validate its remaining segments
/// against `root_type` and check adjacent paths for order and prefix overlap.
fn partition_slices(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
    root_path: &[StructuralPathSegment],
    max_residuals: usize,
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    find_structural_type(types, root_type)?;
    let valid = |paths: &StructuralPaths, allow_root: bool| {
        paths.iter().all(|path| {
            let tail = &path[root_path.len()..];
            allow_root && tail.is_empty() || is_partial_affine_path(types, root_type, tail)
        }) && paths.windows(2).all(|pair| {
            // A strict difference before either path ends proves both
            // ordering and disjointness. The root prefix is already shared.
            let end = pair[0].len().min(pair[1].len());
            pair[0][root_path.len()..end] < pair[1][root_path.len()..end]
        })
    };
    if moved.is_empty() && regions.is_none()
        || !valid(moved, regions.is_some())
        || regions.is_some_and(|paths| !valid(paths, true))
    {
        return None;
    }
    if moved
        .first()
        .is_some_and(|path| path.len() == root_path.len())
        || regions.is_some_and(<[_]>::is_empty)
    {
        return Some(Vec::new());
    }
    let regions = regions.filter(|paths| {
        !paths
            .first()
            .is_some_and(|path| !(path.len() != root_path.len()))
    });
    if moved.is_empty() && regions.is_none() {
        return (max_residuals != 0).then(|| vec![(root_path.to_vec(), root_type)]);
    }
    // Two-pass walk: count first to enforce `max_residuals` before allocating,
    // so a large untouched array fails cleanly instead of materializing all paths.
    let mut residuals = Vec::new();
    // Case evidence refers to the full path, even for a nested receiving region.
    let mut prefix = root_path.to_vec();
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
    if count == 0 {
        return Some(residuals);
    }
    residuals.try_reserve_exact(count).ok()?;
    prefix.truncate(root_path.len());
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
    depth: usize,
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
) -> Option<u64> {
    if !(1..=64).contains(&length) {
        return None;
    }
    let mask = |paths: &StructuralPaths| {
        paths
            .iter()
            .try_fold(0u64, |bits, path| match &path[depth..] {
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

fn residual_path(
    prefix: &[StructuralPathSegment],
    segment: StructuralPathSegment,
) -> Vec<StructuralPathSegment> {
    let mut path = Vec::with_capacity(prefix.len() + 1);
    path.extend_from_slice(prefix);
    path.push(segment);
    path
}

fn visit(
    types: &[StructuralTypeDeclaration],
    current: StructuralTypeId,
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    if regions.is_some_and(<[_]>::is_empty) {
        return Some(0);
    }
    let declaration = find_structural_type(types, current)?;
    let depth = prefix.len();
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
            if let Some(mut remaining) = direct_array_mask(*length, depth, moved, regions) {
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
                        let segment = StructuralPathSegment::FixedIndex(u64::from(index));
                        residuals.push((residual_path(prefix, segment), *element));
                    }
                }
                return Some(count);
            }
            // Nested paths for one array element are contiguous. Count
            // untouched elements without enumerating a potentially huge array.
            let same_element = |left: &Vec<StructuralPathSegment>,
                                right: &Vec<StructuralPathSegment>| {
                left.get(depth) == right.get(depth)
            };
            if !emit && regions.is_none() {
                let touched = moved.chunk_by(same_element).count();
                count = usize::try_from(*length).ok()?.checked_sub(touched)?;
                if count > max_residuals {
                    return None;
                }
            }
            let mut visit_element = |index| {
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
                (count <= max_residuals).then_some(())
            };
            if emit && regions.is_none() {
                for index in (0..*length).rev() {
                    visit_element(index)?;
                }
            } else {
                // The typed projection check already validated both sets of
                // indices, including moves outside a requested region.
                for group in regions.unwrap_or(moved).chunk_by(same_element).rev() {
                    let StructuralPathSegment::FixedIndex(index) = group[0].get(depth)? else {
                        return None;
                    };
                    visit_element(*index)?;
                }
            }
        }
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            // Validated paths are sorted. Case segments precede common
            // fields, so both groups can borrow their original ranges.
            let is_payload = |path: &Vec<StructuralPathSegment>| {
                matches!(path.get(depth), Some(StructuralPathSegment::Case(_)))
            };
            let (payload_moves, common_moves) = moved.split_at(moved.partition_point(is_payload));
            let common = declaration.shape.direct_fields();
            // A common-field-only cleanup needs no case evidence.
            if !regions.is_some_and(|paths| !(paths.first().is_some_and(is_payload))) {
                let selected_case = match payload_moves.first().and_then(|path| path.get(depth)) {
                    Some(StructuralPathSegment::Case(case)) => *case,
                    _ => {
                        let mut matching =
                            cases.iter().filter(|case| admitted_case(prefix, case.id));
                        let case = matching.next()?;
                        matching.next().is_none().then_some(case.id)?
                    }
                };
                let selected = find_structural_case(cases, selected_case)?;
                let has_other_cases = payload_moves
                    .iter()
                    .any(|path| path[depth] != StructuralPathSegment::Case(selected_case));
                if (!common_moves.is_empty() && common.is_none())
                    || common_moves.iter().any(|path| {
                        !matches!(path.get(depth), Some(StructuralPathSegment::Field(_)))
                    })
                {
                    return None;
                }
                if has_other_cases {
                    // Across a join of match arms where every case moved out its
                    // payload, `payload_moves` holds vacancies from multiple cases.
                    // Prove unconditional vacancy only when every declared case
                    // has payload fields and every one of them is completely vacant.
                    if regions.is_some() || max_residuals != 0 || emit || cases.is_empty() {
                        return None;
                    }
                    for case in cases {
                        if case.fields.is_empty() {
                            return None;
                        }
                        let segment = StructuralPathSegment::Case(case.id);
                        let case_moves = child_paths(payload_moves, depth, &segment);
                        if case_moves.is_empty() {
                            return None;
                        }
                        if case_moves
                            .first()
                            .is_some_and(|path| path.len() == depth + 1)
                        {
                            continue;
                        }
                        prefix.push(segment);
                        let case_residuals = fields_residuals(
                            types,
                            &case.fields,
                            case_moves,
                            None,
                            prefix,
                            0,
                            residuals,
                            false,
                            admitted_case,
                        );
                        prefix.pop();
                        if case_residuals != Some(0) {
                            return None;
                        }
                    }
                } else {
                    prefix.push(StructuralPathSegment::Case(selected_case));
                    let case_regions = region_children(
                        regions,
                        depth,
                        &StructuralPathSegment::Case(selected_case),
                    );
                    count = fields_residuals(
                        types,
                        &selected.fields,
                        payload_moves,
                        case_regions,
                        prefix,
                        max_residuals,
                        residuals,
                        emit,
                        admitted_case,
                    )?;
                    prefix.pop();
                }
            }
            if let Some(common) = common {
                count = count.checked_add(fields_residuals(
                    types,
                    common,
                    common_moves,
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
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let mut count = 0_usize;
    for field in fields.iter().rev() {
        let segment = StructuralPathSegment::Field(field.identity);
        // A scoped cleanup does not inspect presentation or erasure of
        // sibling storage it was not asked to dispose.
        let field_regions = region_children(regions, prefix.len(), &segment);
        if field_regions.is_some_and(<[_]>::is_empty) {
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

// All paths in a run share the prefix already consumed by the walk.
// Their next segments are sorted, even when field declaration order differs.
fn child_paths<'a>(
    paths: &'a StructuralPaths,
    depth: usize,
    segment: &StructuralPathSegment,
) -> &'a StructuralPaths {
    let start = paths.partition_point(|path| path.get(depth) < Some(segment));
    let remaining = &paths[start..];
    let Some(first) = remaining.first() else {
        return &[];
    };
    if first.get(depth) != Some(segment) {
        return &[];
    }
    if first.len() == depth + 1 {
        // A whole-child path excludes any other entry with this prefix.
        return &remaining[..1];
    }
    let count = remaining.partition_point(|path| path.get(depth) == Some(segment));
    &remaining[..count]
}

fn region_children<'a>(
    regions: Option<&'a StructuralPaths>,
    depth: usize,
    segment: &StructuralPathSegment,
) -> Option<&'a StructuralPaths> {
    let children = child_paths(regions?, depth, segment);
    // An exact request covers the entire child. An empty run covers nothing.
    if children.first().is_some_and(|path| path.len() == depth + 1) {
        None
    } else {
        Some(children)
    }
}

fn child(
    types: &[StructuralTypeDeclaration],
    child_type: StructuralTypeId,
    segment: StructuralPathSegment,
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let regions = region_children(regions, prefix.len(), &segment);
    if regions.is_some_and(<[_]>::is_empty) {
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

fn child_with_regions(
    types: &[StructuralTypeDeclaration],
    child_type: StructuralTypeId,
    segment: StructuralPathSegment,
    moved: &StructuralPaths,
    regions: Option<&StructuralPaths>,
    prefix: &mut Vec<StructuralPathSegment>,
    max_residuals: usize,
    residuals: &mut Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>,
    emit: bool,
    admitted_case: &mut impl FnMut(&[StructuralPathSegment], StructuralCaseId) -> bool,
) -> Option<usize> {
    let descendants = child_paths(moved, prefix.len(), &segment);
    if descendants
        .first()
        .is_some_and(|path| path.len() == prefix.len() + 1)
    {
        // Validation rules out any other move below a whole-child move.
        return Some(0);
    }
    if descendants.is_empty() && regions.is_none() {
        if emit {
            if residuals.len() == max_residuals {
                return None;
            }
            residuals.push((residual_path(prefix, segment), child_type));
        }
        return Some(1);
    }
    prefix.push(segment);
    let count = visit(
        types,
        child_type,
        descendants,
        regions,
        prefix,
        max_residuals,
        residuals,
        emit,
        admitted_case,
    );
    prefix.pop();
    count
}
