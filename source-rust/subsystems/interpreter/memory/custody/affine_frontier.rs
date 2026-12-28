// Affine cleanup frontier construction, range lookup, linear-region exclusion, and projection splitting.

use super::*;

pub(crate) fn bind_affine_frontier(
    parameters: &[StructuralParameterDeclaration],
    values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
) -> Result<crate::SortedIdSet<StructuralAffineDiscard>, TerminalInterpretError> {
    bind_affine_frontier_types(parameters, structural_types, |place| {
        values.get(&place).map(|value| value.structural_type)
    })
}

pub(crate) fn bind_affine_frontier_types(
    parameters: &[StructuralParameterDeclaration],
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    source_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> Result<crate::SortedIdSet<StructuralAffineDiscard>, TerminalInterpretError> {
    let mut frontier = crate::SortedIdSet::new();
    for parameter in parameters.iter().filter(|parameter| {
        parameter.multiplicity == StructuralMultiplicity::Affine
            && (parameter.access == StructuralAccess::Owned
                || terminal_semantics::view_descriptor_parameter(parameter, *structural_types))
    }) {
        let structural_type = source_type(parameter.place).ok_or(
            TerminalInterpretError::VerifiedStructuralPlaceMissing(parameter.place),
        )?;
        if structural_type != parameter.structural_type
            || !frontier.insert(StructuralAffineDiscard {
                place: parameter.place,
                path: Vec::new(),
                structural_type: parameter.structural_type,
            })
        {
            return Err(malformed());
        }
    }
    Ok(frontier)
}

pub(crate) fn frontier_place_start(place: PlaceId) -> StructuralAffineDiscard {
    StructuralAffineDiscard {
        place,
        path: Vec::new(),
        structural_type: StructuralTypeId::new(1).expect("1 is nonzero"),
    }
}

/// Removes entries belonging to `place` that match `should_remove` in place
/// without allocating a temporary collection.
pub(crate) fn remove_frontier_entries_for_place(
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    place: PlaceId,
    mut should_remove: impl FnMut(&StructuralAffineDiscard) -> bool,
) -> usize {
    if frontier.is_empty() {
        return 0;
    }
    let before = frontier.len();
    frontier.retain(|entry| entry.place != place || !should_remove(entry));
    before - frontier.len()
}

// Place is the leading sort key. Search it directly without constructing a
// synthetic discard or requiring a successor ID for the last possible place.
fn place_lower_bound(entries: &[StructuralAffineDiscard], place: PlaceId) -> usize {
    let Some((first, rest)) = entries.split_first() else {
        return 0;
    };
    if first.place >= place {
        return 0;
    }
    if entries.last().is_some_and(|last| last.place < place) {
        return entries.len();
    }
    1 + rest.partition_point(|entry| entry.place < place)
}

pub(crate) fn frontier_place_range(
    frontier: &crate::SortedIdSet<StructuralAffineDiscard>,
    place: PlaceId,
) -> std::ops::Range<usize> {
    let entries = frontier.as_slice();
    let start = place_lower_bound(entries, place);
    let count = match &entries[start..] {
        [first, rest @ ..] if first.place == place => {
            if rest.first().is_some_and(|next| next.place == place) {
                1 + rest.partition_point(|entry| entry.place == place)
            } else {
                1
            }
        }
        _ => 0,
    };
    start..start + count
}

pub(crate) fn remove_affine_root(
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    place: PlaceId,
) -> bool {
    let entries = frontier.as_slice();
    let entry_index = place_lower_bound(entries, place);
    if entries
        .get(entry_index)
        .is_some_and(|entry| entry.place == place && entry.path.is_empty())
    {
        frontier.remove_at(entry_index);
        return true;
    }
    false
}

pub(crate) fn whole_value_frontier<'a>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    place: PlaceId,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    claim_paths: impl IntoIterator<Item = &'a [StructuralPathSegment]>,
    case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<crate::SortedIdSet<StructuralAffineDiscard>, TerminalInterpretError> {
    let mut frontier = crate::SortedIdSet::new();
    if multiplicity == StructuralMultiplicity::Affine {
        frontier.insert(StructuralAffineDiscard {
            place,
            path: Vec::new(),
            structural_type,
        });
        exclude_linear_regions(
            structural_types,
            &mut frontier,
            claim_paths.into_iter().map(|path| (place, path)),
            case_membership,
        )?;
    }
    Ok(frontier)
}

pub(crate) fn exclude_linear_regions<'a>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    claims: impl IntoIterator<Item = (PlaceId, &'a [StructuralPathSegment])>,
    case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<(), TerminalInterpretError> {
    if frontier.is_empty() {
        return Ok(());
    }
    let mut claims = claims.into_iter();
    let Some(first_claim) = claims.next() else {
        return Ok(());
    };
    let first_place = first_claim.0;
    let first_is_affine = frontier
        .range(frontier_place_start(first_place)..)
        .next()
        .is_some_and(|entry| entry.place == first_place);
    // Avoid scanning or allocating a root roster in the common single-place case.
    let mut extra_affine_roots: Option<Vec<PlaceId>> = None;
    let mut excluded_linear_prefixes: Vec<(PlaceId, Vec<StructuralPathSegment>)> = Vec::new();
    for (place, path) in std::iter::once(first_claim).chain(claims) {
        let place_is_affine = if place == first_place {
            first_is_affine
        } else {
            let roots = extra_affine_roots.get_or_insert_with(|| {
                let mut places = Vec::new();
                for entry in frontier.iter() {
                    if places.last() != Some(&entry.place) {
                        places.push(entry.place);
                    }
                }
                places
            });
            contains_sorted_place(roots, place)
        };
        if !place_is_affine {
            continue;
        }
        if excluded_linear_prefixes
            .iter()
            .any(|(excluded_place, prefix)| {
                *excluded_place == place && path.starts_with(prefix.as_slice())
            })
        {
            continue;
        }
        let containing = frontier
            .range(frontier_place_start(place)..)
            .take_while(|entry| entry.place == place)
            .find(|entry| path.starts_with(&entry.path))
            .cloned()
            .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
        frontier.remove(&containing);
        if let Some(excluded_prefix) = split_affine_frontier_at_projection_mode(
            structural_types,
            frontier,
            containing,
            path,
            case_membership,
            true,
        )? {
            excluded_linear_prefixes.push((place, excluded_prefix));
        }
    }
    Ok(())
}

fn contains_sorted_place(roots: &[PlaceId], target: PlaceId) -> bool {
    let Some(&first) = roots.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = roots.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = roots[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    // Probe the dense contiguous-ID slot directly before falling back to binary search.
    if let Ok(offset) = usize::try_from(target.get() - first.get())
        && roots.get(offset) == Some(&target)
    {
        return true;
    }
    roots[1..last_index].binary_search(&target).is_ok()
}

/// The constructor has a storage slot for each member. Only occupied slots
/// enter the cleanup frontier, including when the fresh value initializes
/// a field of an existing aggregate.
pub(crate) fn exclude_uninitialized_fields(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    owner: &StructuralAffineDiscard,
    constructor: (
        Option<semantic_vocabulary::StructuralCaseId>,
        &[terminal_psi::RecordFieldInitializer],
    ),
    case_at: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<(), TerminalInterpretError> {
    let (case, bindings) = constructor;
    let shape = &types.declaration(&owner.structural_type)?.shape;
    let mut declarations =
        terminal_psi::structural_initializer_declarations(shape, case).ok_or(malformed())?;
    for entry in bindings {
        let (member_case, declaration) = declarations.next().ok_or(malformed())?;
        if entry.value != terminal_psi::RecordFieldValue::Uninitialized {
            continue;
        }
        if declaration.id != entry.field {
            return Err(malformed());
        }
        if cleanup_field_type(types, declaration)?.is_none() {
            continue;
        }
        let mut path =
            Vec::with_capacity(owner.path.len() + 1 + usize::from(member_case.is_some()));
        path.extend_from_slice(&owner.path);
        path.extend(member_case.map(StructuralPathSegment::Case));
        path.push(StructuralPathSegment::Field(declaration.identity));
        if let Some(containing) = frontier
            .range(frontier_place_start(owner.place)..)
            .take_while(|entry| entry.place == owner.place)
            .find(|entry| path.starts_with(&entry.path))
            .cloned()
        {
            frontier.remove(&containing);
            split_affine_frontier_at_projection(types, frontier, containing, &path, case_at)?;
        }
    }
    Ok(())
}

pub(crate) trait StructuralHomes {
    fn home(&self, place: PlaceId) -> Option<&TerminalStructuralValue>;

    fn require_home(
        &self,
        place: PlaceId,
    ) -> Result<&TerminalStructuralValue, TerminalInterpretError> {
        self.home(place)
            .ok_or(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                place,
            ))
    }
}

impl StructuralHomes for crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue> {
    fn home(&self, place: PlaceId) -> Option<&TerminalStructuralValue> {
        self.get(&place)
    }
}

/// Cleanup preflight and live execution split the same frontier. Preflight
/// records changes in sponsored rows while execution edits the live set.
pub(crate) trait AffineFrontier {
    fn entries(&self) -> impl Iterator<Item = &StructuralAffineDiscard>;
    fn contains_entry(&self, entry: &StructuralAffineDiscard) -> bool;
    fn add(&mut self, entry: StructuralAffineDiscard) -> Result<bool, TerminalInterpretError>;
    fn discard(&mut self, entry: &StructuralAffineDiscard) -> Result<(), TerminalInterpretError>;
    fn discard_matching(
        &mut self,
        matches: impl Fn(&StructuralAffineDiscard) -> bool,
    ) -> Result<(), TerminalInterpretError>;
}

impl AffineFrontier for crate::SortedIdSet<StructuralAffineDiscard> {
    fn entries(&self) -> impl Iterator<Item = &StructuralAffineDiscard> {
        self.iter()
    }
    fn contains_entry(&self, entry: &StructuralAffineDiscard) -> bool {
        self.contains(entry)
    }
    fn add(&mut self, entry: StructuralAffineDiscard) -> Result<bool, TerminalInterpretError> {
        Ok(self.insert(entry))
    }
    fn discard(&mut self, entry: &StructuralAffineDiscard) -> Result<(), TerminalInterpretError> {
        self.remove(entry);
        Ok(())
    }
    fn discard_matching(
        &mut self,
        matches: impl Fn(&StructuralAffineDiscard) -> bool,
    ) -> Result<(), TerminalInterpretError> {
        self.retain(|entry| !matches(entry));
        Ok(())
    }
}

pub(crate) fn projected_ownership_claims<'a>(
    claims: impl IntoIterator<Item = (&'a ClaimId, &'a LiveClaim)>,
    argument: &StructuralArgument,
) -> Result<Vec<(ClaimId, LiveClaim)>, TerminalInterpretError> {
    let mut selected = Vec::new();
    for (identity, claim) in claims {
        if claim.place != Some(argument.place) {
            continue;
        }
        if let Some(suffix) = claim.path.strip_prefix(argument.path.as_slice()) {
            selected.push((
                *identity,
                LiveClaim {
                    path: suffix.to_vec(),
                    ..*claim
                },
            ));
        } else if argument.path.starts_with(&claim.path) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
    }
    Ok(selected)
}

pub(crate) fn consume_projected_affine_complement(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    values: &impl StructuralHomes,
    structural_cases: &impl CaseSelections,
    frontier: &mut impl AffineFrontier,
    argument: &StructuralArgument,
) -> Result<bool, TerminalInterpretError> {
    if argument.access != StructuralAccess::Owned || argument.path.is_empty() {
        return Err(malformed());
    }
    crate::boundary::structural_inputs::case_membership::validate_case_projection(
        structural_types,
        values,
        structural_cases,
        argument.place,
        &argument.path,
    )?;
    let containing = frontier
        .entries()
        .any(|entry| entry.place == argument.place && argument.path.starts_with(&entry.path));
    let contained = frontier
        .entries()
        .any(|entry| entry.place == argument.place && entry.path.starts_with(&argument.path));
    if containing {
        consume_affine_projection(
            structural_types,
            values,
            structural_cases,
            frontier,
            argument,
        )?;
    } else if contained {
        frontier.discard_matching(|entry| {
            entry.place == argument.place && entry.path.starts_with(&argument.path)
        })?;
    }
    Ok(containing || contained)
}

pub(crate) fn consume_affine_discard<'a>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    values: &impl StructuralHomes,
    structural_cases: &impl CaseSelections,
    frontier: &mut impl AffineFrontier,
    mut claims: impl Iterator<Item = &'a LiveClaim>,
    discard: &StructuralAffineDiscard,
) -> Result<(), TerminalInterpretError> {
    let root = values.require_home(discard.place)?;
    if resolve_structural_path_type(structural_types, root.structural_type, &discard.path)?
        != discard.structural_type
        || claims.any(|claim| {
            claim.place == Some(discard.place)
                && terminal_semantics::structural_paths_may_overlap(&claim.path, &discard.path)
        })
    {
        return Err(TerminalInterpretError::AffineFrontierMismatch);
    }
    consume_affine_projection(
        structural_types,
        values,
        structural_cases,
        frontier,
        &StructuralArgument {
            place: discard.place,
            path: (discard.path.clone()).into(),
            access: StructuralAccess::Owned,
        },
    )
}

pub(crate) fn consume_affine_projection(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    values: &impl StructuralHomes,
    structural_cases: &impl CaseSelections,
    frontier: &mut impl AffineFrontier,
    argument: &StructuralArgument,
) -> Result<(), TerminalInterpretError> {
    if !consume_affine_projection_if_present(
        structural_types,
        values,
        structural_cases,
        frontier,
        argument,
    )? {
        return Err(TerminalInterpretError::AffineFrontierMismatch);
    }
    Ok(())
}

/// Compare the live entries with an intact value's affine custody. Linear
/// claims own their regions separately; component entries do not restore an
/// ended wrapper's availability.
pub(crate) fn validate_complete_affine_frontier<'claims>(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    values: &impl StructuralHomes,
    cases: &impl CaseSelections,
    frontier: &impl AffineFrontier,
    claims: impl Iterator<Item = &'claims LiveClaim>,
    subject: &StructuralArgument,
    structural_type: StructuralTypeId,
) -> Result<crate::SortedIdSet<StructuralAffineDiscard>, TerminalInterpretError> {
    let invalid = || TerminalInterpretError::AffineFrontierMismatch;
    let root = values.require_home(subject.place)?;
    if resolve_structural_path_type(types, root.structural_type, &subject.path)? != structural_type
    {
        return Err(invalid());
    }
    let declaration = types.declaration(&structural_type)?;
    // Linear claims split an affine whole around their paths. Validate that
    // whole frontier, including surviving siblings, before replacing it with
    // components. A component at a claim's path is absent from the whole
    // frontier, so an already decomposed wrapper cannot pass again.
    let expected = whole_value_frontier(
        types,
        subject.place,
        structural_type,
        declaration.multiplicity,
        claims.filter_map(|claim| {
            (claim.place == Some(subject.place))
                .then(|| claim.path.strip_prefix(subject.path.as_slice()))
                .flatten()
        }),
        &|current| {
            let mut path = subject.path.clone();
            path.extend_from_slice(&current.path);
            crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                types, root, cases, &path,
            )
        },
    )?
    .into_iter()
    .map(|mut entry| {
        let mut path = subject.path.to_vec();
        path.extend(entry.path);
        entry.path = path;
        entry
    })
    .collect::<crate::SortedIdSet<_>>();
    let actual = frontier.entries().filter(|entry| {
        entry.place == subject.place
            && terminal_semantics::structural_paths_may_overlap(&entry.path, &subject.path)
    });
    if !actual.eq(expected.iter()) {
        return Err(invalid());
    }
    Ok(expected)
}

pub(crate) fn consume_affine_projection_if_present(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    values: &impl StructuralHomes,
    structural_cases: &impl CaseSelections,
    frontier: &mut impl AffineFrontier,
    argument: &StructuralArgument,
) -> Result<bool, TerminalInterpretError> {
    let root = values.require_home(argument.place)?;
    crate::boundary::structural_inputs::case_membership::validate_case_projection(
        structural_types,
        values,
        structural_cases,
        argument.place,
        &argument.path,
    )?;
    let Some(containing) = frontier
        .entries()
        .find(|entry| {
            entry.place == argument.place && argument.path.starts_with(entry.path.as_slice())
        })
        .cloned()
    else {
        return Ok(false);
    };
    if containing.path.is_empty() && containing.structural_type != root.structural_type {
        return Err(TerminalInterpretError::AffineFrontierMismatch);
    }
    frontier.discard(&containing)?;
    let case_membership = |current: &StructuralAffineDiscard| {
        crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
            structural_types,
            root,
            structural_cases,
            &current.path,
        )
    };
    split_affine_frontier_at_projection(
        structural_types,
        frontier,
        containing,
        &argument.path,
        &case_membership,
    )?;
    Ok(true)
}

pub(super) fn cleanup_field_type(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    field: &terminal_psi::StructuralFieldDeclaration,
) -> Result<Option<StructuralTypeId>, TerminalInterpretError> {
    if let Some(structural) = field.field_type.as_structural() {
        return Ok(Some(structural));
    }
    let Some(carrier) = field.field_type.byte_sequence_carrier() else {
        return Ok(None);
    };
    match carrier {
        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => Ok(None),
        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
        | terminal_psi::ByteSequenceCarrier::BoundedView { .. } => {
            terminal_semantics::inline_carrier_declaration(structural_types.values(), field)
                .map(|declaration| Some(declaration.id))
                .ok_or_else(
                    || TerminalInterpretError::AffineProjectionNotRepresentable {
                        context: format!(
                            "inline view field has no descriptor declaration: {:?}",
                            field.field_type
                        )
                        .into(),
                    },
                )
        }
    }
}

// Recursively replace `current` with its non-erased siblings at each step along `projected_path`,
// removing only the target projection from the affine cleanup frontier.
pub(crate) fn split_affine_frontier_at_linear_claim(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    frontier: &mut impl AffineFrontier,
    current: StructuralAffineDiscard,
    projected_path: &[StructuralPathSegment],
    case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<Option<Vec<StructuralPathSegment>>, TerminalInterpretError> {
    split_affine_frontier_at_projection_mode(
        structural_types,
        frontier,
        current,
        projected_path,
        case_membership,
        true,
    )
}

pub(crate) fn split_affine_frontier_at_projection(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    frontier: &mut impl AffineFrontier,
    current: StructuralAffineDiscard,
    projected_path: &[StructuralPathSegment],
    case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<(), TerminalInterpretError> {
    let _ = split_affine_frontier_at_projection_mode(
        structural_types,
        frontier,
        current,
        projected_path,
        case_membership,
        false,
    )?;
    Ok(())
}

fn split_affine_frontier_at_projection_mode(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    frontier: &mut impl AffineFrontier,
    current: StructuralAffineDiscard,
    projected_path: &[StructuralPathSegment],
    case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<semantic_vocabulary::StructuralCaseId>,
    stop_at_linear: bool,
) -> Result<Option<Vec<StructuralPathSegment>>, TerminalInterpretError> {
    if current.path == projected_path {
        return Ok(None);
    }
    let Some(next_segment) = projected_path.get(current.path.len()) else {
        return Err(TerminalInterpretError::AffineFrontierMismatch);
    };
    let declaration = structural_types.declaration(&current.structural_type)?;
    if stop_at_linear
        && !current.path.is_empty()
        && declaration.multiplicity == StructuralMultiplicity::Linear
    {
        return Ok(Some(current.path));
    }
    let selected = match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            let mut selected = None;
            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                let Some(field_type) = cleanup_field_type(structural_types, field)? else {
                    continue;
                };
                let segment = StructuralPathSegment::Field(field.identity);
                let mut path = Vec::with_capacity(current.path.len() + 1);
                path.extend_from_slice(&current.path);
                path.push(segment.clone());
                let child = StructuralAffineDiscard {
                    place: current.place,
                    path,
                    structural_type: field_type,
                };
                if &segment == next_segment {
                    selected = Some(child);
                } else if !frontier.add(child)? {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
            }
            selected
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if matches!(next_segment, StructuralPathSegment::FixedIndex(index) if index < length) => {
            let StructuralPathSegment::FixedIndex(selected_index) = next_segment else {
                unreachable!()
            };
            let mut selected = None;
            for index in 0..*length {
                let mut path = Vec::with_capacity(current.path.len() + 1);
                path.extend_from_slice(&current.path);
                path.push(StructuralPathSegment::FixedIndex(index));
                let child = StructuralAffineDiscard {
                    place: current.place,
                    path,
                    structural_type: *element,
                };
                if index == *selected_index {
                    selected = Some(child);
                } else if !frontier.add(child)? {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
            }
            selected
        }
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            let active_case = case_membership(&current).ok_or(malformed())?;
            let selected_case = find_structural_case(cases, active_case).ok_or(malformed())?;
            let mut selected = None;
            for (case, fields) in declaration
                .shape
                .direct_fields()
                .map(|fields| (None, fields))
                .into_iter()
                .chain(std::iter::once((
                    Some(selected_case.id),
                    selected_case.fields.as_slice(),
                )))
            {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    let Some(field_type) = cleanup_field_type(structural_types, field)? else {
                        continue;
                    };
                    let segment = StructuralPathSegment::Field(field.identity);
                    let mut path =
                        Vec::with_capacity(current.path.len() + 1 + usize::from(case.is_some()));
                    path.extend_from_slice(&current.path);
                    if let Some(case) = case {
                        path.push(StructuralPathSegment::Case(case));
                    }
                    path.push(segment);
                    let child = StructuralAffineDiscard {
                        place: current.place,
                        path,
                        structural_type: field_type,
                    };
                    if projected_path.starts_with(&child.path) {
                        selected = Some(child);
                    } else if !frontier.add(child)? {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                }
            }
            selected
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. } => None,
    }
    .ok_or_else(
        || TerminalInterpretError::AffineProjectionNotRepresentable {
            context: format!(
                "cannot split affine type {:?} at {:?} toward {:?}",
                current.structural_type, current.path, projected_path
            )
            .into(),
        },
    )?;
    split_affine_frontier_at_projection_mode(
        structural_types,
        frontier,
        selected,
        projected_path,
        case_membership,
        stop_at_linear,
    )
}
