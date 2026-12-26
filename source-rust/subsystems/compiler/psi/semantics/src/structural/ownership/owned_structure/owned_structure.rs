// Linear ownership claim accounting for structural values. We derive which
// nominal types owe an intrinsic linear claim (`intrinsic_claim_required` /
// `validate_intrinsic_claim_roots`), enumerate bounded claim catalogues
// (`claim_catalogue`), check whether zero-filled storage would fabricate a
// linear claim (`zero_establishes_linear_claim`), and verify exact claim
// frontiers at calls (`validate_claim_transfers`) and owned-value boundaries
// (`validate_owned_claim_frontier` / `validate_accounted_descendants`).
//
// `ClaimFrontier` verifies a set of live claim paths without heap allocation
// in the common case: sorted leaves consume directly from the front of
// `suffix`, and out-of-order leaves mark consumed slots in an inline `u64`
// bitset (`first_word`), spilling to `other_words` only past 64 claims.

// Scope boundary: this module checks claim structure, frontiers, and transfers
// against caller-supplied active cases and held claim sets. It neither trusts
// a publisher's case selection nor checks loans or storage lifetimes.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
use terminal_psi::{StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape};

/// A call transfers every currently held claim beneath an owned argument,
/// exactly once and at its current relative path. The caller reconstructs
/// `held` from its own input representation; this function neither trusts
/// a source publisher nor decides which case or callable is selected.
pub fn validate_claim_transfers<'held, 'rows>(
    arguments: &[terminal_psi::StructuralArgument],
    held: impl IntoIterator<
        Item = (
            semantic_vocabulary::ClaimId,
            semantic_vocabulary::PlaceId,
            &'held [StructuralPathSegment],
        ),
    >,
    rows: impl IntoIterator<
        Item = (
            semantic_vocabulary::ClaimId,
            u32,
            &'rows [StructuralPathSegment],
        ),
    >,
) -> Result<(), &'static str> {
    let mut arguments = arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| argument.access == terminal_psi::StructuralAccess::Owned)
        .map(|(position, argument)| {
            Ok((
                argument.place,
                argument.path.as_slice(),
                u32::try_from(position)
                    .map_err(|_| "claim argument index exceeds its representation")?,
            ))
        })
        .collect::<Result<Vec<_>, &'static str>>()?;
    if arguments.len() > 1 && !arguments.is_sorted() {
        arguments.sort_unstable();
    }
    let mut held = held.into_iter().collect::<Vec<_>>();
    if held.len() > 1 {
        if !held.is_sorted_by_key(|(identity, _, _)| *identity) {
            held.sort_unstable_by_key(|(identity, _, _)| *identity);
        }
        if held.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("current claim frontier repeats an identity");
        }
    }
    let mut rows = rows.into_iter();
    if !arguments.is_empty() {
        for (identity, home, path) in held {
            let mut selected = None;
            // Look up only the claim's prefixes. Unrelated arguments do not
            // multiply the work for every held claim; overlapping owned
            // arguments still cannot transfer the same obligation twice.
            for depth in 0..=path.len() {
                let prefix = &path[..depth];
                let position =
                    arguments.partition_point(|(place, path, _)| (*place, *path) < (home, prefix));
                if let Some(&(place, candidate, argument)) = arguments.get(position)
                    && place == home
                    && candidate == prefix
                {
                    if selected.is_some()
                        || arguments
                            .get(position + 1)
                            .is_some_and(|(next, path, _)| *next == home && *path == prefix)
                    {
                        return Err("owned call arguments repeat a current claim");
                    }
                    selected = Some((argument, depth));
                }
            }
            if let Some((argument, depth)) = selected
                && rows.next() != Some((identity, argument, &path[depth..]))
            {
                return Err("call claim rows omit, reorder or change the current owned frontier");
            }
        }
    }
    if rows.next().is_some() {
        return Err("call claim row names no current owned argument claim");
    }
    Ok(())
}

pub(crate) mod complete_claims;
pub use complete_claims::{
    ClaimRoster, ClaimTypes, DeclarationLookup, validate_complete_claim_frontier,
    validate_complete_component_claims,
};

/// An unbounded parameter may contain linear claims even when its carrier
/// bound is affine. Keep that unknown packet as one whole-value debt; this
/// is not a claim that the parameter has an intrinsic nominal root.
pub fn unknown_owned_claims(row: &StructuralTypeDeclaration) -> bool {
    matches!(row.shape, StructuralTypeShape::TypeParameter) && !row.is_copyable()
}

/// A nominal linear value owes its own claim when no owned component
/// already carries that obligation. Arrays and references do not create
/// an extra nominal obligation from their container shape. The one linear
/// byte descriptor, an activation-storage claim, owns its exclusive bytes
/// (resources/activation_storage.md, "Custody").
pub fn intrinsic_claim_required(
    multiplicity: terminal_psi::StructuralMultiplicity,
    shape: &StructuralTypeShape,
    contains_owned_claim: bool,
) -> bool {
    multiplicity == terminal_psi::StructuralMultiplicity::Linear
        && !contains_owned_claim
        && matches!(
            shape,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::MutableBorrow),
            }) | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
        )
}

/// Derive the root obligation from the declaration and owned components,
/// including fields in every case, independently of the root's claim flag.
pub fn intrinsic_claim_root_by<'types, L: complete_claims::DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    intrinsic_claim_root(possible, root)
}

fn intrinsic_claim_root<'types, L: complete_claims::DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    let row = possible
        .declaration(root)
        .ok_or("intrinsic claim type is absent")?;
    if !intrinsic_claim_required(row.multiplicity, &row.shape, false) {
        return Ok(false);
    }
    let mut child_has_claim = false;
    child_types(row).try_for_each(|child| {
        if complete_claims::contains_claim(child, possible)? {
            child_has_claim = true;
        }
        Ok(())
    })?;
    Ok(!child_has_claim)
}

pub fn validate_intrinsic_claim_roots(
    types: &[StructuralTypeDeclaration],
) -> Result<(), &'static str> {
    let possible = ClaimTypes::new(types)?;
    for row in types {
        let required = intrinsic_claim_root(&possible, row.id)?;
        if required != row.owns_linear_claim {
            return Err(if required {
                "linear nominal leaf is missing its intrinsic ownership claim"
            } else {
                "intrinsic root claim disagrees with the declared storage obligations"
            });
        }
    }
    Ok(())
}

/// The exact typed catalogue used by both publication and receiving. Its
/// limit bounds the output roster, not a second interpretation of claims.
pub fn claim_catalogue<'types, L: complete_claims::DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
    maximum: usize,
) -> Result<Vec<Vec<StructuralPathSegment>>, &'static str> {
    // Suspend one cursor per ancestor. Only completed leaves own a copy of
    // the path, even for wide records and arrays with many elements.
    enum Children<Fields> {
        Fields(Fields),
        Array {
            element: StructuralTypeId,
            indices: std::ops::Range<u64>,
        },
    }

    let mut parents = Vec::new();
    let mut path = Vec::new();
    let mut paths = Vec::new();
    let mut current = root;
    'visit: loop {
        let (row, contains_child_claim) = possible.claim_at(possible.claim_slot(current)?)?;
        if row.owns_linear_claim || unknown_owned_claims(row) {
            if paths.len() == maximum {
                return Err("claim catalogue omits or repeats an intrinsic leaf");
            }
            paths.push(path.clone());
        } else if contains_child_claim {
            let children = match row.shape {
                StructuralTypeShape::FixedArray { element, length } => {
                    let length = length
                        .literal()
                        .ok_or("claim catalogue array extent is not closed")?;
                    if !usize::try_from(length)
                        .ok()
                        .is_some_and(|length| !(length > maximum - paths.len()))
                    {
                        return Err(
                            "claim catalogue has fewer rows than its claimed array elements",
                        );
                    }
                    Children::Array {
                        element,
                        indices: 0..length,
                    }
                }
                _ => Children::Fields(row.shape.fields_with_case()),
            };
            parents.push((path.len(), children));
        }

        while let Some((depth, children)) = parents.last_mut() {
            path.truncate(*depth);
            match children {
                Children::Array { element, indices } => {
                    if let Some(index) = indices.next() {
                        path.push(StructuralPathSegment::FixedIndex(index));
                        current = *element;
                        continue 'visit;
                    }
                }
                Children::Fields(fields) => {
                    for (case, field) in fields.by_ref() {
                        if field.relevance.is_erased() {
                            continue;
                        }
                        let Some(child) = field.field_type.as_structural() else {
                            continue;
                        };
                        if let Some(case) = case {
                            path.push(StructuralPathSegment::Case(case.id));
                        }
                        path.push(StructuralPathSegment::Field(field.identity));
                        current = child;
                        continue 'visit;
                    }
                }
            }
            parents.pop();
        }
        break;
    }
    if !paths.is_sorted_by(|left, right| left < right) {
        paths.sort_unstable();
        if paths.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("claim catalogue omits or repeats an intrinsic leaf");
        }
    }
    Ok(paths)
}

/// Zero-filled storage activates only the case selected by the zero tag.
/// Common fields remain active even when the selected case has no payload.
pub fn zero_establishes_linear_claim<'types, L: complete_claims::DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    // A type identity may be arbitrarily sparse. Queue dense roster slots
    // once, and visit the root directly so a leaf needs no heap scratch.
    let root_slot = possible.claim_slot(root)?;
    let mut pending = crate::slot_worklist::SlotWorklist::default();
    let mut current = Some(root_slot);
    while let Some(slot) = current {
        let (row, contains_child_claim) = possible.claim_at(slot)?;
        if row.owns_linear_claim || unknown_owned_claims(row) {
            return Ok(true);
        }
        if contains_child_claim {
            let mut children = child_types(row);
            if row.shape.sum_cases().is_some() {
                let Some((selected, _)) = row.shape.zero_case() else {
                    return Ok(true);
                };
                children.cases = std::slice::from_ref(selected).iter();
            }
            for child in children {
                let child_slot = possible.claim_slot(child)?;
                if child_slot != root_slot {
                    pending.enqueue_slot(child_slot);
                }
            }
        }
        current = pending.pop();
    }
    Ok(false)
}

// A suspended walk needs only its remaining fields and cases. The fixed
// array element, if present, is visited once regardless of array length.
struct ChildTypes<'a> {
    fields: std::slice::Iter<'a, terminal_psi::StructuralFieldDeclaration>,
    cases: std::slice::Iter<'a, terminal_psi::StructuralCaseDeclaration>,
    element: Option<StructuralTypeId>,
}

fn child_types(declaration: &StructuralTypeDeclaration) -> ChildTypes<'_> {
    let shape = &declaration.shape;
    ChildTypes {
        fields: shape.direct_fields().unwrap_or_default().iter(),
        cases: shape.sum_cases().unwrap_or_default().iter(),
        element: match shape {
            StructuralTypeShape::FixedArray { element, length } if length.literal() != Some(0) => {
                Some(*element)
            }
            _ => None,
        },
    }
}

impl Iterator for ChildTypes<'_> {
    type Item = StructuralTypeId;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(element) = self.element.take() {
            return Some(element);
        }
        loop {
            for field in self.fields.by_ref() {
                if !field.relevance.is_erased()
                    && let Some(child) = field.field_type.as_structural()
                {
                    return Some(child);
                }
            }
            self.fields = self.cases.next()?.fields.iter();
        }
    }
}

fn type_row<'a>(
    types: &[(StructuralTypeId, &'a StructuralTypeDeclaration)],
    structural_type: StructuralTypeId,
) -> Option<&'a StructuralTypeDeclaration> {
    types
        .binary_search_by_key(&structural_type, |(id, _)| *id)
        .ok()
        .map(|index| types[index].1)
}

pub(crate) fn contains_owned_boundary(
    types: &[(StructuralTypeId, &StructuralTypeDeclaration)],
    boundaries: &[StructuralTypeId],
    cache: &mut Vec<(StructuralTypeId, bool)>,
    active: &mut Vec<StructuralTypeId>,
    structural_type: StructuralTypeId,
) -> Option<bool> {
    if boundaries.binary_search(&structural_type).is_ok() {
        return Some(true);
    }
    if let Ok(index) = cache.binary_search_by_key(&structural_type, |(id, _)| *id) {
        return Some(cache[index].1);
    }
    if active.contains(&structural_type) {
        return None;
    }
    let declaration = type_row(types, structural_type)?;
    active.push(structural_type);
    let mut result = false;
    let outcome: Result<(), ()> = child_types(declaration).try_for_each(|child| {
        let child_has_boundary =
            contains_owned_boundary(types, boundaries, cache, active, child).ok_or(())?;
        result |= child_has_boundary;
        Ok(())
    });
    active.pop();
    outcome.ok()?;
    if let Err(index) = cache.binary_search_by_key(&structural_type, |(id, _)| *id) {
        cache.insert(index, (structural_type, result));
    }
    Some(result)
}

pub fn validate_accounted_descendants(
    types: &[(StructuralTypeId, &StructuralTypeDeclaration)],
    boundaries: &[StructuralTypeId],
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    accounted: &[Vec<StructuralPathSegment>],
    selected: &(impl Fn(&[StructuralPathSegment], StructuralCaseId) -> bool + ?Sized),
) -> Result<(), &'static str> {
    fn visit(
        types: &[(StructuralTypeId, &StructuralTypeDeclaration)],
        boundaries: &[StructuralTypeId],
        current: StructuralTypeId,
        path: &[StructuralPathSegment],
        accounted: &[Vec<StructuralPathSegment>],
        selected: &(impl Fn(&[StructuralPathSegment], StructuralCaseId) -> bool + ?Sized),
        cache: &mut Vec<(StructuralTypeId, bool)>,
        active: &mut Vec<StructuralTypeId>,
        scratch_active: &mut Vec<StructuralTypeId>,
    ) -> Result<(), &'static str> {
        let declaration =
            type_row(types, current).ok_or("owned descendant declaration is absent")?;
        if boundaries.binary_search(&current).is_ok()
            && !accounted.iter().any(|claim| claim == path)
        {
            return Err("consumed parent has an unaccounted descendant obligation");
        }
        if active.contains(&current) {
            return Err("owned descendant graph is cyclic");
        }
        active.push(current);
        let mut relevant = false;
        let relevance_outcome = child_types(declaration).try_for_each(|child| {
            scratch_active.clear();
            let child_relevant =
                contains_owned_boundary(types, boundaries, cache, scratch_active, child)
                    .ok_or("owned descendant graph is unresolved")?;
            relevant |= child_relevant;
            Ok(())
        });
        if let Err(error) = relevance_outcome {
            active.pop();
            return Err(error);
        }
        if relevant {
            if let StructuralTypeShape::FixedArray { element, length } = declaration.shape {
                let length = length
                    .literal()
                    .ok_or("owned descendant accounting requires a closed array extent")?;
                scratch_active.clear();
                if contains_owned_boundary(types, boundaries, cache, scratch_active, element)
                    .ok_or("owned descendant graph is unresolved")?
                {
                    let mut child_path = path.to_vec();
                    child_path.push(StructuralPathSegment::FixedIndex(0));
                    for element_index in 0..length {
                        if let Some(segment) = child_path.last_mut() {
                            *segment = StructuralPathSegment::FixedIndex(element_index);
                        }
                        visit(
                            types,
                            boundaries,
                            element,
                            &child_path,
                            accounted,
                            selected,
                            cache,
                            active,
                            scratch_active,
                        )?;
                    }
                }
            } else {
                let mut case_payload_required = false;
                if let terminal_psi::sum_or_mixed_shape_pattern!(cases) = &declaration.shape {
                    for child in cases
                        .iter()
                        .flat_map(|case| &case.fields)
                        .filter(|field| !field.relevance.is_erased())
                        .filter_map(|field| field.field_type.as_structural())
                    {
                        scratch_active.clear();
                        case_payload_required |= contains_owned_boundary(
                            types,
                            boundaries,
                            cache,
                            scratch_active,
                            child,
                        )
                        .ok_or("owned descendant graph is unresolved")?;
                    }
                }
                let children = selected_children(
                    types,
                    current,
                    path,
                    usize::MAX,
                    selected,
                    case_payload_required,
                )
                .ok_or("owned descendant occurrence or active case is unresolved")?;
                for (child_path, child) in children {
                    scratch_active.clear();
                    if contains_owned_boundary(types, boundaries, cache, scratch_active, child)
                        .ok_or("owned descendant graph is unresolved")?
                    {
                        visit(
                            types,
                            boundaries,
                            child,
                            &child_path,
                            accounted,
                            selected,
                            cache,
                            active,
                            scratch_active,
                        )?;
                    }
                }
            }
        }
        active.pop();
        Ok(())
    }
    visit(
        types,
        boundaries,
        root,
        path,
        accounted,
        selected,
        &mut Vec::new(),
        &mut Vec::new(),
        &mut Vec::new(),
    )
}

/// Consume a sorted prefix directly. On the first out-of-order leaf, freeze
/// the remaining slots and mark each one once, with the first word inline.
struct ClaimFrontier<'a> {
    suffix: &'a [&'a [StructuralPathSegment]], // Sorted, deduplicated remaining claim paths.
    matched: usize,                            // Count of out-of-order slots marked in the bitset.
    first_word: u64,                           // Inline bitset for slots 0..64.
    other_words: std::sync::Arc<[u64]>,        // Lazily allocated overflow bitset for slots >= 64.
}

impl<'a> ClaimFrontier<'a> {
    fn new(paths: &'a mut [&[StructuralPathSegment]]) -> Option<Self> {
        if !paths.is_sorted() {
            paths.sort_unstable();
        }
        if paths.windows(2).any(|pair| pair[0] == pair[1]) {
            return None;
        }
        Some(Self {
            suffix: paths,
            matched: 0,
            first_word: 0,
            other_words: std::sync::Arc::default(),
        })
    }

    fn consume(&mut self, path: &[StructuralPathSegment]) -> bool {
        if self.matched == 0 && self.suffix.first() == Some(&path) {
            self.suffix = &self.suffix[1..];
            return true;
        }
        let Ok(slot) = self.suffix.binary_search(&path) else {
            return false;
        };
        let word = if slot < 64 {
            &mut self.first_word
        } else {
            if self.other_words.is_empty() {
                self.other_words =
                    std::sync::Arc::from(vec![0; self.suffix.len().div_ceil(64) - 1]);
            }
            &mut std::sync::Arc::get_mut(&mut self.other_words)
                .expect("ClaimFrontier other_words uniquely owned")[slot / 64 - 1]
        };
        let bit = 1u64 << (slot % 64);
        if *word & bit != 0 {
            return false;
        }
        *word |= bit;
        self.matched += 1;
        true
    }

    fn is_complete(&self) -> bool {
        self.matched == self.suffix.len()
    }
}

pub fn validate_owned_claim_frontier<
    'types,
    'claims,
    L: complete_claims::DeclarationLookup<'types>,
>(
    possible: &ClaimTypes<'types, L>,
    selected_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    accounted: impl IntoIterator<Item = &'claims [StructuralPathSegment]>,
    selected: &(impl Fn(&[StructuralPathSegment], StructuralCaseId) -> bool + ?Sized),
) -> Result<(), &'static str> {
    for (index, segment) in path.iter().enumerate() {
        if let StructuralPathSegment::Case(case) = segment
            && !selected(&path[..index], *case)
        {
            return Err("owned value path has no established active case");
        }
    }
    let mut claims = Vec::new();
    for claim in accounted {
        if !claim.starts_with(path) {
            return Err("owned value claims overlap an ancestor or repeat a path");
        }
        claims.push(claim);
    }
    let mut frontier = ClaimFrontier::new(&mut claims)
        .ok_or("owned value claims overlap an ancestor or repeat a path")?;

    // Resume a field group or array at its path prefix. No pending child
    // needs its own copy of the path.
    enum Pending<'a> {
        Root,
        Fields {
            depth: usize,
            case: Option<StructuralCaseId>,
            fields: std::slice::Iter<'a, terminal_psi::StructuralFieldDeclaration>,
        },
        Array {
            depth: usize,
            element: StructuralTypeId,
            indices: std::ops::Range<u64>,
        },
    }
    let mut path = path.to_vec();
    let mut pending = vec![Pending::Root];
    while let Some(occurrence) = pending.last_mut() {
        let current = match occurrence {
            Pending::Root => {
                pending.pop();
                selected_type
            }
            Pending::Array {
                depth,
                element,
                indices,
            } => {
                let Some(index) = indices.next() else {
                    pending.pop();
                    continue;
                };
                path.truncate(*depth);
                path.push(StructuralPathSegment::FixedIndex(index));
                *element
            }
            Pending::Fields {
                depth,
                case,
                fields,
            } => {
                let Some(field) = fields.next() else {
                    pending.pop();
                    continue;
                };
                if field.relevance.is_erased() {
                    continue;
                }
                let Some(child) = field.field_type.as_structural() else {
                    continue;
                };
                path.truncate(*depth);
                if let Some(identity) = *case {
                    path.push(StructuralPathSegment::Case(identity));
                }
                path.push(StructuralPathSegment::Field(field.identity));
                child
            }
        };
        let (current_type, contains_child_claim) = possible
            .claim_slot(current)
            .and_then(|slot| possible.claim_at(slot))
            .map_err(|_| "owned value type is absent")?;
        if current_type.owns_linear_claim || unknown_owned_claims(current_type) {
            if !frontier.consume(&path) {
                return Err("owned value has no exact live nominal claim");
            }
            continue;
        }
        if !contains_child_claim {
            continue;
        }
        let depth = path.len();
        match &current_type.shape {
            StructuralTypeShape::FixedArray { element, length } => {
                let length = length
                    .literal()
                    .ok_or("owned value array extent is not closed")?;
                pending.push(Pending::Array {
                    depth,
                    element: *element,
                    indices: 0..length,
                });
            }
            StructuralTypeShape::Record { .. } => {}
            terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
                let mut payload_required = false;
                for child in cases
                    .iter()
                    .flat_map(|case| &case.fields)
                    .filter(|field| !field.relevance.is_erased())
                    .filter_map(|field| field.field_type.as_structural())
                {
                    payload_required |= complete_claims::contains_claim(child, possible)?;
                }
                if payload_required {
                    let mut admitted = false;
                    for case in cases.iter().filter(|case| selected(&path, case.id)) {
                        admitted = true;
                        if !case.fields.is_empty() {
                            pending.push(Pending::Fields {
                                depth,
                                case: Some(case.id),
                                fields: case.fields.iter(),
                            });
                        }
                    }
                    if !admitted {
                        return Err("owned value has no admitted payload case");
                    }
                }
            }
            _ => return Err("owned value occurrence is unresolved"),
        }
        // Common fields are visited before the admitted payloads.
        if let Some(common) = current_type.shape.direct_fields()
            && !common.is_empty()
        {
            pending.push(Pending::Fields {
                depth,
                case: None,
                fields: common.iter(),
            });
        }
    }
    if !frontier.is_complete() {
        return Err("owned value has claims outside its selected nominal frontier");
    }
    Ok(())
}

fn selected_children(
    types: &[(StructuralTypeId, &StructuralTypeDeclaration)],
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    limit: usize,
    selected: &(impl Fn(&[StructuralPathSegment], StructuralCaseId) -> bool + ?Sized),
    case_payload_required: bool,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralTypeId)>> {
    let mut children = Vec::new();
    let mut fields = |fields: &[terminal_psi::StructuralFieldDeclaration],
                      prefix: &[StructuralPathSegment]| {
        for field in fields
            .iter()
            .rev()
            .filter(|field| !field.relevance.is_erased())
        {
            if let Some(child) = field.field_type.as_structural() {
                let mut child_path = prefix.to_vec();
                child_path.push(StructuralPathSegment::Field(field.identity));
                children.push((child_path, child));
            }
        }
    };
    let declaration = type_row(types, structural_type)?;
    match &declaration.shape {
        StructuralTypeShape::Record { fields: common, .. } => fields(common, path),
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            if case_payload_required {
                let case = exactly_one(cases.iter(), |case| selected(path, case.id))?;
                let mut payload_path = path.to_vec();
                payload_path.push(StructuralPathSegment::Case(case.id));
                fields(&case.fields, &payload_path);
            }
            if let Some(common) = declaration.shape.direct_fields() {
                fields(common, path);
            }
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            if u128::from(*length) > limit as u128 {
                return None;
            }
            for index in (0..*length).rev() {
                let mut child_path = path.to_vec();
                child_path.push(StructuralPathSegment::FixedIndex(index));
                children.push((child_path, *element));
            }
        }
        _ => return None,
    }
    Some(children)
}

#[cfg(test)]
mod zero_claim_tests {
    use super::*;
    use semantic_vocabulary::StructuralFieldId;
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    fn decl(
        id: u64,
        owns_linear_claim: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim,
            multiplicity: if owns_linear_claim {
                StructuralMultiplicity::Linear
            } else {
                StructuralMultiplicity::Affine
            },
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn live_frontier_tracks_borrowed_paths_across_word_boundaries() {
        use StructuralPathSegment::FixedIndex;
        let leaf = decl(
            1,
            true,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        for length in [64, 65, 129] {
            let array = decl(
                2,
                false,
                StructuralTypeShape::FixedArray {
                    element: leaf.id,
                    length: ArrayExtent::Literal(length),
                },
            );
            let types = ClaimTypes::new([&array, &leaf]).unwrap();
            let prefix = FixedIndex(7);
            let mut paths = (0..length)
                .rev()
                .map(|index| [prefix.clone(), FixedIndex(index)])
                .collect::<Vec<_>>();
            let validate = |claims: &[[StructuralPathSegment; 2]]| {
                validate_owned_claim_frontier(
                    &types,
                    array.id,
                    std::slice::from_ref(&prefix),
                    claims.iter().map(<[_; 2]>::as_slice),
                    &|_, _| false,
                )
            };
            assert_eq!(validate(&paths), Ok(()));
            assert_eq!(
                validate(&paths[1..]),
                Err("owned value has no exact live nominal claim")
            );
            paths.push([prefix.clone(), FixedIndex(length)]);
            assert_eq!(
                validate(&paths),
                Err("owned value has claims outside its selected nominal frontier")
            );
            paths.push(paths[0].clone());
            assert_eq!(
                validate(&paths),
                Err("owned value claims overlap an ancestor or repeat a path")
            );
        }
    }

    #[test]
    fn claim_roster_walks_deep_arrays_and_rejects_back_edges() {
        let array = |id, element| {
            decl(
                id,
                false,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(element).unwrap(),
                    length: ArrayExtent::Literal(1),
                },
            )
        };
        let depth = 16_384u64;
        let mut declarations: Vec<_> = (1..depth).map(|id| array(id, id + 1)).collect();
        declarations.push(decl(
            depth,
            true,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        ));
        let types = ClaimTypes::new(&declarations).unwrap();
        assert!(complete_claims::contains_claim(declarations[0].id, &types).unwrap());

        let paths = claim_catalogue(&types, declarations[0].id, 1).unwrap();
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].len(), depth as usize - 1);
        assert!(
            paths[0]
                .iter()
                .all(|step| *step == StructuralPathSegment::FixedIndex(0))
        );

        validate_owned_claim_frontier(
            &types,
            declarations[0].id,
            &[],
            paths.iter().map(Vec::as_slice),
            &|_, _| false,
        )
        .unwrap();

        *declarations.last_mut().unwrap() = array(depth, 1);
        assert_eq!(
            ClaimRoster::prepare(&declarations).unwrap_err(),
            "complete value has a cyclic by-value type"
        );
    }

    #[test]
    fn zero_claim_walk_uses_sparse_roster_slots_once() {
        let leaf = decl(
            u64::MAX - 1,
            true,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let child = StructuralTypeId::new(7).unwrap();
        let root = decl(
            u64::MAX - 2,
            false,
            StructuralTypeShape::Record {
                fields: (1..=512)
                    .map(|id| StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex::ABSENT,
                        inline_carrier: None,
                        id: StructuralFieldId::new(id).unwrap(),
                        identity: TerminalIdentityIndex(id as u32),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(child),
                        storage: None,
                    })
                    .collect(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let array = decl(
            child.get(),
            false,
            StructuralTypeShape::FixedArray {
                element: leaf.id,
                length: ArrayExtent::Literal(1),
            },
        );
        let rows = [leaf, root, array];
        let types = ClaimTypes::new(&rows).unwrap();
        assert!(zero_establishes_linear_claim(&types, rows[1].id).unwrap());

        let roster = ClaimRoster::prepare(&rows).unwrap();
        let reads = std::cell::Cell::new(0);
        let lookup = |identity| {
            reads.set(reads.get() + 1);
            rows.iter().find(|row| row.id == identity)
        };
        let prepared = ClaimTypes::prepared(&lookup, &roster);
        assert!(zero_establishes_linear_claim(&prepared, rows[1].id).unwrap());
        assert_eq!(reads.get(), rows.len());
        assert_eq!(
            zero_establishes_linear_claim(&prepared, StructuralTypeId::new(8).unwrap()),
            Err("complete value type is absent")
        );
    }

    #[test]
    fn zero_establishes_linear_claim_ignores_inactive_sum_variants_only() {
        let linear_id = StructuralTypeId::new(1).unwrap();
        let sum_id = StructuralTypeId::new(2).unwrap();
        let array_id = StructuralTypeId::new(3).unwrap();
        let empty = StructuralCaseDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            id: StructuralCaseId::new(1).unwrap(),
            identity: TerminalIdentityIndex(10),
            fields: Vec::new(),
        };
        let held = StructuralCaseDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            id: StructuralCaseId::new(2).unwrap(),
            identity: TerminalIdentityIndex(11),
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                inline_carrier: None,
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(12),
                relevance: BindingRelevance::default(),
                field_type: StructuralFieldType::Structural(linear_id),
                storage: None,
            }],
        };
        let linear = decl(
            1,
            true,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let array = decl(
            3,
            false,
            StructuralTypeShape::FixedArray {
                element: sum_id,
                length: ArrayExtent::Literal(4),
            },
        );

        // Positive: `Empty` is the zero-initialized first case; `Held`'s linear
        // leaf is inactive in zero-filled storage.
        let inactive = vec![
            linear.clone(),
            decl(
                2,
                false,
                StructuralTypeShape::Sum {
                    cases: vec![empty.clone(), held.clone()],
                },
            ),
            array.clone(),
        ];
        let inactive_types = ClaimTypes::new(&inactive).unwrap();
        assert!(!zero_establishes_linear_claim(&inactive_types, array_id).unwrap());
        let paths = claim_catalogue(&inactive_types, array_id, 4).unwrap();
        assert_eq!(paths.len(), 4);
        for (index, path) in paths.iter().enumerate() {
            assert_eq!(
                path.as_slice(),
                [
                    StructuralPathSegment::FixedIndex(index as u64),
                    StructuralPathSegment::Case(held.id),
                    StructuralPathSegment::Field(TerminalIdentityIndex(12)),
                ]
            );
        }
        assert!(claim_catalogue(&inactive_types, array_id, 3).is_err());
        validate_owned_claim_frontier(
            &inactive_types,
            array_id,
            &[],
            paths.iter().map(Vec::as_slice),
            &|_, case| case == held.id,
        )
        .unwrap();
        assert_eq!(
            validate_owned_claim_frontier(
                &inactive_types,
                array_id,
                &[],
                paths.iter().map(Vec::as_slice),
                &|_, case| case == empty.id,
            ),
            Err("owned value has claims outside its selected nominal frontier")
        );

        // Negative twin: putting `Held` first makes zero-initialization try to
        // establish its linear leaf, which must return true (refused).
        let active = vec![
            linear,
            decl(
                2,
                false,
                StructuralTypeShape::Sum {
                    cases: vec![held, empty],
                },
            ),
            array,
        ];
        let active_types = ClaimTypes::new(&active).unwrap();
        assert!(zero_establishes_linear_claim(&active_types, array_id).unwrap());
    }
}
