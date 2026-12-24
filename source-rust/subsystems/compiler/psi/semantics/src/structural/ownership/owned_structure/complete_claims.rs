// Support module for `owned_structure`: builds per-declaration claim rosters
// (`ClaimRoster` / `ClaimTypes`) and validates complete linear-claim frontiers
// across records, sums, and fixed arrays.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralPathSegment as Path, StructuralTypeDeclaration,
    StructuralTypeShape,
};

pub fn validate_complete_claim_frontier<'types, 'a, L: DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
    region: &[Path],
    claims: impl IntoIterator<Item = &'a [Path]>,
    selected: &impl Fn(&[Path], StructuralCaseId) -> bool,
) -> Result<(), &'static str> {
    let mut held: Vec<&'a [Path]> = claims
        .into_iter()
        .filter(|path| path.starts_with(region) || region.starts_with(path))
        .collect();
    check_frontier(possible, root, &[], region, &mut held, &|path, cases| {
        exactly_one(cases.iter(), |case| selected(path, case.id))
    })
}

/// Check a live component using root-relative paths for the region, its
/// overlapping linear claims and case lookup. The caller resolves the type at
/// the component prefix. The borrowed claim slots may be reordered.
pub fn validate_complete_component_claims<'types, L: DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    component_type: StructuralTypeId,
    prefix: &[Path],
    region: &[Path],
    held: &mut [&[Path]],
    stored_case: &impl Fn(&[Path]) -> Option<StructuralCaseId>,
) -> Result<(), &'static str> {
    let suffix = region
        .strip_prefix(prefix)
        .ok_or("complete value component does not cover the region")?;
    check_frontier(
        possible,
        component_type,
        prefix,
        suffix,
        held,
        &|path, cases| {
            let stored = stored_case(path)?;
            exactly_one(cases.iter(), |case| case.id == stored)
        },
    )
}

fn check_frontier<'types, L: DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    root: StructuralTypeId,
    prefix: &[Path],
    region: &[Path],
    held: &mut [&[Path]],
    select_case: &impl for<'cases> Fn(
        &[Path],
        &'cases [StructuralCaseDeclaration],
    ) -> Option<&'cases StructuralCaseDeclaration>,
) -> Result<(), &'static str> {
    let mut frontier =
        super::ClaimFrontier::new(held).ok_or("complete value repeats a live claim path")?;
    let mut path = Vec::with_capacity(prefix.len() + region.len());
    path.extend_from_slice(prefix);
    visit(
        possible,
        root,
        &mut path,
        region,
        &mut frontier,
        select_case,
    )?;
    if !frontier.is_complete() {
        return Err("complete value has a claim outside its declared frontier");
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum ClaimState {
    Unknown,
    Active,
    Intrinsic,
    Absent,
    Present,
}

/// Which declared types hold a claim somewhere in their by-value storage,
/// by identity. It depends only on the declarations, so a program prepares
/// it once for its exact declaration view and every claim query reuses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaimRoster {
    /// Every declared identity, ascending, with whether a component below
    /// it holds a claim. A type that holds its own claim answers from its
    /// declaration, not from this flag.
    present: Vec<(StructuralTypeId, bool)>,
}

impl ClaimRoster {
    pub fn prepare<'types>(
        declarations: impl IntoIterator<Item = &'types StructuralTypeDeclaration>,
    ) -> Result<Self, &'static str> {
        let mut declarations = declarations.into_iter().collect::<Vec<_>>();
        if declarations.len() > 1 && !declarations.is_sorted_by_key(|row| row.id) {
            declarations.sort_unstable_by_key(|row| row.id);
        }
        Self::prepare_sorted(&declarations)
    }

    pub(super) fn prepare_sorted(
        declarations: &[&StructuralTypeDeclaration],
    ) -> Result<Self, &'static str> {
        if declarations.windows(2).any(|rows| rows[0].id == rows[1].id) {
            return Err("claim type roster repeats a declaration identity");
        }
        let mut states: Vec<_> = declarations
            .iter()
            .map(|row| {
                if row.owns_linear_claim || super::unknown_owned_claims(row) {
                    ClaimState::Intrinsic
                } else {
                    ClaimState::Unknown
                }
            })
            .collect();
        compute_claim_slots(declarations, &mut states)?;
        Ok(Self {
            present: declarations
                .iter()
                .zip(states)
                .map(|(row, state)| (row.id, matches!(state, ClaimState::Present)))
                .collect(),
        })
    }
}

/// Marker lookup used by row-backed [`ClaimTypes`] values.
#[derive(Clone, Copy)]
pub struct NoDeclarationLookup;

/// Monomorphic declaration lookup for prepared [`ClaimTypes`] views.
pub trait DeclarationLookup<'types> {
    fn lookup(&self, identity: StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>;
}

impl<'types> DeclarationLookup<'types> for NoDeclarationLookup {
    fn lookup(&self, _: StructuralTypeId) -> Option<&'types StructuralTypeDeclaration> {
        None
    }
}

impl<'types, F> DeclarationLookup<'types> for F
where
    F: Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
{
    fn lookup(&self, identity: StructuralTypeId) -> Option<&'types StructuralTypeDeclaration> {
        self(identity)
    }
}

/// Claim queries over one declaration view: its declarations by identity
/// and the roster prepared from them.
pub struct ClaimTypes<'types, L = NoDeclarationLookup> {
    declarations: ClaimDeclarations<'types, L>,
    // Always sorted ascending by `StructuralTypeId` and aligned 1:1 with `ClaimDeclarations::Rows`.
    roster: std::borrow::Cow<'types, ClaimRoster>,
}

enum ClaimDeclarations<'types, L> {
    /// Ascending by identity.
    Rows(Vec<&'types StructuralTypeDeclaration>),
    Lookup(L),
}

impl<'types> ClaimTypes<'types> {
    pub fn new(
        declarations: impl IntoIterator<Item = &'types StructuralTypeDeclaration>,
    ) -> Result<Self, &'static str> {
        let mut rows = declarations.into_iter().collect::<Vec<_>>();
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.id) {
            rows.sort_unstable_by_key(|row| row.id);
        }
        Self::from_sorted_unique(rows)
    }

    /// Build `ClaimTypes` from rows already sorted ascending by `id`, avoiding
    /// a second collection and sort when callers already normalized them.
    pub(crate) fn from_sorted_unique(
        rows: Vec<&'types StructuralTypeDeclaration>,
    ) -> Result<Self, &'static str> {
        let roster = ClaimRoster::prepare_sorted(&rows)?;
        Ok(Self {
            declarations: ClaimDeclarations::Rows(rows),
            roster: std::borrow::Cow::Owned(roster),
        })
    }

    /// Queries over `roster`, which must have been prepared from exactly
    /// the declarations `declaration` finds.
    pub fn prepared<L>(declaration: L, roster: &'types ClaimRoster) -> ClaimTypes<'types, L>
    where
        L: DeclarationLookup<'types>,
    {
        ClaimTypes {
            declarations: ClaimDeclarations::Lookup(declaration),
            roster: std::borrow::Cow::Borrowed(roster),
        }
    }
}

impl<'types, L: DeclarationLookup<'types>> ClaimTypes<'types, L> {
    pub(super) fn declaration(
        &self,
        identity: StructuralTypeId,
    ) -> Option<&'types StructuralTypeDeclaration> {
        match &self.declarations {
            ClaimDeclarations::Rows(rows) => {
                lookup_slot(rows, identity, |row| row.id).map(|slot| rows[slot])
            }
            ClaimDeclarations::Lookup(lookup) => lookup.lookup(identity),
        }
    }

    pub(super) fn claim_slot(&self, identity: StructuralTypeId) -> Result<usize, &'static str> {
        lookup_slot(&self.roster.present, identity, |entry| entry.0)
            .ok_or("complete value type is absent")
    }

    // Owned declarations and their roster share the same sorted slot order.
    // A prepared view resolves only the selected row through its provider.
    pub(super) fn claim_at(
        &self,
        slot: usize,
    ) -> Result<(&'types StructuralTypeDeclaration, bool), &'static str> {
        let (identity, contains_child_claim) = self.roster.present[slot];
        let row = match &self.declarations {
            ClaimDeclarations::Rows(rows) => rows[slot],
            ClaimDeclarations::Lookup(lookup) => lookup
                .lookup(identity)
                .ok_or("complete value type is absent")?,
        };
        Ok((row, contains_child_claim))
    }
}

fn lookup_slot<T>(
    rows: &[T],
    target: StructuralTypeId,
    identity: impl Fn(&T) -> StructuralTypeId,
) -> Option<usize> {
    let first = identity(rows.first()?);
    if target < first || target > identity(rows.last()?) {
        return None;
    }
    // Try a direct `target - first` offset probe for dense IDs before binary search.
    if let Ok(offset) = usize::try_from(target.get() - first.get())
        && rows.get(offset).is_some_and(|row| identity(row) == target)
    {
        return Some(offset);
    }
    rows.binary_search_by_key(&target, identity).ok()
}

struct ClaimFrame<'a> {
    slot: usize,
    children: super::ChildTypes<'a>,
    found: bool,
}

fn compute_claim_slots(
    declarations: &[&StructuralTypeDeclaration],
    states: &mut [ClaimState],
) -> Result<(), &'static str> {
    // Only suspend a parent when descending into a new type. Shared children
    // have a cached result, and wide records never queue a list of siblings.
    let mut parents: Vec<ClaimFrame<'_>> = Vec::new();
    let start = |slot: usize| ClaimFrame {
        slot,
        children: super::child_types(declarations[slot]),
        found: false,
    };
    for root in 0..declarations.len() {
        if !matches!(states[root], ClaimState::Unknown) {
            continue;
        }
        states[root] = ClaimState::Active;
        let mut frame = start(root);
        loop {
            if let Some(child) = frame.children.next() {
                let slot = lookup_slot(declarations, child, |row| row.id)
                    .ok_or("complete value type is absent")?;
                match states[slot] {
                    ClaimState::Unknown => {
                        states[slot] = ClaimState::Active;
                        parents.push(frame);
                        frame = start(slot);
                    }
                    ClaimState::Active => return Err("complete value has a cyclic by-value type"),
                    ClaimState::Intrinsic | ClaimState::Present => frame.found = true,
                    ClaimState::Absent => {}
                }
                // Even after finding a claim, later children may be cyclic or missing.
                continue;
            }
            states[frame.slot] = if frame.found {
                ClaimState::Present
            } else {
                ClaimState::Absent
            };
            let Some(mut parent) = parents.pop() else {
                break;
            };
            parent.found |= frame.found;
            frame = parent;
        }
    }
    Ok(())
}

pub(crate) fn contains_claim<'types, L: DeclarationLookup<'types>>(
    current: StructuralTypeId,
    possible: &ClaimTypes<'types, L>,
) -> Result<bool, &'static str> {
    let (row, present) = possible.claim_at(possible.claim_slot(current)?)?;
    Ok(row.owns_linear_claim || super::unknown_owned_claims(row) || present)
}

fn visit<'types, L: DeclarationLookup<'types>>(
    possible: &ClaimTypes<'types, L>,
    current: StructuralTypeId,
    path: &mut Vec<Path>,
    region: &[Path],
    frontier: &mut super::ClaimFrontier<'_>,
    select_case: &impl for<'cases> Fn(
        &[Path],
        &'cases [StructuralCaseDeclaration],
    ) -> Option<&'cases StructuralCaseDeclaration>,
) -> Result<(), &'static str> {
    let (row, contains_child_claim) = possible.claim_at(possible.claim_slot(current)?)?;
    if row.owns_linear_claim || super::unknown_owned_claims(row) {
        return frontier
            .consume(path)
            .then_some(())
            .ok_or("complete value is missing its declaration-owned claim");
    }
    if !contains_child_claim {
        return Ok(());
    }
    if let Some((step, tail)) = region.split_first() {
        let fields = match (&row.shape, step) {
            (StructuralTypeShape::Record { fields, .. }, Path::Field(_))
            | (
                StructuralTypeShape::Mixed { fields, .. }
                | StructuralTypeShape::TargetSum { fields, .. },
                Path::Field(_),
            ) => fields,
            (terminal_psi::sum_or_mixed_shape_pattern!(cases), Path::Case(case)) => {
                let active = select_case(path, cases)
                    .ok_or("complete value region has no unique established case")?;
                if active.id != *case {
                    return Err("complete value region names an inactive case");
                }
                let Some((Path::Field(field), rest)) = tail.split_first() else {
                    return Err("complete value region ends in a case namespace");
                };
                let member = exactly_one(active.fields.iter(), |member| {
                    !member.relevance.is_erased() && member.identity == *field
                })
                .ok_or("complete value region has no exact payload field")?;
                path.extend([step.clone(), Path::Field(*field)]);
                match member.field_type.as_structural() {
                    Some(child) => visit(possible, child, path, rest, frontier, select_case),
                    None if rest.is_empty() => Ok(()),
                    None => Err("complete value region projects through a scalar"),
                }?;
                path.truncate(path.len() - 2);
                return Ok(());
            }
            (StructuralTypeShape::FixedArray { element, length }, Path::FixedIndex(index)) => {
                if !length.literal().is_some_and(|length| !(*index >= length)) {
                    return Err("complete value region has no exact array element");
                }
                path.push(step.clone());
                visit(possible, *element, path, tail, frontier, select_case)?;
                path.pop();
                return Ok(());
            }
            _ => return Err("complete value region has no owned storage path"),
        };
        let Path::Field(field) = step else {
            unreachable!("field branch selected above")
        };
        let member = exactly_one(fields.iter(), |member| {
            !member.relevance.is_erased() && member.identity == *field
        })
        .ok_or("complete value region has no exact field")?;
        path.push(step.clone());
        match member.field_type.as_structural() {
            Some(child) => visit(possible, child, path, tail, frontier, select_case),
            None if tail.is_empty() => Ok(()),
            None => Err("complete value region projects through a scalar"),
        }?;
        path.pop();
        return Ok(());
    }
    if let StructuralTypeShape::FixedArray { element, length } = &row.shape {
        let length = length
            .literal()
            .ok_or("complete value requires a closed array extent")?;
        if length == 0 {
            return Ok(());
        }
        path.push(Path::FixedIndex(0));
        for index in 0..length {
            *path.last_mut().expect("array path has its current index") = Path::FixedIndex(index);
            visit(possible, *element, path, &[], frontier, select_case)?;
        }
        path.pop();
        return Ok(());
    }
    let mut fields = |fields: &[terminal_psi::StructuralFieldDeclaration], path: &mut Vec<Path>| {
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            if let Some(child) = field.field_type.as_structural() {
                path.push(Path::Field(field.identity));
                visit(possible, child, path, &[], frontier, select_case)?;
                path.pop();
            }
        }
        Ok::<_, &'static str>(())
    };
    match &row.shape {
        StructuralTypeShape::Record { fields: common, .. } => fields(common, path),
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            let case =
                select_case(path, cases).ok_or("complete value has no unique established case")?;
            path.push(Path::Case(case.id));
            fields(&case.fields, path)?;
            path.pop();
            if let Some(common) = row.shape.direct_fields() {
                fields(common, path)?;
            }
            Ok(())
        }
        _ => Err("complete value claim frontier has no owned child geometry"),
    }
}

#[cfg(test)]
#[path = "complete_claims/tests.rs"]
mod tests;
