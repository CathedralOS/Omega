use crate::exactly_one::exactly_one;
use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
use terminal_psi::{StructuralPathSegment as Path, StructuralTypeDeclaration, StructuralTypeShape};

pub fn validate_complete_claim_frontier<'a>(
    possible: &ClaimTypes<'_>,
    root: StructuralTypeId,
    region: &[Path],
    claims: impl IntoIterator<Item = &'a [Path]>,
    selected: &dyn Fn(&[Path], StructuralCaseId) -> bool,
) -> Result<(), &'static str> {
    let mut held: Vec<&'a [Path]> = claims
        .into_iter()
        .filter(|path| path.starts_with(region) || region.starts_with(path))
        .collect();
    if held.len() > 1 {
        if !held.is_sorted() {
            held.sort_unstable();
        }
        if held.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("complete value repeats a live claim path");
        }
    }
    let consumed = visit(possible, root, &mut Vec::new(), region, &held, selected)?;
    if consumed != held.len() {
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

    fn present(&self, identity: StructuralTypeId) -> Option<bool> {
        let first = self.present.first()?.0.get();
        let last = self.present.last()?.0.get();
        let raw = identity.get();
        if raw < first || raw > last {
            return None;
        }
        if let Some(offset) = raw.checked_sub(first).and_then(|d| usize::try_from(d).ok())
            && let Some(&(entry_id, has_claim)) = self.present.get(offset)
            && entry_id == identity
        {
            return Some(has_claim);
        }
        self.present
            .binary_search_by_key(&identity, |(id, _)| *id)
            .ok()
            .map(|slot| self.present[slot].1)
    }
}

/// Claim queries over one declaration view: its declarations by identity
/// and the roster prepared from them.
pub struct ClaimTypes<'types> {
    declarations: ClaimDeclarations<'types>,
    roster: std::borrow::Cow<'types, ClaimRoster>,
}

type DeclarationLookup<'types> =
    dyn Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration> + 'types;

enum ClaimDeclarations<'types> {
    /// Ascending by identity.
    Rows(Vec<&'types StructuralTypeDeclaration>),
    Lookup(&'types DeclarationLookup<'types>),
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
    pub fn prepared(
        declaration: &'types DeclarationLookup<'types>,
        roster: &'types ClaimRoster,
    ) -> Self {
        Self {
            declarations: ClaimDeclarations::Lookup(declaration),
            roster: std::borrow::Cow::Borrowed(roster),
        }
    }

    pub(super) fn declaration(
        &self,
        identity: StructuralTypeId,
    ) -> Option<&'types StructuralTypeDeclaration> {
        match &self.declarations {
            ClaimDeclarations::Rows(rows) => {
                let first = rows.first()?.id.get();
                let last = rows.last()?.id.get();
                let raw = identity.get();
                if raw < first || raw > last {
                    return None;
                }
                if let Some(offset) = raw.checked_sub(first).and_then(|d| usize::try_from(d).ok())
                    && let Some(&row) = rows.get(offset)
                    && row.id == identity
                {
                    return Some(row);
                }
                rows.binary_search_by_key(&identity, |row| row.id)
                    .ok()
                    .map(|slot| rows[slot])
            }
            ClaimDeclarations::Lookup(lookup) => lookup(identity),
        }
    }
}

fn lookup_declaration_slot(
    declarations: &[&StructuralTypeDeclaration],
    target: StructuralTypeId,
) -> Option<usize> {
    let first = declarations.first()?.id.get();
    let last = declarations.last()?.id.get();
    let raw = target.get();
    if raw < first || raw > last {
        return None;
    }
    if let Some(offset) = raw.checked_sub(first).and_then(|d| usize::try_from(d).ok())
        && declarations.get(offset).is_some_and(|row| row.id == target)
    {
        return Some(offset);
    }
    declarations
        .binary_search_by_key(&target, |row| row.id)
        .ok()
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
                let slot = lookup_declaration_slot(declarations, child)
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

pub(crate) fn contains_claim(
    current: StructuralTypeId,
    possible: &ClaimTypes<'_>,
) -> Result<bool, &'static str> {
    let row = possible
        .declaration(current)
        .ok_or("complete value type is absent")?;
    let present = possible
        .roster
        .present(current)
        .ok_or("complete value type is absent")?;
    Ok(row.owns_linear_claim || super::unknown_owned_claims(row) || present)
}

fn visit(
    possible: &ClaimTypes<'_>,
    current: StructuralTypeId,
    path: &mut Vec<Path>,
    region: &[Path],
    held: &[&[Path]],
    selected: &dyn Fn(&[Path], StructuralCaseId) -> bool,
) -> Result<usize, &'static str> {
    let row = possible
        .declaration(current)
        .ok_or("complete value type is absent")?;
    if row.owns_linear_claim || super::unknown_owned_claims(row) {
        return held
            .binary_search(&path.as_slice())
            .is_ok()
            .then_some(1)
            .ok_or("complete value is missing its declaration-owned claim");
    }
    if !possible
        .roster
        .present(current)
        .ok_or("complete value type is absent")?
    {
        return Ok(0);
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
                let active = exactly_one(cases.iter(), |case| selected(path, case.id))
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
                let count = match member.field_type.as_structural() {
                    Some(child) => visit(possible, child, path, rest, held, selected),
                    None if rest.is_empty() => Ok(0),
                    None => Err("complete value region projects through a scalar"),
                }?;
                path.truncate(path.len() - 2);
                return Ok(count);
            }
            (StructuralTypeShape::FixedArray { element, length }, Path::FixedIndex(index)) => {
                if length.literal().is_none_or(|length| *index >= length) {
                    return Err("complete value region has no exact array element");
                }
                path.push(step.clone());
                let count = visit(possible, *element, path, tail, held, selected)?;
                path.pop();
                return Ok(count);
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
        let count = match member.field_type.as_structural() {
            Some(child) => visit(possible, child, path, tail, held, selected),
            None if tail.is_empty() => Ok(0),
            None => Err("complete value region projects through a scalar"),
        }?;
        path.pop();
        return Ok(count);
    }
    if let StructuralTypeShape::FixedArray { element, length } = &row.shape {
        let length = length
            .literal()
            .ok_or("complete value requires a closed array extent")?;
        if length == 0 {
            return Ok(0);
        }
        let mut count = 0;
        path.push(Path::FixedIndex(0));
        for index in 0..length {
            *path.last_mut().expect("array path has its current index") = Path::FixedIndex(index);
            count += visit(possible, *element, path, &[], held, selected)?;
        }
        path.pop();
        return Ok(count);
    }
    let fields = |fields: &[terminal_psi::StructuralFieldDeclaration], path: &mut Vec<Path>| {
        let mut count = 0;
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            if let Some(child) = field.field_type.as_structural() {
                path.push(Path::Field(field.identity));
                count += visit(possible, child, path, &[], held, selected)?;
                path.pop();
            }
        }
        Ok::<_, &'static str>(count)
    };
    match &row.shape {
        StructuralTypeShape::Record { fields: common, .. } => fields(common, path),
        terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
            let case = exactly_one(cases.iter(), |case| selected(path, case.id))
                .ok_or("complete value has no unique established case")?;
            path.push(Path::Case(case.id));
            let mut count = fields(&case.fields, path)?;
            path.pop();
            if let Some(common) = row.shape.direct_fields() {
                count += fields(common, path)?;
            }
            Ok(count)
        }
        _ => Err("complete value claim frontier has no owned child geometry"),
    }
}

#[cfg(test)]
mod tests;
