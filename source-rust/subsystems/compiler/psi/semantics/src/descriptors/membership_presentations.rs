// Rewrites structural domain memberships from a source carrier to an unchanged
// borrowed-referent destination carrier when both share an identical acyclic theory.

use semantic_vocabulary::{StructuralDomainId, StructuralTypeId};
use terminal_psi::{StructuralDomainDeclaration, StructuralPathQualification};

pub fn present_structural_memberships<'types, 'domains>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domains StructuralDomainDeclaration> + Clone,
    destination: StructuralTypeId,
    whole: &mut Vec<StructuralDomainId>,
    projected: &mut Vec<StructuralPathQualification>,
) -> Result<(), &'static str> {
    present_structural_membership_contract(
        types,
        domains,
        destination,
        whole,
        projected,
        &mut Vec::new(),
    )
}

pub(crate) fn present_structural_membership_contract<'types, 'domains>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domains StructuralDomainDeclaration> + Clone,
    destination: StructuralTypeId,
    whole: &mut Vec<StructuralDomainId>,
    projected: &mut Vec<StructuralPathQualification>,
    additional_input: &mut Vec<StructuralPathQualification>,
) -> Result<(), &'static str> {
    if whole.is_empty() && projected.is_empty() && additional_input.is_empty() {
        return Ok(());
    }
    let index = DomainPresentationIndex::new(domains);
    let mut scratch = TheorySearchScratch::new(index.rows.len());
    let mut present = |domain: StructuralDomainId, carrier: StructuralTypeId| {
        let source_index = index
            .find_by_id(domain)
            .ok_or("membership presentation has no source domain")?;
        let source = index.rows[source_index];
        if source.carrier == carrier {
            return Ok(domain);
        }
        if crate::borrowed_referent_presentation(types.clone(), source.carrier, carrier)
            != Some(crate::BorrowedReferentPresentation::Unchanged)
        {
            return Err("membership presentation changes its observed carrier");
        }
        let mut matched: Option<StructuralDomainId> = None;
        for &(_, candidate_index) in index.candidates_for(source.semantic_domain, carrier) {
            if same_presented_theory(&index, source_index, candidate_index, &mut scratch) {
                if matched.is_some() {
                    return Err("membership presentation has ambiguous destination theories");
                }
                matched = Some(index.rows[candidate_index].id);
            }
        }
        matched.ok_or("membership presentation has no identical destination theory")
    };
    for domain in whole.iter_mut() {
        *domain = present(*domain, destination)?;
    }
    for row in projected.iter_mut().chain(additional_input.iter_mut()) {
        let carrier = crate::qualification_path_carrier(types.clone(), destination, &row.path)
            .ok_or("membership presentation has no destination path carrier")?;
        row.domain = present(row.domain, carrier)?;
    }
    if whole.len() > 1 && !whole.is_sorted_by(|left, right| left < right) {
        whole.sort_unstable();
        whole.dedup();
    }
    if projected.len() > 1 && !projected.is_sorted_by(|left, right| left < right) {
        projected.sort_unstable();
        projected.dedup();
    }
    if additional_input.len() > 1 && !additional_input.is_sorted_by(|left, right| left < right) {
        additional_input.sort_unstable();
        additional_input.dedup();
    }
    Ok(())
}

struct DomainPresentationIndex<'domains> {
    rows: Vec<&'domains StructuralDomainDeclaration>,
    dense_by_id: Option<(u64, Vec<usize>)>, // `(min_id, row_index_or_MAX)` used when ID span <= `4 * len + 64`.
    sparse_by_id: Vec<(StructuralDomainId, usize)>, // Sorted fallback when `dense_by_id` is `None`.
    by_semantic_carrier: Vec<(
        (semantic_vocabulary::DomainSemanticId, StructuralTypeId),
        usize,
    )>, // Sorted by `(semantic_domain, carrier)` for binary-searched range scans.
}

impl<'domains> DomainPresentationIndex<'domains> {
    fn new(domains: impl Iterator<Item = &'domains StructuralDomainDeclaration>) -> Self {
        let rows: Vec<&'domains StructuralDomainDeclaration> = domains.collect();
        let mut min_id = u64::MAX;
        let mut max_id = 0u64;
        for row in &rows {
            let raw_id = row.id.get();
            min_id = min_id.min(raw_id);
            max_id = max_id.max(raw_id);
        }
        let dense_limit = rows.len().saturating_mul(4).saturating_add(64) as u64;
        let (dense_by_id, sparse_by_id) = if !rows.is_empty() && max_id - min_id <= dense_limit {
            let mut dense = vec![usize::MAX; (max_id - min_id) as usize + 1];
            for (row_index, row) in rows.iter().enumerate() {
                let slot = &mut dense[(row.id.get() - min_id) as usize];
                if *slot == usize::MAX {
                    *slot = row_index;
                }
            }
            (Some((min_id, dense)), Vec::new())
        } else {
            let mut entries: Vec<(StructuralDomainId, usize)> = rows
                .iter()
                .enumerate()
                .map(|(row_index, row)| (row.id, row_index))
                .collect();
            if !entries.is_sorted_by_key(|(id, _)| *id) {
                entries.sort_by_key(|(id, _)| *id);
            }
            entries.dedup_by_key(|(id, _)| *id);
            (None, entries)
        };
        let mut by_semantic_carrier: Vec<(
            (semantic_vocabulary::DomainSemanticId, StructuralTypeId),
            usize,
        )> = rows
            .iter()
            .enumerate()
            .map(|(row_index, row)| ((row.semantic_domain, row.carrier), row_index))
            .collect();
        if !by_semantic_carrier.is_sorted_by_key(|(key, _)| *key) {
            by_semantic_carrier.sort_unstable_by_key(|(key, _)| *key);
        }
        Self {
            rows,
            dense_by_id,
            sparse_by_id,
            by_semantic_carrier,
        }
    }

    fn find_by_id(&self, domain_id: StructuralDomainId) -> Option<usize> {
        if let Some((base_id, dense)) = &self.dense_by_id {
            let offset = usize::try_from(domain_id.get().checked_sub(*base_id)?).ok()?;
            let row_index = *dense.get(offset)?;
            (row_index != usize::MAX).then_some(row_index)
        } else {
            self.sparse_by_id
                .binary_search_by_key(&domain_id, |(id, _)| *id)
                .ok()
                .map(|entry_index| self.sparse_by_id[entry_index].1)
        }
    }

    fn candidates_for(
        &self,
        semantic_domain: semantic_vocabulary::DomainSemanticId,
        carrier: StructuralTypeId,
    ) -> &[(
        (semantic_vocabulary::DomainSemanticId, StructuralTypeId),
        usize,
    )] {
        let target = (semantic_domain, carrier);
        let start = self
            .by_semantic_carrier
            .partition_point(|(key, _)| *key < target);
        let rest = &self.by_semantic_carrier[start..];
        let count = rest.partition_point(|(key, _)| *key == target);
        &rest[..count]
    }

    fn resolve_unique(
        &self,
        semantic_domain: semantic_vocabulary::DomainSemanticId,
        carrier: StructuralTypeId,
    ) -> Option<usize> {
        let matches = self.candidates_for(semantic_domain, carrier);
        (matches.len() == 1).then(|| matches[0].1)
    }
}

struct TheorySearchScratch {
    pending: Vec<(usize, usize, bool)>, // Iterative DFS stack of `(source_idx, dest_idx, post_order_exit)`.
    active_stack: Vec<usize>, // Currently open `source_idx` frames for cycle detection and cleanup.
    active_marks: Vec<bool>,  // Indexed by `source_idx`; true while on `active_stack`.
    visited_marks: Vec<bool>, // Indexed by `source_idx`; true once fully verified.
    touched_visited: Vec<usize>, // Indices set in `visited_marks` so `clear_marks` resets in O(touched).
}

impl TheorySearchScratch {
    fn new(domain_count: usize) -> Self {
        Self {
            pending: Vec::new(),
            active_stack: Vec::new(),
            active_marks: vec![false; domain_count],
            visited_marks: vec![false; domain_count],
            touched_visited: Vec::new(),
        }
    }

    fn clear_marks(&mut self) {
        self.pending.clear();
        for row_index in self.active_stack.drain(..) {
            self.active_marks[row_index] = false;
        }
        for row_index in self.touched_visited.drain(..) {
            self.visited_marks[row_index] = false;
        }
    }
}

fn domains_have_same_local_theory<'a>(
    source: &'a StructuralDomainDeclaration,
    destination: &StructuralDomainDeclaration,
) -> Option<&'a [semantic_vocabulary::DomainSemanticId]> {
    if source.semantic_domain != destination.semantic_domain
        || source.complete_predicate_theory != destination.complete_predicate_theory
        || source.predicate != destination.predicate
        || source.content_projection != destination.content_projection
        || source.byte_predicate != destination.byte_predicate
        || source.establishment_routes != destination.establishment_routes
        || source.access_policy != destination.access_policy
    {
        return None;
    }
    let (Some(source_required), Some(destination_required)) = (
        &source.required_memberships,
        &destination.required_memberships,
    ) else {
        return None;
    };
    if source_required != destination_required
        || !source_required.windows(2).all(|pair| pair[0] < pair[1])
    {
        return None;
    }
    Some(source_required.as_slice())
}

fn same_presented_theory(
    index: &DomainPresentationIndex<'_>,
    source_index: usize,
    destination_index: usize,
    scratch: &mut TheorySearchScratch,
) -> bool {
    let source = index.rows[source_index];
    let destination = index.rows[destination_index];
    let Some(root_required) = domains_have_same_local_theory(source, destination) else {
        return false;
    };
    if index
        .resolve_unique(source.semantic_domain, source.carrier)
        .map(|row_index| index.rows[row_index].id)
        != Some(source.id)
        || index
            .resolve_unique(destination.semantic_domain, destination.carrier)
            .map(|row_index| index.rows[row_index].id)
            != Some(destination.id)
    {
        return false;
    }
    if root_required.is_empty() {
        return true;
    }
    scratch.clear_marks();
    scratch
        .pending
        .push((source_index, destination_index, true));
    for required in root_required.iter().rev() {
        let Some(source_parent) = index.resolve_unique(*required, source.carrier) else {
            scratch.clear_marks();
            return false;
        };
        let Some(destination_parent) = index.resolve_unique(*required, destination.carrier) else {
            scratch.clear_marks();
            return false;
        };
        scratch
            .pending
            .push((source_parent, destination_parent, false));
    }
    scratch.active_stack.push(source_index);
    scratch.active_marks[source_index] = true;
    let mut matches = true;
    while let Some((current_source_index, current_destination_index, completed)) =
        scratch.pending.pop()
    {
        if completed {
            if scratch.active_stack.pop() != Some(current_source_index) {
                matches = false;
                break;
            }
            scratch.active_marks[current_source_index] = false;
            if !scratch.visited_marks[current_source_index] {
                scratch.visited_marks[current_source_index] = true;
                scratch.touched_visited.push(current_source_index);
            }
            continue;
        }
        if scratch.active_marks[current_source_index] {
            matches = false;
            break;
        }
        if scratch.visited_marks[current_source_index] {
            continue;
        }
        let current_source = index.rows[current_source_index];
        let current_destination = index.rows[current_destination_index];
        let Some(source_required) =
            domains_have_same_local_theory(current_source, current_destination)
        else {
            matches = false;
            break;
        };
        scratch.active_stack.push(current_source_index);
        scratch.active_marks[current_source_index] = true;
        scratch
            .pending
            .push((current_source_index, current_destination_index, true));
        let mut parents_ok = true;
        for required in source_required.iter().rev() {
            let Some(source_parent) = index.resolve_unique(*required, current_source.carrier)
            else {
                parents_ok = false;
                break;
            };
            let Some(destination_parent) =
                index.resolve_unique(*required, current_destination.carrier)
            else {
                parents_ok = false;
                break;
            };
            scratch
                .pending
                .push((source_parent, destination_parent, false));
        }
        if !parents_ok {
            matches = false;
            break;
        }
    }
    scratch.clear_marks();
    matches
}
