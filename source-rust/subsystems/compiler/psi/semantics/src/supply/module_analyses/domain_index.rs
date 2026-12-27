// Indexed read-only view of a module's `StructuralDomainDeclaration` catalog.
//
// Built lazily once per `ModuleAnalyses` to eliminate O(D^2) linear scans over
// `module.types.structural_domains` during payload membership closure, byte
// qualification checks, transfer-source validation, and callable contract checks.
// Duplicate `StructuralDomainId` and duplicate `(carrier, semantic_domain)`
// entries store `u32::MAX` sentinels so every lookup fails closed to `None`.

use std::sync::OnceLock;

use semantic_vocabulary::{DomainSemanticId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{ByteSequencePredicate, ByteSequencePredicateSet, StructuralDomainDeclaration};

use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;

const DUPLICATE_SENTINEL: u32 = u32::MAX;

pub(crate) struct StructuralDomainTables {
    by_id: Box<[(StructuralDomainId, u32)]>,
    dense_by_id: Box<[u32]>,
    by_carrier: Box<[(StructuralTypeId, u32)]>,
    by_carrier_semantic: Box<[((StructuralTypeId, DomainSemanticId), u32)]>,
    closable_by_carrier: Box<[(StructuralTypeId, usize)]>,
    closable_empty_proven: Box<[OnceLock<bool>]>,
    content_independent: Box<[StructuralDomainId]>,
    primitive_byte_predicate: Box<[Option<ByteSequencePredicate>]>,
    byte_domains_by_carrier: Box<[(StructuralTypeId, u32)]>,
    unrouted_well_formed: Box<[bool]>,
    is_byte_carrier_domain: Box<[bool]>,
    type_reaches_closable: OnceLock<Box<[bool]>>,
}

#[derive(Clone, Copy)]
pub struct StructuralDomainIndex<'module> {
    domains: &'module [StructuralDomainDeclaration],
    tables: &'module StructuralDomainTables,
}

impl StructuralDomainTables {
    pub(crate) fn new(
        domains: &[StructuralDomainDeclaration],
        type_index: &StructuralTypeIndex<'_>,
    ) -> Self {
        let domain_count = domains.len();
        let can_index_u32 = u32::try_from(domain_count).is_ok() && domain_count < u32::MAX as usize;

        let mut by_id_vec: Vec<(StructuralDomainId, u32)> = Vec::with_capacity(domain_count);
        let mut by_carrier_vec: Vec<(StructuralTypeId, u32)> = Vec::with_capacity(domain_count);
        let mut by_carrier_semantic_vec: Vec<((StructuralTypeId, DomainSemanticId), u32)> =
            Vec::with_capacity(domain_count);
        let mut closable_vec: Vec<(StructuralTypeId, usize)> = Vec::new();
        let mut primitive_byte_vec: Vec<Option<ByteSequencePredicate>> =
            Vec::with_capacity(domain_count);
        let mut byte_domains_vec: Vec<(StructuralTypeId, u32)> = Vec::new();
        let mut is_byte_carrier_vec: Vec<bool> = Vec::with_capacity(domain_count);

        for (slot, declaration) in domains.iter().enumerate() {
            let slot_u32 = if can_index_u32 {
                slot as u32
            } else {
                DUPLICATE_SENTINEL
            };
            by_id_vec.push((declaration.id, slot_u32));
            by_carrier_vec.push((declaration.carrier, slot_u32));
            by_carrier_semantic_vec
                .push(((declaration.carrier, declaration.semantic_domain), slot_u32));
            if declaration.content_projection.is_none()
                && declaration.establishment_routes.is_none()
                && declaration.predicate.is_some()
                && declaration.required_memberships.is_some()
            {
                closable_vec.push((declaration.carrier, slot));
            }
            let primitive = if declaration.content_projection.is_none()
                && declaration.establishment_routes.is_none()
                && declaration.has_no_required_memberships()
                && crate::scalars::bytes::byte_sequence_predicates::primitive_byte_domain_theory_matches(
                    declaration,
                )
            {
                declaration.byte_predicate
            } else {
                None
            };
            primitive_byte_vec.push(primitive);
            is_byte_carrier_vec.push(
                declaration.byte_predicate.is_some()
                    || crate::byte_predicate_carrier(type_index, declaration.carrier),
            );
        }

        if by_id_vec.len() > 1 && !by_id_vec.is_sorted_by_key(|&(id, _)| id) {
            by_id_vec.sort_unstable_by_key(|&(id, _)| id);
        }
        let mut scan_index = 0usize;
        while scan_index < by_id_vec.len() {
            let current_id = by_id_vec[scan_index].0;
            let mut end_index = scan_index + 1;
            while end_index < by_id_vec.len() && by_id_vec[end_index].0 == current_id {
                end_index += 1;
            }
            if end_index - scan_index > 1 {
                for entry in &mut by_id_vec[scan_index..end_index] {
                    entry.1 = DUPLICATE_SENTINEL;
                }
            }
            scan_index = end_index;
        }
        let max_id = by_id_vec.last().map_or(0, |&(id, _)| id.get());
        let dense_limit = domain_count.saturating_mul(4).saturating_add(64) as u64;
        let dense_by_id = if !by_id_vec.is_empty() && max_id <= dense_limit && can_index_u32 {
            let mut table = vec![0u32; max_id as usize + 1];
            for &(id, slot_u32) in &by_id_vec {
                let target = if slot_u32 == DUPLICATE_SENTINEL {
                    DUPLICATE_SENTINEL
                } else {
                    slot_u32 + 1
                };
                table[id.get() as usize] = target;
            }
            table.into_boxed_slice()
        } else {
            Box::default()
        };

        let unique_by_id = |slot: usize| -> bool {
            let id = domains[slot].id;
            if !dense_by_id.is_empty() {
                let raw = dense_by_id.get(id.get() as usize).copied().unwrap_or(0);
                raw != 0 && raw != DUPLICATE_SENTINEL && (raw - 1) as usize == slot
            } else {
                by_id_vec
                    .binary_search_by_key(&id, |&(candidate, _)| candidate)
                    .ok()
                    .is_some_and(|position| by_id_vec[position].1 == slot as u32)
            }
        };

        for (slot, primitive) in primitive_byte_vec.iter_mut().enumerate() {
            if primitive.is_some() && !unique_by_id(slot) {
                *primitive = None;
            } else if primitive.is_some() && can_index_u32 {
                byte_domains_vec.push((domains[slot].carrier, slot as u32));
            }
        }

        if by_carrier_vec.len() > 1 && !by_carrier_vec.is_sorted() {
            by_carrier_vec.sort_unstable();
        }
        if byte_domains_vec.len() > 1 && !byte_domains_vec.is_sorted() {
            byte_domains_vec.sort_unstable();
        }
        if by_carrier_semantic_vec.len() > 1
            && !by_carrier_semantic_vec.is_sorted_by_key(|&(key, _)| key)
        {
            by_carrier_semantic_vec.sort_unstable_by_key(|&(key, _)| key);
        }
        let mut sem_index = 0usize;
        while sem_index < by_carrier_semantic_vec.len() {
            let current_key = by_carrier_semantic_vec[sem_index].0;
            let mut end_index = sem_index + 1;
            while end_index < by_carrier_semantic_vec.len()
                && by_carrier_semantic_vec[end_index].0 == current_key
            {
                end_index += 1;
            }
            if end_index - sem_index > 1 {
                for entry in &mut by_carrier_semantic_vec[sem_index..end_index] {
                    entry.1 = DUPLICATE_SENTINEL;
                }
            }
            sem_index = end_index;
        }
        if closable_vec.len() > 1 && !closable_vec.is_sorted() {
            closable_vec.sort_unstable();
        }
        let closable_empty_proven = (0..closable_vec.len())
            .map(|_| OnceLock::new())
            .collect::<Box<[_]>>();

        let content_independent =
            StructuralDomainDeclaration::content_independent_memberships(domains)
                .into_boxed_slice();

        let by_carrier_semantic = by_carrier_semantic_vec.into_boxed_slice();
        let unrouted_well_formed = if can_index_u32 {
            compute_unrouted_well_formed(domains, &by_carrier_semantic, &unique_by_id)
        } else {
            vec![false; domain_count].into_boxed_slice()
        };

        Self {
            by_id: by_id_vec.into_boxed_slice(),
            dense_by_id,
            by_carrier: by_carrier_vec.into_boxed_slice(),
            by_carrier_semantic,
            closable_by_carrier: closable_vec.into_boxed_slice(),
            closable_empty_proven,
            content_independent,
            primitive_byte_predicate: primitive_byte_vec.into_boxed_slice(),
            byte_domains_by_carrier: byte_domains_vec.into_boxed_slice(),
            unrouted_well_formed,
            is_byte_carrier_domain: is_byte_carrier_vec.into_boxed_slice(),
            type_reaches_closable: OnceLock::new(),
        }
    }
}

impl<'module> StructuralDomainIndex<'module> {
    #[inline]
    pub(crate) fn from_tables(
        domains: &'module [StructuralDomainDeclaration],
        tables: &'module StructuralDomainTables,
    ) -> Self {
        Self { domains, tables }
    }

    #[inline]
    pub fn domains(&self) -> &'module [StructuralDomainDeclaration] {
        self.domains
    }

    #[inline]
    pub fn unique(
        &self,
        domain: StructuralDomainId,
    ) -> Option<(usize, &'module StructuralDomainDeclaration)> {
        let slot = if !self.tables.dense_by_id.is_empty() {
            let index = usize::try_from(domain.get()).ok()?;
            let raw = *self.tables.dense_by_id.get(index)?;
            if raw == 0 || raw == DUPLICATE_SENTINEL {
                return None;
            }
            (raw - 1) as usize
        } else {
            let position = self
                .tables
                .by_id
                .binary_search_by_key(&domain, |&(candidate, _)| candidate)
                .ok()?;
            let raw = self.tables.by_id[position].1;
            if raw == DUPLICATE_SENTINEL {
                return None;
            }
            raw as usize
        };
        Some((slot, &self.domains[slot]))
    }

    #[inline]
    pub fn unique_by_carrier_semantic(
        &self,
        carrier: StructuralTypeId,
        semantic_domain: DomainSemanticId,
    ) -> Option<(usize, &'module StructuralDomainDeclaration)> {
        let raw =
            lookup_carrier_semantic(&self.tables.by_carrier_semantic, carrier, semantic_domain)?;
        let slot = raw as usize;
        Some((slot, &self.domains[slot]))
    }

    #[inline]
    pub fn closable_by_carrier(&self) -> &'module [(StructuralTypeId, usize)] {
        &self.tables.closable_by_carrier
    }

    /// True if `carrier` or any non-erased structural descendant reachable
    /// through `entry::close_with_domain_index` carries a closable domain.
    /// Fails closed (`true`) when `carrier` is absent from `type_index`.
    #[inline]
    pub fn type_reaches_closable(
        &self,
        type_index: &StructuralTypeIndex<'_>,
        carrier: StructuralTypeId,
    ) -> bool {
        if self.tables.closable_by_carrier.is_empty() {
            return false;
        }
        let Some(position) = type_index.position(carrier) else {
            return true;
        };
        let table = self.tables.type_reaches_closable.get_or_init(|| {
            let type_count = type_index.len();
            let mut parent_counts = vec![0usize; type_count];
            let mut raw_edges: Vec<(usize, usize)> = Vec::new();
            let mut reaches = vec![false; type_count];
            let mut pending: Vec<usize> = Vec::new();
            for (slot, reaches_slot) in reaches.iter_mut().enumerate() {
                let declaration = type_index.get(slot);
                if self
                    .tables
                    .closable_by_carrier
                    .binary_search_by_key(&declaration.id, |&(candidate, _)| candidate)
                    .is_ok()
                {
                    *reaches_slot = true;
                    pending.push(slot);
                }
                if let Some(fields) = declaration.shape.direct_fields() {
                    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                        if let terminal_psi::StructuralFieldType::Structural(child) =
                            field.field_type
                            && let Some(child_slot) = type_index.position(child)
                        {
                            parent_counts[child_slot] += 1;
                            raw_edges.push((child_slot, slot));
                        }
                    }
                }
                if let terminal_psi::StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } = declaration.shape
                    && (1..=4096).contains(&length)
                    && let Some(child_slot) = type_index.position(element)
                {
                    parent_counts[child_slot] += 1;
                    raw_edges.push((child_slot, slot));
                }
            }
            let mut offsets = Vec::with_capacity(type_count + 1);
            let mut running = 0usize;
            for count in parent_counts {
                offsets.push(running);
                running += count;
            }
            offsets.push(running);
            let mut cursors = offsets[..type_count].to_vec();
            let mut parents = vec![0usize; running];
            for (child_slot, parent_slot) in raw_edges {
                let write_slot = cursors[child_slot];
                parents[write_slot] = parent_slot;
                cursors[child_slot] = write_slot + 1;
            }
            while let Some(child_slot) = pending.pop() {
                for &parent_slot in &parents[offsets[child_slot]..offsets[child_slot + 1]] {
                    if !reaches[parent_slot] {
                        reaches[parent_slot] = true;
                        pending.push(parent_slot);
                    }
                }
            }
            reaches.into_boxed_slice()
        });
        if table.len() != type_index.len() {
            return true;
        }
        if let Some(&reaches) = table.get(position) {
            reaches
        } else {
            true
        }
    }

    #[inline]
    pub fn closable_empty_cell(&self, closable_position: usize) -> Option<&'module OnceLock<bool>> {
        self.tables.closable_empty_proven.get(closable_position)
    }

    #[inline]
    pub fn content_independent(&self) -> &'module [StructuralDomainId] {
        &self.tables.content_independent
    }

    #[inline]
    pub fn is_unrouted_well_formed(&self, domain: StructuralDomainId) -> bool {
        self.unique(domain)
            .is_some_and(|(slot, _)| self.tables.unrouted_well_formed[slot])
    }

    #[inline]
    pub fn is_byte_carrier_domain(&self, domain: StructuralDomainId) -> bool {
        self.unique(domain)
            .is_some_and(|(slot, _)| self.tables.is_byte_carrier_domain[slot])
    }

    #[inline]
    pub fn is_primitive_byte_domain(
        &self,
        carrier: StructuralTypeId,
        domain: StructuralDomainId,
    ) -> bool {
        self.primitive_byte_predicate(carrier, domain).is_some()
    }

    #[inline]
    pub fn primitive_byte_predicate(
        &self,
        carrier: StructuralTypeId,
        domain: StructuralDomainId,
    ) -> Option<ByteSequencePredicate> {
        let (slot, declaration) = self.unique(domain)?;
        if declaration.carrier != carrier {
            return None;
        }
        self.tables.primitive_byte_predicate[slot]
    }

    pub fn byte_domains_matching(
        &self,
        carrier: StructuralTypeId,
        supplied: ByteSequencePredicateSet,
        out: &mut Vec<StructuralDomainId>,
    ) {
        let start = self
            .tables
            .byte_domains_by_carrier
            .partition_point(|&(candidate, _)| candidate < carrier);
        for &(candidate, slot_u32) in &self.tables.byte_domains_by_carrier[start..] {
            if candidate != carrier {
                break;
            }
            let slot = slot_u32 as usize;
            if let Some(predicate) = self.tables.primitive_byte_predicate[slot] {
                let mut required = ByteSequencePredicateSet::EMPTY;
                required.insert(predicate);
                if supplied.implies(required) {
                    out.push(self.domains[slot].id);
                }
            }
        }
    }

    #[inline]
    pub fn for_carrier(&self, carrier: StructuralTypeId) -> &'module [(StructuralTypeId, u32)] {
        let start = self
            .tables
            .by_carrier
            .partition_point(|&(candidate, _)| candidate < carrier);
        let len =
            self.tables.by_carrier[start..].partition_point(|&(candidate, _)| candidate == carrier);
        &self.tables.by_carrier[start..start + len]
    }

    /// Indexed equivalent of `StructuralDomainDeclaration::missing_membership_requirements`.
    pub fn missing_membership_requirements_indexed(
        &self,
        root: &StructuralDomainDeclaration,
        supplied: &[StructuralDomainId],
        out: &mut Vec<&'module StructuralDomainDeclaration>,
    ) -> Option<()> {
        out.clear();
        let carrier = root.carrier;
        let mut supplied_nodes: Vec<DomainSemanticId> = Vec::new();
        if !supplied.is_empty() {
            let mut pending: Vec<(DomainSemanticId, bool)> = Vec::new();
            let mut active: Vec<DomainSemanticId> = Vec::new();
            let mut visited: Vec<DomainSemanticId> = Vec::new();
            for &supplied_id in supplied {
                let (_, supplied_decl) = self.unique(supplied_id)?;
                if supplied_decl.carrier != carrier {
                    return None;
                }
                let (_, canonical_decl) =
                    self.unique_by_carrier_semantic(carrier, supplied_decl.semantic_domain)?;
                pending.clear();
                active.clear();
                visited.clear();
                pending.push((canonical_decl.semantic_domain, false));
                while let Some((semantic_domain, completed)) = pending.pop() {
                    if completed {
                        if active.pop() != Some(semantic_domain) {
                            return None;
                        }
                        visited.push(semantic_domain);
                        continue;
                    }
                    if active.contains(&semantic_domain) {
                        return None;
                    }
                    if visited.contains(&semantic_domain) {
                        continue;
                    }
                    let (_, node) = self.unique_by_carrier_semantic(carrier, semantic_domain)?;
                    supplied_nodes.push(semantic_domain);
                    active.push(semantic_domain);
                    pending.push((semantic_domain, true));
                    if let Some(required) = node.required_memberships.as_deref() {
                        if !required.windows(2).all(|pair| pair[0] < pair[1]) {
                            return None;
                        }
                        pending.extend(required.iter().rev().map(|&req| (req, false)));
                    }
                }
            }
            if supplied_nodes.len() > 1 {
                if !supplied_nodes.is_sorted() {
                    supplied_nodes.sort_unstable();
                }
                supplied_nodes.dedup();
            }
        }
        let mut pending: Vec<(DomainSemanticId, bool)> = vec![(root.semantic_domain, false)];
        let mut active: Vec<DomainSemanticId> = Vec::new();
        let mut visited: Vec<DomainSemanticId> = Vec::new();
        while let Some((semantic_domain, completed)) = pending.pop() {
            if completed {
                if active.pop() != Some(semantic_domain) {
                    return None;
                }
                visited.push(semantic_domain);
                continue;
            }
            if !supplied_nodes.is_empty() && supplied_nodes.binary_search(&semantic_domain).is_ok()
            {
                continue;
            }
            if active.contains(&semantic_domain) {
                return None;
            }
            if visited.contains(&semantic_domain) {
                continue;
            }
            let (_, node) = self.unique_by_carrier_semantic(carrier, semantic_domain)?;
            let required = node.required_memberships.as_deref()?;
            if !required.windows(2).all(|pair| pair[0] < pair[1]) {
                return None;
            }
            out.push(node);
            active.push(semantic_domain);
            pending.push((semantic_domain, true));
            pending.extend(required.iter().rev().map(|&req| (req, false)));
        }
        Some(())
    }
}

#[inline]
fn lookup_carrier_semantic(
    table: &[((StructuralTypeId, DomainSemanticId), u32)],
    carrier: StructuralTypeId,
    semantic_domain: DomainSemanticId,
) -> Option<u32> {
    let position = table
        .binary_search_by_key(&(carrier, semantic_domain), |&(key, _)| key)
        .ok()?;
    let raw = table[position].1;
    (raw != DUPLICATE_SENTINEL).then_some(raw)
}

// Compute per-slot `unrouted_well_formed` using DFS with 3-state memoization
// (`0` = unvisited, `1` = on active stack, `2` = verified true, `3` = failed)
// so every domain's full requirement closure is checked in O(V + E) total.
fn compute_unrouted_well_formed(
    domains: &[StructuralDomainDeclaration],
    by_carrier_semantic: &[((StructuralTypeId, DomainSemanticId), u32)],
    unique_by_id: &impl Fn(usize) -> bool,
) -> Box<[bool]> {
    let count = domains.len();
    let mut state = vec![0u8; count];
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for start_slot in 0..count {
        if state[start_slot] != 0 {
            continue;
        }
        stack.push((start_slot, false));
        while let Some((slot, exiting)) = stack.pop() {
            if exiting {
                if state[slot] != 1 {
                    continue;
                }
                let node = &domains[slot];
                let mut ok = node.establishment_routes.is_none()
                    && node.required_memberships.is_some()
                    && lookup_carrier_semantic(
                        by_carrier_semantic,
                        node.carrier,
                        node.semantic_domain,
                    ) == Some(slot as u32);
                if ok && let Some(required) = node.required_memberships.as_deref() {
                    if !required.windows(2).all(|pair| pair[0] < pair[1]) {
                        ok = false;
                    } else {
                        for &req in required {
                            match lookup_carrier_semantic(by_carrier_semantic, node.carrier, req) {
                                Some(child) if state[child as usize] == 2 => {}
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                }
                state[slot] = if ok { 2 } else { 3 };
                continue;
            }
            if state[slot] == 2 || state[slot] == 3 {
                continue;
            }
            if state[slot] == 1 {
                // Cycle encountered: fail closed.
                state[slot] = 3;
                continue;
            }
            let node = &domains[slot];
            let Some(required) = node.required_memberships.as_deref() else {
                state[slot] = 3;
                continue;
            };
            if node.establishment_routes.is_some()
                || !required.windows(2).all(|pair| pair[0] < pair[1])
                || lookup_carrier_semantic(by_carrier_semantic, node.carrier, node.semantic_domain)
                    != Some(slot as u32)
            {
                state[slot] = 3;
                continue;
            }
            state[slot] = 1;
            stack.push((slot, true));
            for &req in required.iter().rev() {
                let Some(child_raw) =
                    lookup_carrier_semantic(by_carrier_semantic, node.carrier, req)
                else {
                    state[slot] = 3;
                    break;
                };
                let child = child_raw as usize;
                if state[child] == 1 || state[child] == 3 {
                    state[slot] = 3;
                    break;
                }
                if state[child] == 0 {
                    stack.push((child, false));
                }
            }
        }
    }
    let mut result = vec![false; count];
    for (slot, &slot_state) in state.iter().enumerate() {
        result[slot] = slot_state == 2 && unique_by_id(slot);
    }
    result.into_boxed_slice()
}
