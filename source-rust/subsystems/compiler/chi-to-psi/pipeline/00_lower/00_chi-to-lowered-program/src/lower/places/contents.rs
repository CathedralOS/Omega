// Tracks sparse logical storage observations and emits canonical StorageContent
// and StorageCase snapshot value rows after lowering so exact-place order is
// independent of when a body or callee clause first demands a leaf.
//
// Directory map (`contents/`):
// - `contents.rs`: observation and alias tables, clause/element demand indices, and unit tests.
// - `clause_observations.rs`: clause, call, result, identity, and tested-case observation naming.
// - `default_contents.rs`: default-clause propagation and formal element demand naming.
// - `storage_snapshots.rs`: canonical StorageContent/StorageCase snapshot emission and resolution.
// - `carrier_paths.rs`: structural type-tree queries, carrier path projection, and alias edge collection.

use std::hash::BuildHasher;

use arena::NumericId;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, OperationId, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralPlaceKind, StructuralTypeId,
};
use terminal_check_tables::bindings::{Content, PlaceOrigin, Segment, intern_projection};
use terminal_check_tables::values::{ValueOrigin, ValueRow};
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, MachineTables, MachineValues, ProgramPoint,
};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine, TerminalModule,
};

use super::Lowering;
use crate::lower::index_slots::{IndexSlots, Probe};

pub(in crate::lower) struct Observation {
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    extent: bool, // True when the term observes a collection's extent rather than an element leaf.
    has_fixed_index: bool,
    scalar_type: ScalarType,
}

/// Module-wide flat CSR table of pre-extracted default-clause observations
/// per structural type and structural domain, avoiding repeated `Proposition`
/// cloning, hashing, and AST walks inside `name_default_contents`.
pub(crate) struct DefaultObservationTable {
    dense_types: bool,
    type_obs_offsets: std::sync::Arc<[u32]>,
    type_obs: std::sync::Arc<[Observation]>,
    dense_domains: bool,
    domain_obs_offsets: std::sync::Arc<[u32]>,
    domain_obs_valid: std::sync::Arc<[bool]>,
    domain_obs: std::sync::Arc<[Observation]>,
    domain_carriers: std::sync::Arc<[StructuralTypeId]>,
    domain_closure_ok: std::sync::Arc<[bool]>,
    domain_closure_id_offsets: std::sync::Arc<[u32]>,
    domain_closure_ids: std::sync::Arc<[semantic_vocabulary::StructuralDomainId]>,
    /// Catalogue rows ordered by carrier, then by row.
    domains_by_carrier: Box<[(StructuralTypeId, usize)]>,
}

fn rows_by_carrier(
    domains: &[terminal_psi::StructuralDomainDeclaration],
) -> Box<[(StructuralTypeId, usize)]> {
    let mut rows: Box<[(StructuralTypeId, usize)]> = domains
        .iter()
        .enumerate()
        .map(|(row, domain)| (domain.carrier, row))
        .collect();
    rows.sort_unstable();
    rows
}

impl DefaultObservationTable {
    pub(crate) fn new(
        types: &[StructuralTypeDeclaration],
        type_index: Option<&terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        domains: &[terminal_psi::StructuralDomainDeclaration],
    ) -> Self {
        let dense_types = types
            .iter()
            .enumerate()
            .all(|(slot, decl)| decl.id.get() as usize == slot + 1)
            && terminal_semantics::structural_qualifications::PreparedTypeDefaults::new(types)
                .is_ok();
        let mut type_obs_offsets = Vec::with_capacity(types.len() + 1);
        let mut type_obs: Vec<Observation> = Vec::new();
        if dense_types {
            type_obs_offsets.push(0);
            for decl in types {
                let start = type_obs.len();
                for clause in &decl.requires {
                    for obs in Observation::in_clause(clause) {
                        if !type_obs[start..].iter().any(|existing| {
                            existing.root == obs.root
                                && existing.extent == obs.extent
                                && existing.scalar_type == obs.scalar_type
                                && existing.path == obs.path
                        }) {
                            type_obs.push(obs);
                        }
                    }
                }
                type_obs_offsets
                    .push(u32::try_from(type_obs.len()).expect("default type obs offset overflow"));
            }
        }
        let dense_domains = domains
            .iter()
            .enumerate()
            .all(|(slot, decl)| decl.id.get() as usize == slot + 1);
        let mut domain_obs_offsets = Vec::with_capacity(domains.len() + 1);
        let mut domain_obs_valid = Vec::with_capacity(domains.len());
        let mut domain_obs: Vec<Observation> = Vec::new();
        let mut domain_carriers = Vec::with_capacity(domains.len());
        let mut domain_closure_ok = Vec::with_capacity(domains.len());
        let mut domain_closure_id_offsets = Vec::with_capacity(domains.len() + 1);
        let mut domain_closure_ids: Vec<semantic_vocabulary::StructuralDomainId> = Vec::new();
        if dense_domains {
            domain_obs_offsets.push(0);
            for domain in domains {
                domain_carriers.push(domain.carrier);
                let start = domain_obs.len();
                let valid = if domain.predicate.is_some() || domain.byte_predicate.is_some() {
                    match terminal_semantics::structural_qualifications::default_domain_clause_with_index(
                        types, type_index, domain,
                    ) {
                        Ok(clause) => {
                            for obs in Observation::in_clause(&clause) {
                                if !domain_obs[start..].iter().any(|existing| {
                                    existing.root == obs.root
                                        && existing.extent == obs.extent
                                        && existing.scalar_type == obs.scalar_type
                                        && existing.path == obs.path
                                }) {
                                    domain_obs.push(obs);
                                }
                            }
                            true
                        }
                        Err(_) => false,
                    }
                } else {
                    true
                };
                domain_obs_valid.push(valid);
                domain_obs_offsets.push(
                    u32::try_from(domain_obs.len()).expect("default domain obs offset overflow"),
                );
            }
            domain_closure_id_offsets.push(0);
            let mut closure_buf: Vec<semantic_vocabulary::StructuralDomainId> = Vec::new();
            for domain in domains {
                closure_buf.clear();
                let ok = if let Some(closure) = domain.required_domain_closure(domains) {
                    let mut all_ok = true;
                    for member in closure {
                        if !member.complete_predicate_theory {
                            all_ok = false;
                            break;
                        }
                        if member.predicate.is_some() || member.byte_predicate.is_some() {
                            let member_slot = (member.id.get() - 1) as usize;
                            if !domain_obs_valid.get(member_slot).copied().unwrap_or(false) {
                                all_ok = false;
                                break;
                            }
                            closure_buf.push(member.id);
                        }
                    }
                    if all_ok {
                        if closure_buf.len() > 1 {
                            closure_buf.sort_unstable();
                            closure_buf.dedup();
                        }
                        domain_closure_ids.extend_from_slice(&closure_buf);
                    }
                    all_ok
                } else {
                    false
                };
                domain_closure_ok.push(ok);
                domain_closure_id_offsets.push(
                    u32::try_from(domain_closure_ids.len())
                        .expect("default domain closure offset overflow"),
                );
            }
        }
        Self {
            dense_types,
            type_obs_offsets: type_obs_offsets.into(),
            type_obs: type_obs.into(),
            dense_domains,
            domain_obs_offsets: domain_obs_offsets.into(),
            domain_obs_valid: domain_obs_valid.into(),
            domain_obs: domain_obs.into(),
            domain_carriers: domain_carriers.into(),
            domain_closure_ok: domain_closure_ok.into(),
            domain_closure_id_offsets: domain_closure_id_offsets.into(),
            domain_closure_ids: domain_closure_ids.into(),
            domains_by_carrier: rows_by_carrier(domains),
        }
    }

    /// The domains that decide what `machine`'s places require, in catalogue
    /// order.
    ///
    /// A domain's requirements all share its carrier, so every row for the
    /// carriers of the domains `machine` names answers the same requirement
    /// queries as the whole catalogue. Each query reads every row it is given.
    pub(in crate::lower) fn machine_domains(
        &self,
        domains: &[terminal_psi::StructuralDomainDeclaration],
        machine: &TerminalMachine,
    ) -> Vec<terminal_psi::StructuralDomainDeclaration> {
        let mut carriers: Vec<StructuralTypeId> = Vec::new();
        let mut name =
            |whole: &[semantic_vocabulary::StructuralDomainId],
             projected: &[terminal_psi::StructuralPathQualification]| {
                for domain in whole.iter().chain(projected.iter().map(|row| &row.domain)) {
                    // An undeclared domain stays absent, and its query refuses it.
                    if let Ok(row) = domains.binary_search_by_key(domain, |row| row.id) {
                        carriers.push(domains[row].carrier);
                    }
                }
            };
        for parameter in machine.structural_parameters.iter().chain(
            machine
                .blocks
                .iter()
                .flat_map(|block| &block.structural_parameters),
        ) {
            name(
                &parameter.qualifications,
                &parameter.projected_qualifications,
            );
        }
        if let Some(result) = machine.result.structural() {
            name(&result.qualifications, &result.projected_qualifications);
        }
        for result in machine
            .operations()
            .filter_map(|operation| operation.result.structural())
        {
            name(&result.qualifications, &result.projected_qualifications);
        }
        carriers.sort_unstable();
        carriers.dedup();
        let mut rows = Vec::new();
        for carrier in carriers {
            let start = self
                .domains_by_carrier
                .partition_point(|&(entry, _)| entry < carrier);
            rows.extend(
                self.domains_by_carrier[start..]
                    .iter()
                    .take_while(|&&(entry, _)| entry == carrier)
                    .map(|&(_, row)| row),
            );
        }
        rows.sort_unstable();
        rows.into_iter().map(|row| domains[row].clone()).collect()
    }

    #[inline]
    pub(in crate::lower) fn type_observations(
        &self,
        carrier: StructuralTypeId,
    ) -> Option<&[Observation]> {
        if !self.dense_types {
            return None;
        }
        let slot = usize::try_from(carrier.get() - 1).ok()?;
        let start = *self.type_obs_offsets.get(slot)? as usize;
        let end = *self.type_obs_offsets.get(slot + 1)? as usize;
        Some(&self.type_obs[start..end])
    }

    #[inline]
    pub(in crate::lower) fn is_fast_ready(&self) -> bool {
        self.dense_types && self.dense_domains
    }

    #[inline]
    pub(in crate::lower) fn domain_snapshot_closure_ids(
        &self,
        domain: semantic_vocabulary::StructuralDomainId,
        carrier: StructuralTypeId,
    ) -> Option<&[semantic_vocabulary::StructuralDomainId]> {
        if !self.dense_domains {
            return None;
        }
        let slot = usize::try_from(domain.get() - 1).ok()?;
        if !*self.domain_closure_ok.get(slot)? || *self.domain_carriers.get(slot)? != carrier {
            return None;
        }
        let start = *self.domain_closure_id_offsets.get(slot)? as usize;
        let end = *self.domain_closure_id_offsets.get(slot + 1)? as usize;
        Some(&self.domain_closure_ids[start..end])
    }

    #[inline]
    fn domain_observations(
        &self,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<&[Observation]> {
        if !self.dense_domains {
            return None;
        }
        let slot = usize::try_from(domain.get() - 1).ok()?;
        if !*self.domain_obs_valid.get(slot)? {
            return None;
        }
        let start = *self.domain_obs_offsets.get(slot)? as usize;
        let end = *self.domain_obs_offsets.get(slot + 1)? as usize;
        Some(&self.domain_obs[start..end])
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

// The root is payload. Repeated demands keep the first root and path order
// so exact-place IDs remain deterministic across callers.
type ElementDemand = (StructuralTypeId, PlaceId, Vec<Segment>, ScalarType);

#[derive(Default)]
struct ElementDemands {
    slots: IndexSlots,
    ordered: Vec<ElementDemand>,
}

impl ElementDemands {
    fn hash_key((record, _, segments, scalar_type): &ElementDemand) -> usize {
        arena::BuildIndexHasher.hash_one((record, segments.as_slice(), scalar_type)) as usize
    }

    fn retain(
        &mut self,
        record: StructuralTypeId,
        root: PlaceId,
        segments: Vec<Segment>,
        scalar_type: ScalarType,
    ) {
        let incoming = (record, root, segments, scalar_type);
        let location = self.slots.find(
            &self.ordered,
            || Self::hash_key(&incoming),
            |entry| entry.0 == record && entry.2 == incoming.2 && entry.3 == scalar_type,
        );
        if matches!(location, Probe::Found(_)) {
            return;
        }
        self.ordered.push(incoming);
        self.slots
            .index_append(&self.ordered, location, Self::hash_key);
    }

    fn into_ordered(self) -> Vec<ElementDemand> {
        self.ordered
    }
}

#[derive(Default)]
struct ClauseObservations {
    spans: Vec<(usize, usize)>, // (start, end) slice bounds into `items` per interned clause.
    items: Vec<Observation>,
}

impl ClauseObservations {
    fn get(&self, clause_index: usize) -> &[Observation] {
        let (start, end) = self.spans[clause_index];
        &self.items[start..end]
    }
}

#[derive(Default)]
struct ClauseIndex {
    keys: Vec<(StructuralTypeId, Proposition)>,
    slots: Vec<u32>, // Open-addressed indices into `keys`; EMPTY_SLOT marks an empty bucket.
}

impl ClauseIndex {
    fn hash_key(key: &(StructuralTypeId, Proposition)) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self) {
        let target = if self.slots.is_empty() {
            8
        } else {
            self.slots.len() * 2
        };
        // Rehash only the active machine's keys. A large predecessor can
        // leave spare capacity without making every new machine clear it.
        self.slots.clear();
        self.slots.resize(target, EMPTY_SLOT);
        let mask = target - 1;
        for (index, key) in self.keys.iter().enumerate() {
            let entry_slot = u32::try_from(index).expect("clause index exceeded u32 limit");
            assert!(entry_slot != EMPTY_SLOT, "clause index exceeded u32 limit");
            let mut slot = Self::hash_key(key) & mask;
            while self.slots[slot] != EMPTY_SLOT {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = entry_slot;
        }
    }

    fn intern(
        &mut self,
        carrier: StructuralTypeId,
        clause: Proposition,
        clauses: &mut ClauseObservations,
    ) -> usize {
        if self.slots.is_empty() || (self.keys.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let key = (carrier, clause);
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(&key) & mask;
        loop {
            let entry_slot = self.slots[slot];
            if entry_slot == EMPTY_SLOT {
                let index = clauses.spans.len();
                let next_slot = u32::try_from(index).expect("clause index exceeded u32 limit");
                assert!(next_slot != EMPTY_SLOT, "clause index exceeded u32 limit");
                let start = clauses.items.len();
                clauses.items.extend(Observation::in_clause(&key.1));
                clauses.spans.push((start, clauses.items.len()));
                self.keys.push(key);
                self.slots[slot] = next_slot;
                return index;
            }
            let index = entry_slot as usize;
            if self.keys[index] == key {
                return index;
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn projection(segment: CanonicalStructuralPathSegment) -> Segment {
    match segment {
        CanonicalStructuralPathSegment::Field(field) => Segment::Field(field),
        CanonicalStructuralPathSegment::Case(case) => Segment::Case(case),
        CanonicalStructuralPathSegment::FixedIndex(index) => Segment::FixedIndex(index),
        CanonicalStructuralPathSegment::Referent => Segment::Referent,
    }
}

impl Observation {
    /// Collect every scalar leaf demanded by the declaration. This inventory
    /// needs neither substitutions nor evidence about the current owner.
    fn in_clause(clause: &Proposition) -> Vec<Self> {
        Self::in_call_clause(clause, &[])
    }

    /// The leaves a callee's clause demands at one call. `row.cells[index]`
    /// names a fixed element there when the call passes a literal for
    /// `index`: `literal_scalars` lists each scalar formal that receives one.
    fn in_call_clause(
        clause: &Proposition,
        literal_scalars: &[(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::IntegerValue,
        )],
    ) -> Vec<Self> {
        let mut leaves = Vec::new();
        clause.visit_scalar_terms(|term| match term {
            ScalarTerm::BooleanField { root, path, .. }
            | ScalarTerm::IntegerField { root, path, .. }
            | ScalarTerm::IeeeFloatField { root, path, .. }
            | ScalarTerm::ViewExtent { root, path, .. } => {
                leaves.push(Self {
                    root: *root,
                    has_fixed_index: path.iter().any(|segment| {
                        matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_))
                    }),
                    path: path.clone(),
                    extent: matches!(term, ScalarTerm::ViewExtent { .. }),
                    scalar_type: term.scalar_type(),
                });
            }
            ScalarTerm::StructuralRead {
                root,
                path,
                scalar_type,
                ..
            } => {
                use semantic_vocabulary::{IntegerValue, ScalarReadProjection as Read};
                let mut canonical = Vec::with_capacity(path.len());
                let mut extent = false;
                for (position, step) in path.iter().enumerate() {
                    match step {
                        Read::Static(segment) => canonical.push(*segment),
                        Read::Referent => {
                            canonical.push(CanonicalStructuralPathSegment::Referent);
                        }
                        Read::Index(index) => {
                            let literal = match index.as_ref() {
                                ScalarTerm::Value { id, .. } => literal_scalars
                                    .iter()
                                    .find(|(formal, _)| formal == id)
                                    .map(|(_, value)| *value),
                                index => index.integer_value().map(|(_, value)| value),
                            };
                            let Some(fixed_index) = literal.and_then(|value| match value {
                                IntegerValue::Unsigned(unsigned_value) => {
                                    u64::try_from(unsigned_value).ok()
                                }
                                IntegerValue::Signed(signed_value) => {
                                    u64::try_from(signed_value).ok()
                                }
                            }) else {
                                return;
                            };
                            canonical.push(CanonicalStructuralPathSegment::FixedIndex(fixed_index));
                        }
                        Read::Extent if position + 1 == path.len() => extent = true,
                        Read::Extent | Read::Alignment => return,
                    }
                }
                leaves.push(Self {
                    root: *root,
                    has_fixed_index: canonical.iter().any(|segment| {
                        matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_))
                    }),
                    path: canonical,
                    extent,
                    scalar_type: *scalar_type,
                });
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {}
        });
        leaves
    }
}

mod carrier_paths;
mod clause_observations;
mod default_contents;

/// One workspace per lowering worker. Only spare capacity crosses machines.
#[derive(Default)]
pub(crate) struct MachineScratch {
    pub(in crate::lower) demands: Vec<crate::lower::DemandedPlace>,
    pub(in crate::lower) defaults: default_contents::DefaultScratch,
    pub(in crate::lower) snapshots: storage_snapshots::SnapshotScratch,
}
mod storage_snapshots;

pub(in crate::lower) use carrier_paths::segment_path_to_structural_carrier_into;
use carrier_paths::{
    collect_alias_edges, collect_roots_with_possible_defaults, find_type,
    segment_path_to_structural_carrier, translate_alias_tail,
};
pub(crate) use carrier_paths::{compute_type_tree_has_requires, structural_path_to_segments};
#[cfg(test)]
use storage_snapshots::retain_unique_snapshot_calls;
pub(crate) use storage_snapshots::{append_resolved_storage_contents, interned_place};

struct AliasEdge {
    source_prefix: Vec<Segment>, // Leading segments stripped from source place before rebasing onto target.
    source_type: Option<StructuralTypeId>, // Structural type reached at `(source_root, source_prefix)`.
    target_root: PlaceId,
    target_prefix: Vec<Segment>,
    target_type: Option<StructuralTypeId>, // Structural type reached at `(target_root, target_prefix)`.
}

#[derive(Default)]
struct AliasEdgeTable {
    edge_offsets: Vec<usize>, // CSR prefix sums indexed by `(root.get() - 1)`.
    edges: Vec<AliasEdge>,
}

impl AliasEdgeTable {
    fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    fn edge_range(&self, root: PlaceId) -> std::ops::Range<usize> {
        let slot = (root.get() - 1) as usize;
        if slot + 1 >= self.edge_offsets.len() {
            return 0..0;
        }
        self.edge_offsets[slot]..self.edge_offsets[slot + 1]
    }

    fn edges_for(&self, root: PlaceId) -> &[AliasEdge] {
        let range = self.edge_range(root);
        &self.edges[range]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    fn integer(bits: u16) -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
    }

    #[test]
    fn machine_domains_preserve_transitive_requirements_and_ambiguity() {
        use semantic_vocabulary::{DomainSemanticId, StructuralDomainId};
        let domain = |number, semantic, carrier, requires: Option<u64>| {
            terminal_psi::StructuralDomainDeclaration {
                subject_identity: Default::default(),
                access_policy: None,
                required_memberships: Some(
                    requires
                        .into_iter()
                        .map(|raw| DomainSemanticId::new(raw).unwrap())
                        .collect(),
                ),
                complete_predicate_theory: true,
                predicate: None,
                id: StructuralDomainId::new(number).unwrap(),
                semantic_domain: DomainSemanticId::new(semantic).unwrap(),
                identity: Default::default(),
                carrier: StructuralTypeId::new(carrier).unwrap(),
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
            }
        };
        let mut domains = vec![
            domain(1, 10, 1, Some(20)),
            domain(2, 20, 2, None),
            domain(3, 20, 1, None),
        ];
        let mut machine = crate::references::empty_machine(MachineId::new(1).unwrap());
        machine
            .contract
            .structural_parameters
            .push(terminal_psi::StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: domains[0].carrier,
                access: StructuralAccess::Owned,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: vec![domains[0].id].into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        for ambiguous in [false, true] {
            if ambiguous {
                domains.push(domain(4, 20, 1, None));
            }
            let table = DefaultObservationTable::new(&[], None, &domains);
            let selected = table.machine_domains(&domains, &machine);
            assert_eq!(selected.len(), domains.len() - 1);
            let closure = selected[0].required_domain_closure(&selected);
            assert_eq!(closure.is_none(), ambiguous);
            assert_eq!(closure, domains[0].required_domain_closure(&domains));
        }
    }

    #[test]
    fn snapshot_calls_discard_entire_duplicate_runs_in_place() {
        let call = |number| OperationId::new(number).unwrap();
        let mut calls = vec![
            call(9),
            call(3),
            call(5),
            call(3),
            call(7),
            call(9),
            call(3),
        ];
        let storage = calls.as_ptr();
        retain_unique_snapshot_calls(&mut calls);
        assert_eq!(calls, [call(5), call(7)]);
        assert_eq!(calls.as_ptr(), storage);
        retain_unique_snapshot_calls(&mut calls);
        assert_eq!(calls, [call(5), call(7)]);
    }

    #[test]
    fn a_meaning_equation_names_both_of_its_structural_sources() {
        use numerics::float_projection::FloatProjectionOperation;
        use semantic_vocabulary::{ClauseIdentity, FloatMeaningClauseValue, IeeeFloatFormat};

        let roots = [PlaceId::new(2).unwrap(), PlaceId::new(9).unwrap()];
        let format = IeeeFloatFormat::Binary32;
        let values = roots
            .into_iter()
            .map(|root| FloatMeaningClauseValue::Projection {
                source: ScalarTerm::ieee_float_field_path(root, Vec::new(), format),
                contract: FloatProjectionOperation::Meaning32.contract_identity(),
            })
            .collect();
        let clause = Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(values, 0, 1));
        let found: Vec<_> = Observation::in_clause(&clause)
            .into_iter()
            .map(|field| (field.root, field.extent, field.scalar_type))
            .collect();
        assert_eq!(
            found,
            roots.map(|root| (root, false, ScalarType::IeeeFloat(format)))
        );
    }

    #[test]
    fn repeated_roots_keep_the_first_demand_and_path_order() {
        let record = StructuralTypeId::new(1).unwrap();
        let first_root = PlaceId::new(7).unwrap();
        let other_root = PlaceId::new(2).unwrap();
        let first_path = vec![Segment::FixedIndex(4)];
        let second_path = vec![Segment::FixedIndex(1)];
        let mut demands = ElementDemands::default();
        demands.retain(record, first_root, first_path.clone(), integer(32));
        demands.retain(record, other_root, second_path.clone(), integer(32));
        demands.retain(record, other_root, first_path.clone(), integer(32));
        demands.retain(record, first_root, second_path.clone(), integer(32));
        assert_eq!(
            demands.ordered,
            vec![
                (record, first_root, first_path, integer(32)),
                (record, other_root, second_path, integer(32)),
            ]
        );
    }

    #[test]
    fn repeated_element_requests_do_not_repeat_formal_propagation() {
        let record = StructuralTypeId::new(1).unwrap();
        let mut demands = ElementDemands::default();
        let mut requests = 0;
        for root in 1..=128 {
            for index in [3, 1, 5, 0] {
                requests += 1;
                demands.retain(
                    record,
                    PlaceId::new(root).unwrap(),
                    vec![Segment::Referent, Segment::FixedIndex(index)],
                    integer(32),
                );
            }
        }
        assert_eq!(requests, 512);
        assert_eq!(demands.ordered.len(), 4);
        assert!(
            demands
                .ordered
                .iter()
                .all(|(_, root, _, _)| *root == PlaceId::new(1).unwrap())
        );
        eprintln!(
            "element demands: {requests} requests, {} propagation paths",
            demands.ordered.len()
        );
    }

    #[test]
    fn distinct_carriers_and_conflicting_scalar_types_remain_separate() {
        let record = StructuralTypeId::new(1).unwrap();
        let other_record = StructuralTypeId::new(2).unwrap();
        let root = PlaceId::new(1).unwrap();
        let other_root = PlaceId::new(2).unwrap();
        let path = vec![Segment::FixedIndex(4)];
        let mut demands = ElementDemands::default();
        demands.retain(record, root, path.clone(), integer(32));
        demands.retain(record, other_root, path.clone(), integer(64));
        demands.retain(other_record, other_root, path.clone(), integer(32));
        assert_eq!(
            demands.ordered,
            vec![
                (record, root, path.clone(), integer(32)),
                (record, other_root, path.clone(), integer(64)),
                (other_record, other_root, path, integer(32)),
            ]
        );
    }

    #[test]
    fn element_demands_spill_to_open_table_preserving_order_and_first_root() {
        let record = StructuralTypeId::new(1).unwrap();
        let mut demands = ElementDemands::default();
        for element_index in (0u64..80u64).rev() {
            let root = PlaceId::new(element_index + 1).unwrap();
            demands.retain(
                record,
                root,
                vec![Segment::Referent, Segment::FixedIndex(element_index)],
                integer(32),
            );
        }
        assert!(!demands.slots.is_empty());
        assert_eq!(demands.ordered.len(), 80);

        // Re-requesting existing paths with different roots keeps the first root and count.
        for element_index in 0u64..80u64 {
            demands.retain(
                record,
                PlaceId::new(500 + element_index).unwrap(),
                vec![Segment::Referent, Segment::FixedIndex(element_index)],
                integer(32),
            );
        }
        assert_eq!(demands.ordered.len(), 80);
        // Insertion order is strictly preserved (descending 79..=0) with original roots.
        for (position, (stored_record, stored_root, stored_segments, stored_scalar)) in
            demands.into_ordered().into_iter().enumerate()
        {
            let expected_index = 79u64 - position as u64;
            assert_eq!(stored_record, record);
            assert_eq!(stored_root, PlaceId::new(expected_index + 1).unwrap());
            assert_eq!(
                stored_segments,
                vec![Segment::Referent, Segment::FixedIndex(expected_index)]
            );
            assert_eq!(stored_scalar, integer(32));
        }
    }

    #[test]
    fn default_observation_table_precomputes_sorted_domain_closures_and_fails_closed() {
        use semantic_vocabulary::{DomainSemanticId, StructuralDomainId};
        use terminal_psi::{
            StructuralDomainDeclaration, StructuralDomainPredicate, StructuralMultiplicity,
            StructuralRecordStorage, TerminalIdentityIndex,
        };

        let carrier_a = StructuralTypeId::new(1).unwrap();
        let carrier_b = StructuralTypeId::new(2).unwrap();
        let make_record = |id: StructuralTypeId| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex::default(),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let types = [make_record(carrier_a), make_record(carrier_b)];
        let make_domain =
            |raw_id: u64,
             carrier: StructuralTypeId,
             required_memberships: Vec<u64>,
             complete_predicate_theory: bool,
             with_predicate: bool| StructuralDomainDeclaration {
                required_memberships: Some(
                    required_memberships
                        .into_iter()
                        .map(|raw| DomainSemanticId::new(raw).unwrap())
                        .collect(),
                ),
                complete_predicate_theory,
                predicate: with_predicate.then_some(StructuralDomainPredicate {
                    subject: PlaceId::new(1).unwrap(),
                    proposition: Proposition::Truth,
                }),
                id: StructuralDomainId::new(raw_id).unwrap(),
                semantic_domain: DomainSemanticId::new(raw_id).unwrap(),
                identity: TerminalIdentityIndex(raw_id as u32),
                carrier,
                subject_identity: TerminalIdentityIndex::default(),
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            };
        // Domain 1: parent predicate on carrier_a.
        // Domain 2: child predicate on carrier_a requiring domain 1.
        // Domain 3: incomplete theory on carrier_a (must fail closed to `None`).
        let domains = [
            make_domain(1, carrier_a, vec![], true, true),
            make_domain(2, carrier_a, vec![1], true, true),
            make_domain(3, carrier_a, vec![1], false, true),
        ];
        let table = DefaultObservationTable::new(&types, None, &domains);
        assert!(table.is_fast_ready());
        // Positive: transitive closure for domain 2 returns ascending [1, 2].
        assert_eq!(
            table.domain_snapshot_closure_ids(StructuralDomainId::new(2).unwrap(), carrier_a),
            Some(
                [
                    StructuralDomainId::new(1).unwrap(),
                    StructuralDomainId::new(2).unwrap(),
                ]
                .as_slice()
            )
        );
        // Negative 1: wrong carrier fails closed to `None` so caller falls back.
        assert_eq!(
            table.domain_snapshot_closure_ids(StructuralDomainId::new(2).unwrap(), carrier_b),
            None
        );
        // Negative 2: incomplete predicate theory fails closed to `None`.
        assert_eq!(
            table.domain_snapshot_closure_ids(StructuralDomainId::new(3).unwrap(), carrier_a),
            None
        );
    }

    #[test]
    fn translate_alias_tail_remaps_nominal_package_field_ids_and_fails_closed() {
        use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
        use terminal_psi::{
            BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex,
        };

        let type_id = |raw| StructuralTypeId::new(raw).unwrap();
        let field_id = |raw| StructuralFieldId::new(raw).unwrap();
        let ident = TerminalIdentityIndex;
        let addr_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let field = |id, identity, decl_id, relevance, field_type| StructuralFieldDeclaration {
            id: field_id(id),
            identity: ident(identity),
            declaration_identity: ident(decl_id),
            relevance,
            field_type,
            inline_carrier: None,
            storage: None,
        };
        let record = |id, identity, decl_id, fields| StructuralTypeDeclaration {
            declaration_identity: ident(decl_id),
            quotient_carrier: None,
            id: type_id(id),
            identity: ident(identity),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };

        let types = vec![
            record(
                1,
                10,
                100,
                vec![field(
                    2,
                    20,
                    200,
                    BindingRelevance::Erased,
                    StructuralFieldType::Erased {
                        type_identity: ident(30),
                        scalar: Some(addr_scalar),
                    },
                )],
            ),
            record(
                2,
                11,
                101,
                vec![
                    field(
                        1,
                        21,
                        201,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(addr_scalar),
                    ),
                    field(
                        3,
                        22,
                        202,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Structural(type_id(1)),
                    ),
                ],
            ),
            record(
                3,
                12,
                100,
                vec![field(
                    5,
                    20,
                    200,
                    BindingRelevance::Erased,
                    StructuralFieldType::Erased {
                        type_identity: ident(30),
                        scalar: Some(addr_scalar),
                    },
                )],
            ),
            record(
                4,
                13,
                101,
                vec![
                    field(
                        4,
                        21,
                        201,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(addr_scalar),
                    ),
                    field(
                        6,
                        22,
                        202,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Structural(type_id(3)),
                    ),
                ],
            ),
            record(5, 14, 102, Vec::new()),
        ];

        let mut translated = Vec::new();
        assert!(translate_alias_tail(
            &types,
            type_id(4),
            type_id(2),
            &[Segment::Field(field_id(6)), Segment::Field(field_id(5))],
            &mut translated,
        ));
        assert_eq!(
            translated,
            vec![Segment::Field(field_id(3)), Segment::Field(field_id(2))]
        );

        assert!(translate_alias_tail(
            &types,
            type_id(4),
            type_id(2),
            &[Segment::Field(field_id(4))],
            &mut translated,
        ));
        assert_eq!(translated, vec![Segment::Field(field_id(1))]);

        // Fail-closed negative twin: mismatched target shape refuses to emit foreign field IDs.
        assert!(!translate_alias_tail(
            &types,
            type_id(4),
            type_id(5),
            &[Segment::Field(field_id(6)), Segment::Field(field_id(5))],
            &mut translated,
        ));
    }
}
