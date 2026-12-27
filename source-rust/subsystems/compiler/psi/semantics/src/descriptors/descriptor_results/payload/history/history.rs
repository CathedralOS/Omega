// Cut-indexed payload membership history, copy-on-write contract snapshots, and
// incremental reuse across queries on one machine.
//
// We track per-place `PayloadMembershipContract` values, scalar observations,
// and shared scalar premises (`PremiseTable` / `SharedPremise`) across control
// flow up to a requested cut (`BeforeOperation`,
// `BeforeOperationWithDeclaredBytes`, or `NormalCompletion`).
// `PayloadMembershipHistory` caches the backward reachability slice, interned
// premises, and prior-cut `State` snapshots so later queries on the same
// immutable source graph and `DescriptorSlotKind` resume from the previous
// frontier in `contract_at_cut.rs`. Copy-on-write `Arc<PayloadMembershipContract>`
// rows in `PayloadContracts` keep untouched places shared across blocks and
// detach only modified rows during publication, retirement (`retirement.rs`),
// or meet.
//
// Scope boundary: a `PayloadMembershipHistory` is bound to one immutable source
// graph and one `DescriptorSlotKind` inventory (`require_analysis_context` fails
// closed if either changes). Entry-time scalar snapshots are collected lazily in
// `entry_snapshots.rs` only when `scalar_snapshot_in` is called.
//
// Provenance: unit tests live in `history/tests.rs` and `premise_table/tests.rs`.

pub(crate) mod entry_snapshots;
pub(crate) mod premise_table;

use premise_table::{PremiseTable, SharedPremise};

use super::PayloadScalarObservation;
use super::contents::payload_memberships_indexed;
use super::payload_predicates;
use super::payload_predicates::observation_type_indexed;
use super::payload_reachability;
use super::payload_reachability::incoming_flow;
use super::*;
use crate::qualification_path_carrier;
use std::borrow::Borrow;
use std::collections::VecDeque;
use std::sync::Arc;

#[derive(Clone, Default)]
struct PayloadContracts {
    entries: FlatIdMap<PlaceId, Arc<PayloadMembershipContract>>,
    has_observations: bool,
    has_closable_carrier: bool,
    has_unsorted_qualifications: bool,
    has_contract_scalar_requirements: bool,
}

impl PartialEq for PayloadContracts {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl Eq for PayloadContracts {}

#[inline]
pub(super) fn contract_has_unsorted_qualifications(contract: &PayloadMembershipContract) -> bool {
    contract
        .qualifications
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
}

#[inline]
fn contract_has_closable_carrier(
    closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    contract: &PayloadMembershipContract,
) -> bool {
    !closable_domains.is_empty()
        && closable_domains
            .binary_search_by_key(&contract.carrier, |&(carrier, _)| carrier)
            .is_ok()
}

impl PayloadContracts {
    fn len(&self) -> usize {
        self.entries.len()
    }
    fn get(&self, root: &PlaceId) -> Option<&PayloadMembershipContract> {
        self.entries.get(root).map(Arc::as_ref)
    }
    #[cfg(test)]
    fn get_mut(&mut self, root: &PlaceId) -> Option<&mut PayloadMembershipContract> {
        self.has_observations = true;
        self.has_closable_carrier = true;
        self.has_unsorted_qualifications = true;
        self.has_contract_scalar_requirements = true;
        self.entries.get_mut(root).map(Arc::make_mut)
    }
    fn modify(
        &mut self,
        root: &PlaceId,
        sets_observations: bool,
        may_unsort_quals: bool,
        sets_scalar_reqs: bool,
    ) -> Option<&mut PayloadMembershipContract> {
        self.has_observations |= sets_observations;
        self.has_unsorted_qualifications |= may_unsort_quals;
        self.has_contract_scalar_requirements |= sets_scalar_reqs;
        self.entries.get_mut(root).map(Arc::make_mut)
    }
    #[cfg(test)]
    fn insert(&mut self, root: PlaceId, contract: PayloadMembershipContract) {
        self.has_observations |= !contract.scalar_observations.is_empty();
        self.has_closable_carrier = true;
        self.has_unsorted_qualifications |= contract_has_unsorted_qualifications(&contract);
        self.has_contract_scalar_requirements |= !contract.scalar_requirements.is_empty();
        self.entries.insert(root, Arc::new(contract));
    }
    fn insert_with_closable(
        &mut self,
        root: PlaceId,
        contract: PayloadMembershipContract,
        closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    ) {
        self.has_observations |= !contract.scalar_observations.is_empty();
        self.has_closable_carrier |= contract_has_closable_carrier(closable_domains, &contract);
        self.has_unsorted_qualifications |= contract_has_unsorted_qualifications(&contract);
        self.has_contract_scalar_requirements |= !contract.scalar_requirements.is_empty();
        self.entries.insert(root, Arc::new(contract));
    }
    fn remove(&mut self, root: &PlaceId) -> Option<Arc<PayloadMembershipContract>> {
        self.entries.remove(root)
    }
    fn values_mut_for_requirements(
        &mut self,
    ) -> impl Iterator<Item = &mut Arc<PayloadMembershipContract>> {
        self.has_contract_scalar_requirements = true;
        self.entries.values_mut()
    }
    fn entries_mut(&mut self) -> impl Iterator<Item = &mut Arc<PayloadMembershipContract>> {
        self.entries.values_mut()
    }
}

#[cfg(test)]
impl<const N: usize> From<[(PlaceId, PayloadMembershipContract); N]> for PayloadContracts {
    fn from(rows: [(PlaceId, PayloadMembershipContract); N]) -> Self {
        let mut contracts = Self::default();
        for (root, contract) in rows {
            contracts.insert(root, contract);
        }
        contracts
    }
}

#[cfg(test)]
impl std::ops::Index<&PlaceId> for PayloadContracts {
    type Output = PayloadMembershipContract;
    fn index(&self, root: &PlaceId) -> &Self::Output {
        self.get(root).unwrap()
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct State {
    values: Arc<PayloadContracts>, // Copy-on-write per-place payload contracts active at this cut.
    scalar_requirements: Arc<Vec<SharedPremise>>, // Sorted, deduplicated ambient scalar premises proved along all paths here.
    shared_requirements: Arc<Vec<SharedPremise>>, // Subset of `scalar_requirements` already factored out of per-place contracts by `publish_requirements()`.
}

#[inline]
fn scalar_observations_self_idempotent(observations: &[PayloadScalarObservation]) -> bool {
    match observations {
        [] => true,
        [only] => only.value.is_some() || only.entry.is_some(),
        many => {
            many.iter()
                .all(|row| row.value.is_some() || row.entry.is_some())
                && many.iter().enumerate().all(|(index, row)| {
                    many[index + 1..].iter().all(|other| other.path != row.path)
                })
        }
    }
}

impl State {
    #[inline]
    fn values_mut(&mut self) -> &mut PayloadContracts {
        Arc::make_mut(&mut self.values)
    }

    fn publish_requirements(&mut self) {
        if self.scalar_requirements.is_empty() {
            self.shared_requirements = self.scalar_requirements.clone();
            return;
        }
        if Arc::ptr_eq(&self.scalar_requirements, &self.shared_requirements)
            && !self.values.has_contract_scalar_requirements
        {
            return;
        }
        let needs_update = self.values.has_contract_scalar_requirements
            && self.values.entries.values().any(|contract| {
                !contract.scalar_requirements.is_empty()
                    && contract.scalar_requirements.iter().any(|premise| {
                        self.scalar_requirements
                            .binary_search_by(|candidate| candidate.as_ref().cmp(premise))
                            .is_ok()
                    })
            });
        if needs_update {
            let shared_ambient = self.scalar_requirements.clone();
            let values = Arc::make_mut(&mut self.values);
            let mut any_scalar_requirements = false;
            for contract in values.entries_mut() {
                if contract.scalar_requirements.is_empty()
                    || !contract.scalar_requirements.iter().any(|premise| {
                        shared_ambient
                            .binary_search_by(|candidate| candidate.as_ref().cmp(premise))
                            .is_ok()
                    })
                {
                    any_scalar_requirements |= !contract.scalar_requirements.is_empty();
                    continue;
                }
                let contract = Arc::make_mut(contract);
                let mut common = shared_ambient
                    .iter()
                    .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
                    .peekable();
                contract.scalar_requirements.retain(|premise| {
                    while common.peek().is_some_and(|candidate| *candidate < premise) {
                        common.next();
                    }
                    !common.peek().is_some_and(|candidate| *candidate == premise)
                });
                any_scalar_requirements |= !contract.scalar_requirements.is_empty();
            }
            values.has_contract_scalar_requirements = any_scalar_requirements;
        }
        self.shared_requirements = self.scalar_requirements.clone();
    }

    fn contract(
        &self,
        root: PlaceId,
        predicate: Option<&semantic_vocabulary::Proposition>,
    ) -> Option<PayloadMembershipContract> {
        let mut contract = self.values.get(&root)?.clone();
        extend_canonical_premises(&mut contract.scalar_requirements, &self.shared_requirements);
        if let Some(predicate) = predicate
            && !contract.scalar_requirements.contains(predicate)
        {
            contract.scalar_requirements.push(predicate.clone());
        }
        Some(contract)
    }

    fn meet(&mut self, arrival: State) -> bool {
        let same_values_ptr = Arc::ptr_eq(&self.values, &arrival.values);
        let values_self_idempotent = || {
            !self.values.has_observations
                || self.values.entries.values().all(|contract| {
                    scalar_observations_self_idempotent(&contract.scalar_observations)
                })
        };
        if Arc::ptr_eq(&self.scalar_requirements, &arrival.scalar_requirements)
            && Arc::ptr_eq(&self.shared_requirements, &arrival.shared_requirements)
            && (same_values_ptr && values_self_idempotent()
                || (self.values.entries.len() == arrival.values.entries.len()
                    && self
                        .values
                        .entries
                        .iter()
                        .zip(arrival.values.entries.iter())
                        .all(
                            |((left_place, left_contract), (right_place, right_contract))| {
                                left_place == right_place
                                    && Arc::ptr_eq(left_contract, right_contract)
                                    && scalar_observations_self_idempotent(
                                        &left_contract.scalar_observations,
                                    )
                            },
                        )))
        {
            return false;
        }
        let previous_shared = std::mem::take(&mut self.shared_requirements);
        let same_shared = Arc::ptr_eq(&previous_shared, &arrival.shared_requirements)
            || (previous_shared.is_empty() && arrival.shared_requirements.is_empty());
        let mut shared = previous_shared.clone();
        if !same_shared {
            retain_common_snapshot(&mut shared, &arrival.shared_requirements);
        }
        let mut changed =
            retain_common_snapshot(&mut self.scalar_requirements, &arrival.scalar_requirements);
        let values_unchanged = self.values.entries.is_empty()
            || (same_shared && same_values_ptr && values_self_idempotent())
            || (same_shared
                && self.values.entries.len() == arrival.values.entries.len()
                && self
                    .values
                    .entries
                    .iter()
                    .zip(arrival.values.entries.iter())
                    .all(
                        |((left_place, left_contract), (right_place, right_contract))| {
                            left_place == right_place
                                && Arc::ptr_eq(left_contract, right_contract)
                                && scalar_observations_self_idempotent(
                                    &left_contract.scalar_observations,
                                )
                        },
                    ));
        if values_unchanged {
            self.shared_requirements = shared;
            return changed;
        }
        let previous_values = self.values.len();
        let mut added_contract_scalar_requirements = false;
        let values = Arc::make_mut(&mut self.values);
        values.entries.retain(|place, contract| {
            let Some(incoming) = arrival.values.entries.get(place) else {
                return false;
            };
            if contract.carrier != incoming.carrier {
                return false;
            }
            if Arc::ptr_eq(contract, incoming)
                && same_shared
                && scalar_observations_self_idempotent(&contract.scalar_observations)
            {
                return true;
            }
            let contract = Arc::make_mut(contract);
            let previous_premises = contract.scalar_requirements.len() + previous_shared.len();
            retain_captured_premises(
                &mut contract.scalar_requirements,
                &incoming.scalar_requirements,
                &arrival.shared_requirements,
            );
            if !previous_shared.is_empty() && !incoming.scalar_requirements.is_empty() {
                let mut incoming_premises = incoming.scalar_requirements.clone();
                retain_common_premises(&mut incoming_premises, &previous_shared);
                extend_canonical_premises(&mut contract.scalar_requirements, &incoming_premises);
                if !contract.scalar_requirements.is_empty() {
                    added_contract_scalar_requirements = true;
                }
            }
            changed |= contract.scalar_requirements.len() + shared.len() != previous_premises;
            let previous_counts = (
                contract.qualifications.len(),
                contract.projected_qualifications.len(),
            );
            changed |= PayloadScalarObservation::intersect(
                &mut contract.scalar_observations,
                &incoming.scalar_observations,
            );
            if !contract.qualifications.is_empty() {
                retain_common_memberships(&mut contract.qualifications, &incoming.qualifications);
            }
            if !contract.projected_qualifications.is_empty() {
                retain_common_memberships(
                    &mut contract.projected_qualifications,
                    &incoming.projected_qualifications,
                );
            }
            changed |= previous_counts
                != (
                    contract.qualifications.len(),
                    contract.projected_qualifications.len(),
                );
            true
        });
        values.has_contract_scalar_requirements |= added_contract_scalar_requirements;
        self.shared_requirements = shared;
        changed || self.values.len() != previous_values
    }
}

pub(super) enum SnapshotMap {
    Dense(Box<[Option<State>]>),
    Sparse(FlatIdMap<DescriptorPosition, State>),
}

impl SnapshotMap {
    pub(super) fn get(
        &self,
        incoming: Option<&payload_reachability::IncomingFlow>,
        position: DescriptorPosition,
    ) -> Option<&State> {
        match self {
            Self::Dense(entries) => {
                let node_idx = incoming?.index(position)?;
                entries.get(node_idx)?.as_ref()
            }
            Self::Sparse(map) => map.get(&position),
        }
    }

    pub(super) fn insert_or_meet(
        &mut self,
        incoming: Option<&payload_reachability::IncomingFlow>,
        position: DescriptorPosition,
        arrival: State,
    ) -> bool {
        match self {
            Self::Dense(entries) => {
                let Some(node_idx) = incoming.and_then(|inc| inc.index(position)) else {
                    return false;
                };
                if let Some(existing) = entries[node_idx].as_mut() {
                    existing.meet(arrival)
                } else {
                    entries[node_idx] = Some(arrival);
                    true
                }
            }
            Self::Sparse(map) => {
                if let Some(existing) = map.get_mut(&position) {
                    existing.meet(arrival)
                } else {
                    map.insert(position, arrival);
                    true
                }
            }
        }
    }
}

struct HistorySnapshots {
    relevant: payload_reachability::Reachability,
    snapshots: SnapshotMap,
}

#[derive(Default)]
struct PayloadDataflow {
    // Immutable declaration classification shared by this history's cuts.
    content_independent: Option<Vec<semantic_vocabulary::StructuralDomainId>>,
    source_contracts: FlatIdMap<PlaceId, Option<PayloadMembershipContract>>, // Cached source(place) lookups for this immutable history.
    storage_writes: FlatIdMap<DescriptorPosition, Option<Box<[DescriptorLocation]>>>, // Cached call storage writes reused across cuts.
    premises: PremiseTable, // Interned propositions shared across cuts so rank-based ordering stays consistent.
    prior_cut: Option<HistorySnapshots>, // Converged snapshots from the previous query; reused when the next cut extends its frontier.
    whole_machine_snapshots: Option<SnapshotMap>, // Cached forward fixed-point for whole-machine queries.
    whole_machine_attempted: bool, // Attempt whole-machine solve at most once per history epoch.
    prefer_whole_machine: bool,    // Skip discarded sliced solve when >= 2 transfer queries exist.
    query_positions: Vec<DescriptorPosition>, // Exact positions queried during this history epoch for union reachability.
    inventory: Option<DescriptorSlotKind>, // Locked on the first query so mixed slot inventories fail closed.
}

enum PayloadSources<'input> {
    Terminal {
        machine: &'input TerminalMachine,
        canonical_ids: bool,
    },
    Current {
        identity: MachineId,
        parameters: &'input [terminal_psi::StructuralParameterDeclaration],
        contracts: &'input [(PlaceId, PayloadMembershipContract)],
    },
}
impl PayloadSources<'_> {
    fn identity(&self) -> MachineId {
        match self {
            Self::Terminal { machine, .. } => machine.id,
            Self::Current { identity, .. } => *identity,
        }
    }
    fn parameters(&self) -> &[terminal_psi::StructuralParameterDeclaration] {
        match self {
            Self::Terminal { machine, .. } => &machine.structural_parameters,
            Self::Current { parameters, .. } => parameters,
        }
    }
    fn contract(&self, root: PlaceId) -> Option<PayloadMembershipContract> {
        match self {
            Self::Terminal {
                machine,
                canonical_ids: true,
            } => super::terminal_payload_contract_canonical(machine, root),
            Self::Terminal {
                machine,
                canonical_ids: false,
            } => super::terminal_payload_contract(machine, root),
            Self::Current { contracts, .. } => {
                let mut rows = contracts.iter().filter(|(place, _)| *place == root);
                let (_, contract) = rows.next()?;
                rows.next().is_none().then(|| contract.clone())
            }
        }
    }
}

pub struct PayloadMembershipHistory<'input> {
    types: &'input [StructuralTypeDeclaration],
    domains: &'input [terminal_psi::StructuralDomainDeclaration],
    type_index:
        Option<&'input crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'input>>,
    domain_index: Option<crate::module_analyses::StructuralDomainIndex<'input>>,
    owned_type_index: Option<crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'input>>,
    closable_domains: Option<Box<[(semantic_vocabulary::StructuralTypeId, usize)]>>,
    graph: crate::module_analyses::DescriptorRowView<'input>,
    descriptor: Option<&'input DescriptorMachine>,
    sources: PayloadSources<'input>,
    incoming: Option<Option<payload_reachability::IncomingFlow>>,
    analysis: Option<DescriptorAnalysis<'input>>,
    dataflow: PayloadDataflow,
    entry_snapshots: Option<Vec<(PlaceId, Vec<PayloadScalarObservation>)>>,
}
impl<'input> PayloadMembershipHistory<'input> {
    fn require_analysis_context(
        &mut self,
        analysis: &DescriptorAnalysis<'_>,
    ) -> Result<(), &'static str> {
        if !analysis.uses_source_graph(self.types, self.graph) {
            return Err("payload history analysis belongs to another immutable source graph");
        }
        match self.dataflow.inventory {
            Some(inventory) if inventory != analysis.slot_kind() => {
                Err("payload history analysis changed its descriptor inventory")
            }
            Some(_) => Ok(()),
            None => {
                self.dataflow.inventory = Some(analysis.slot_kind());
                Ok(())
            }
        }
    }

    pub fn set_prefer_whole_machine(&mut self, prefer: bool) {
        self.dataflow.prefer_whole_machine = prefer;
    }

    pub fn set_query_positions(&mut self, positions: Vec<DescriptorPosition>) {
        self.dataflow.query_positions = positions;
    }

    pub fn new(
        types: &'input [StructuralTypeDeclaration],
        domains: &'input [terminal_psi::StructuralDomainDeclaration],
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        machine: &'input TerminalMachine,
    ) -> Self {
        Self::new_with_canonical(types, domains, graph, machine, false)
    }

    pub fn new_with_canonical(
        types: &'input [StructuralTypeDeclaration],
        domains: &'input [terminal_psi::StructuralDomainDeclaration],
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        machine: &'input TerminalMachine,
        canonical_ids: bool,
    ) -> Self {
        let graph = graph.into();
        Self {
            types,
            domains,
            type_index: None,
            domain_index: None,
            owned_type_index: None,
            closable_domains: None,
            graph,
            descriptor: graph.find(machine.id),
            sources: PayloadSources::Terminal {
                machine,
                canonical_ids,
            },
            incoming: None,
            analysis: None,
            dataflow: PayloadDataflow::default(),
            entry_snapshots: None,
        }
    }

    pub fn new_with_index(
        types: &'input [StructuralTypeDeclaration],
        domains: &'input [terminal_psi::StructuralDomainDeclaration],
        type_index: &'input crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'input>,
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        machine: &'input TerminalMachine,
        canonical_ids: bool,
    ) -> Self {
        let graph = graph.into();
        Self {
            types,
            domains,
            type_index: Some(type_index),
            domain_index: None,
            owned_type_index: None,
            closable_domains: None,
            graph,
            descriptor: graph.find(machine.id),
            sources: PayloadSources::Terminal {
                machine,
                canonical_ids,
            },
            incoming: None,
            analysis: None,
            dataflow: PayloadDataflow::default(),
            entry_snapshots: None,
        }
    }

    pub fn new_with_analyses<'module>(
        analyses: &'input crate::ModuleAnalyses<'module>,
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        machine: &'input TerminalMachine,
        canonical_ids: bool,
    ) -> Self {
        let graph = graph.into();
        Self {
            types: &analyses.module().types.structural_types,
            domains: &analyses.module().types.structural_domains,
            type_index: Some(analyses.types()),
            domain_index: Some(analyses.domain_index()),
            owned_type_index: None,
            closable_domains: None,
            graph,
            descriptor: graph.find(machine.id),
            sources: PayloadSources::Terminal {
                machine,
                canonical_ids,
            },
            incoming: None,
            analysis: None,
            dataflow: PayloadDataflow::default(),
            entry_snapshots: None,
        }
    }

    pub(crate) fn for_current_contracts(
        types: &'input [StructuralTypeDeclaration],
        domains: &'input [terminal_psi::StructuralDomainDeclaration],
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        identity: MachineId,
        parameters: &'input [terminal_psi::StructuralParameterDeclaration],
        contracts: &'input [(PlaceId, PayloadMembershipContract)],
    ) -> Result<Self, &'static str> {
        let graph = graph.into();
        let current = graph
            .find(identity)
            .ok_or("current payload machine is absent")?;
        for (index, (root, contract)) in contracts.iter().enumerate() {
            if current.place_types.get(root) != Some(&contract.carrier)
                || contracts[..index]
                    .iter()
                    .any(|(previous, _)| previous == root)
            {
                return Err("current payload declaration disagrees with its exact graph carrier");
            }
        }
        Ok(Self {
            types,
            domains,
            type_index: None,
            domain_index: None,
            owned_type_index: None,
            closable_domains: None,
            graph,
            descriptor: Some(current),
            incoming: None,
            analysis: None,
            sources: PayloadSources::Current {
                identity,
                parameters,
                contracts,
            },
            dataflow: PayloadDataflow::default(),
            entry_snapshots: None,
        })
    }

    /// Read memberships proved at the observation. In particular, a
    /// write can invalidate the bytes required by a declared default
    /// while an exclusive loan still owes its restoration.
    pub(crate) fn current_selected_payload_facts_in(
        &mut self,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<PayloadMembershipContract, &'static str> {
        self.selected_payload_at(
            None,
            analysis,
            position,
            root,
            path,
            PayloadMembershipCut::BeforeOperation,
        )
    }

    pub(crate) fn selected_payload_before_indexed(
        &mut self,
        type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<PayloadMembershipContract, &'static str> {
        self.selected_payload_at(
            Some(type_index),
            analysis,
            position,
            root,
            path,
            PayloadMembershipCut::BeforeOperationWithDeclaredBytes,
        )
    }

    fn selected_payload_at(
        &mut self,
        type_index: Option<&crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[StructuralPathSegment],
        cut: PayloadMembershipCut,
    ) -> Result<PayloadMembershipContract, &'static str> {
        self.require_analysis_context(analysis)?;
        let identity = self.sources.identity();
        let sources = &self.sources;
        let dataflow = &mut self.dataflow;
        let root_contract = if let Some(existing) = dataflow.source_contracts.get(&root) {
            existing.clone()
        } else {
            let computed = sources.contract(root);
            dataflow.source_contracts.insert(root, computed.clone());
            computed
        }
        .ok_or("selected payload root is absent")?;
        let owned_type_index = &mut self.owned_type_index;
        let resolved_type_index = match type_index {
            Some(index) => index,
            None => self.type_index.unwrap_or_else(|| {
                owned_type_index.get_or_insert_with(|| {
                    crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(self.types)
                })
            }),
        };
        let domain_index = self.domain_index;
        let owned_closable = &mut self.closable_domains;
        let closable_domains = match domain_index {
            Some(index) => index.closable_by_carrier(),
            None => &**owned_closable
                .get_or_insert_with(|| payload_predicates::closable_domains_index(self.domains)),
        };
        let query = descriptor_contents_query_indexed(
            resolved_type_index,
            root,
            root_contract.carrier,
            path,
            None,
        )
        .ok_or("selected payload path has no typed coordinate")?;
        let targets = analysis
            .payload_targets(identity, position, &query)
            .ok_or("selected payload backing is unresolved")?;
        let descriptor = self.descriptor;
        let incoming = self
            .incoming
            .get_or_insert_with(|| descriptor.and_then(|machine| incoming_flow(&machine.flow)))
            .as_ref();
        let mut failure = None;
        let entry_snapshots = self.entry_snapshots.as_deref().unwrap_or(&[]);
        let source = |place| sources.contract(place);
        let contract = super::contents::payload_memberships_with_domain_index(
            resolved_type_index,
            self.domains,
            domain_index.as_ref(),
            closable_domains,
            targets,
            |place| {
                payload_contract_at_cut(
                    resolved_type_index,
                    self.domains,
                    domain_index.as_ref(),
                    closable_domains,
                    descriptor,
                    incoming,
                    analysis,
                    PayloadCutQuery {
                        position,
                        root: place,
                        cut,
                    },
                    &source,
                    entry_snapshots,
                    dataflow,
                )
                .map_err(|reason| failure = Some(reason))
                .ok()
            },
        );
        contract.ok_or(failure.unwrap_or("selected payload memberships are unresolved"))
    }

    pub(crate) fn current_payload_contract_in(
        &mut self,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
    ) -> Result<PayloadMembershipContract, &'static str> {
        self.require_analysis_context(analysis)?;
        let sources = &self.sources;
        let owned_type_index = &mut self.owned_type_index;
        let resolved_type_index = self.type_index.unwrap_or_else(|| {
            owned_type_index.get_or_insert_with(|| {
                crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(self.types)
            })
        });
        let domain_index = self.domain_index;
        let owned_closable = &mut self.closable_domains;
        let closable_domains = match domain_index {
            Some(index) => index.closable_by_carrier(),
            None => &**owned_closable
                .get_or_insert_with(|| payload_predicates::closable_domains_index(self.domains)),
        };
        let descriptor = self.descriptor;
        let incoming = self
            .incoming
            .get_or_insert_with(|| descriptor.and_then(|machine| incoming_flow(&machine.flow)))
            .as_ref();
        payload_contract_at_cut(
            resolved_type_index,
            self.domains,
            domain_index.as_ref(),
            closable_domains,
            descriptor,
            incoming,
            analysis,
            PayloadCutQuery {
                position,
                root,
                cut: PayloadMembershipCut::BeforeOperationWithDeclaredBytes,
            },
            &|place| sources.contract(place),
            self.entry_snapshots.as_deref().unwrap_or(&[]),
            &mut self.dataflow,
        )
    }
    pub(crate) fn scalar_snapshot(
        &mut self,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
    ) -> Result<PayloadScalarObservation, &'static str> {
        let mut analysis = self
            .analysis
            .take()
            .unwrap_or_else(|| DescriptorAnalysis::new(self.types, self.graph));
        let result = self.scalar_snapshot_in(&mut analysis, position, root, path);
        self.analysis = Some(analysis);
        result
    }

    pub fn scalar_snapshot_in(
        &mut self,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
    ) -> Result<PayloadScalarObservation, &'static str> {
        self.require_analysis_context(analysis)?;
        if self.entry_snapshots.is_none() {
            self.entry_snapshots = Some(entry_snapshots::collect(
                self.types,
                self.sources.parameters(),
            ));
            self.dataflow.prior_cut = None;
            self.dataflow.whole_machine_snapshots = None;
            self.dataflow.whole_machine_attempted = false;
        }
        let contract = self.current_payload_contract_in(analysis, position, root)?;
        let owned_type_index = &mut self.owned_type_index;
        let resolved_type_index = self.type_index.unwrap_or_else(|| {
            owned_type_index.get_or_insert_with(|| {
                crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(self.types)
            })
        });
        let expected = observation_type_indexed(resolved_type_index, contract.carrier, path)
            .ok_or("snapshot subject is not an exact primitive value")?;
        let mut observations = contract
            .scalar_observations
            .iter()
            .filter(|row| row.path == path);
        let observed = observations
            .next()
            .ok_or("snapshot subject has no retained value identity")?;
        if observations.next().is_some()
            || observed
                .value
                .as_ref()
                .is_some_and(|value| value.scalar_type() != expected)
            || observed
                .entry
                .as_ref()
                .is_some_and(|entry| entry.scalar_type != expected)
            || (observed.value.is_none() && observed.entry.is_none())
        {
            return Err("snapshot subject has ambiguous or mismatched scalar identity");
        }
        Ok(observed.clone())
    }
}

#[derive(Clone, Copy)]
pub(crate) struct PayloadSchema<'a> {
    pub(crate) types: &'a [StructuralTypeDeclaration],
    pub(crate) domains: &'a [terminal_psi::StructuralDomainDeclaration],
}

#[derive(Clone, Copy)]
pub(crate) struct PayloadSelection<'a> {
    pub(crate) identity: MachineId,
    pub(crate) position: DescriptorPosition,
    pub(crate) root: PlaceId,
    pub(crate) path: &'a [StructuralPathSegment],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PayloadMembershipCut {
    BeforeOperation,
    BeforeOperationWithDeclaredBytes,
    NormalCompletion,
}

#[derive(Clone, Copy)]
pub(crate) struct PayloadCutQuery {
    pub(crate) position: DescriptorPosition,
    pub(crate) root: PlaceId,
    pub(crate) cut: PayloadMembershipCut,
}

/// The memberships the payload at `selection.root.path` holds just before
/// `selection.position`, following the calls and stores of `selection.identity`
/// that precede it. `analysis` reads the descriptor rows that contain `descriptor`.
pub(crate) fn selected_payload_contract(
    schema: PayloadSchema<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    descriptor: Option<&DescriptorMachine>,
    selection: PayloadSelection<'_>,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    let type_index =
        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(schema.types);
    let closable_domains = payload_predicates::closable_domains_index(schema.domains);
    let root_contract = source(selection.root).ok_or("selected payload root is absent")?;
    let query = descriptor_contents_query_indexed(
        &type_index,
        selection.root,
        root_contract.carrier,
        selection.path,
        None,
    )
    .ok_or("selected payload path has no typed coordinate")?;
    let targets = analysis
        .payload_targets(selection.identity, selection.position, &query)
        .ok_or("selected payload backing is unresolved")?;
    let incoming = descriptor.and_then(|machine| incoming_flow(&machine.flow));
    let mut dataflow = PayloadDataflow::default();
    let mut history_failure = None;
    let contract = payload_memberships_indexed(
        &type_index,
        schema.domains,
        &closable_domains,
        targets,
        |place| {
            payload_contract_at_cut(
                &type_index,
                schema.domains,
                None,
                &closable_domains,
                descriptor,
                incoming.as_ref(),
                analysis,
                PayloadCutQuery {
                    position: selection.position,
                    root: place,
                    cut: PayloadMembershipCut::BeforeOperationWithDeclaredBytes,
                },
                source,
                &[],
                &mut dataflow,
            )
            .map_err(|reason| history_failure = Some(reason))
            .ok()
        },
    );
    contract.ok_or(history_failure.unwrap_or("selected payload memberships are unresolved"))
}

#[cfg(test)]
pub(crate) fn current_payload_contract(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    position: DescriptorPosition,
    root: PlaceId,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    let mut analysis = DescriptorAnalysis::new(types, graph);
    payload_contract_at(
        PayloadSchema { types, domains },
        graph,
        &mut analysis,
        identity,
        PayloadCutQuery {
            position,
            root,
            cut: PayloadMembershipCut::BeforeOperationWithDeclaredBytes,
        },
        source,
    )
}

pub(crate) fn payload_contract_at(
    schema: PayloadSchema<'_>,
    graph: &[DescriptorMachine],
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    query: PayloadCutQuery,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    let type_index =
        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(schema.types);
    let closable_domains = payload_predicates::closable_domains_index(schema.domains);
    let descriptor = descriptor_machine(graph, identity);
    let incoming = descriptor.and_then(|machine| incoming_flow(&machine.flow));
    payload_contract_at_cut(
        &type_index,
        schema.domains,
        None,
        &closable_domains,
        descriptor,
        incoming.as_ref(),
        analysis,
        query,
        source,
        &[],
        &mut PayloadDataflow::default(),
    )
}

mod contract_at_cut;
mod retirement;

use contract_at_cut::payload_contract_at_cut;
pub(crate) use retirement::extend_canonical_premises;
use retirement::{
    append_scalar_observations, canonicalize_snapshot, clear, clear_except,
    contains_rebound_premises, observe_scalar, replace_payload, retain_captured_premises,
    retain_common_memberships, retain_common_premises, retain_common_snapshot,
    retain_private_grants_indexed, retire, retire_incoming_write_indexed, retire_scalar_instances,
    writes_incoming_bytes_indexed, writes_provider_referent,
};
#[cfg(test)]
use retirement::{retain_private_grants, retire_incoming_write};

#[cfg(test)]
mod tests;
