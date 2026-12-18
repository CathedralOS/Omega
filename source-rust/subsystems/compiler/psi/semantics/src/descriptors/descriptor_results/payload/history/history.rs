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
use super::contents::select_payload_memberships;
use super::payload_predicates;
use super::payload_predicates::observation_type;
use super::payload_reachability;
use super::payload_reachability::incoming_flow;
use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_path;
use crate::qualification_path_carrier;
use std::borrow::Borrow;
use std::collections::VecDeque;
use std::sync::Arc;

#[derive(Clone, Default, PartialEq, Eq)]
struct PayloadContracts(FlatIdMap<PlaceId, Arc<PayloadMembershipContract>>);

impl PayloadContracts {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn get(&self, root: &PlaceId) -> Option<&PayloadMembershipContract> {
        self.0.get(root).map(Arc::as_ref)
    }
    fn get_mut(&mut self, root: &PlaceId) -> Option<&mut PayloadMembershipContract> {
        self.0.get_mut(root).map(Arc::make_mut)
    }
    fn insert(&mut self, root: PlaceId, contract: PayloadMembershipContract) {
        self.0.insert(root, Arc::new(contract));
    }
    fn remove(&mut self, root: &PlaceId) -> Option<Arc<PayloadMembershipContract>> {
        self.0.remove(root)
    }
    fn values_mut(&mut self) -> impl Iterator<Item = &mut Arc<PayloadMembershipContract>> {
        self.0.values_mut()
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
struct State {
    values: PayloadContracts, // Copy-on-write per-place payload contracts active at this cut.
    scalar_requirements: Arc<Vec<SharedPremise>>, // Sorted, deduplicated ambient scalar premises proved along all paths here.
    shared_requirements: Arc<Vec<SharedPremise>>, // Subset of `scalar_requirements` already factored out of per-place contracts by `publish_requirements()`.
}

impl State {
    fn publish_requirements(&mut self) {
        if self.scalar_requirements.is_empty() {
            self.shared_requirements = self.scalar_requirements.clone();
            return;
        }
        for contract in self.values.values_mut() {
            if contract.scalar_requirements.is_empty()
                || !contract.scalar_requirements.iter().any(|premise| {
                    self.scalar_requirements
                        .binary_search_by(|candidate| candidate.as_ref().cmp(premise))
                        .is_ok()
                })
            {
                continue;
            }
            let contract = Arc::make_mut(contract);
            let mut common = self
                .scalar_requirements
                .iter()
                .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
                .peekable();
            contract.scalar_requirements.retain(|premise| {
                while common.peek().is_some_and(|candidate| *candidate < premise) {
                    common.next();
                }
                !common.peek().is_some_and(|candidate| *candidate == premise)
            });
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

    fn meet(&mut self, mut arrival: State) -> bool {
        let previous_shared = std::mem::take(&mut self.shared_requirements);
        let same_shared = Arc::ptr_eq(&previous_shared, &arrival.shared_requirements)
            || (previous_shared.is_empty() && arrival.shared_requirements.is_empty());
        let mut shared = previous_shared.clone();
        if !same_shared {
            retain_common_snapshot(&mut shared, &arrival.shared_requirements);
        }
        let mut changed =
            retain_common_snapshot(&mut self.scalar_requirements, &arrival.scalar_requirements);
        let previous_values = self.values.len();
        self.values.0.retain(|place, contract| {
            let Some(incoming) = arrival.values.remove(place) else {
                return false;
            };
            if contract.carrier != incoming.carrier {
                return false;
            }
            if Arc::ptr_eq(contract, &incoming)
                && same_shared
                && contract.scalar_observations.is_empty()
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
        self.shared_requirements = shared;
        changed || self.values.len() != previous_values
    }
}

struct HistorySnapshots {
    relevant: payload_reachability::Reachability,
    snapshots: FlatIdMap<DescriptorPosition, State>,
}

#[derive(Default)]
struct PayloadDataflow {
    // Immutable declaration classification shared by this history's cuts.
    content_independent: Option<Vec<semantic_vocabulary::StructuralDomainId>>,
    premises: PremiseTable, // Interned propositions shared across cuts so rank-based ordering stays consistent.
    prior_cut: Option<HistorySnapshots>, // Converged snapshots from the previous query; reused when the next cut extends its frontier.
    inventory: Option<DescriptorSlotKind>, // Locked on the first query so mixed slot inventories fail closed.
}

enum PayloadSources<'input> {
    Terminal(&'input TerminalMachine),
    Current {
        identity: MachineId,
        parameters: &'input [terminal_psi::StructuralParameterDeclaration],
        contracts: &'input [(PlaceId, PayloadMembershipContract)],
    },
}
impl PayloadSources<'_> {
    fn identity(&self) -> MachineId {
        match self {
            Self::Terminal(machine) => machine.id,
            Self::Current { identity, .. } => *identity,
        }
    }
    fn parameters(&self) -> &[terminal_psi::StructuralParameterDeclaration] {
        match self {
            Self::Terminal(machine) => &machine.structural_parameters,
            Self::Current { parameters, .. } => parameters,
        }
    }
    fn contract(&self, root: PlaceId) -> Option<PayloadMembershipContract> {
        match self {
            Self::Terminal(machine) => super::terminal_payload_contract(machine, root),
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

    pub fn new(
        types: &'input [StructuralTypeDeclaration],
        domains: &'input [terminal_psi::StructuralDomainDeclaration],
        graph: impl Into<crate::module_analyses::DescriptorRowView<'input>>,
        machine: &'input TerminalMachine,
    ) -> Self {
        let graph = graph.into();
        Self {
            types,
            domains,
            graph,
            descriptor: graph.find(machine.id),
            sources: PayloadSources::Terminal(machine),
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
            analysis,
            position,
            root,
            path,
            PayloadMembershipCut::BeforeOperation,
        )
    }

    fn selected_payload_at(
        &mut self,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        root: PlaceId,
        path: &[StructuralPathSegment],
        cut: PayloadMembershipCut,
    ) -> Result<PayloadMembershipContract, &'static str> {
        self.require_analysis_context(analysis)?;
        let identity = self.sources.identity();
        let sources = &self.sources;
        let source = |place| sources.contract(place);
        let root_contract = source(root).ok_or("selected payload root is absent")?;
        let query = descriptor_contents_query(self.types, root, root_contract.carrier, path, None)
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
        let dataflow = &mut self.dataflow;
        let contract = payload_memberships(self.types, self.domains, targets, |place| {
            payload_contract_at_cut(
                self.types,
                self.domains,
                descriptor,
                incoming,
                analysis,
                position,
                place,
                &source,
                entry_snapshots,
                dataflow,
                cut,
            )
            .map_err(|reason| failure = Some(reason))
            .ok()
        });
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
        let descriptor = self.descriptor;
        let incoming = self
            .incoming
            .get_or_insert_with(|| descriptor.and_then(|machine| incoming_flow(&machine.flow)))
            .as_ref();
        current_payload_contract_reusing(
            self.types,
            self.domains,
            descriptor,
            incoming,
            analysis,
            position,
            root,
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
        }
        let contract = self.current_payload_contract_in(analysis, position, root)?;
        let expected = observation_type(self.types, contract.carrier, path)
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

pub(crate) fn current_selected_payload_contract(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    position: DescriptorPosition,
    root: PlaceId,
    path: &[StructuralPathSegment],
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    selected_payload_contract_in(
        types,
        domains,
        &mut DescriptorAnalysis::new(types, graph),
        descriptor_machine(graph, identity),
        identity,
        position,
        root,
        path,
        source,
    )
}

/// The memberships the payload at `root.path` holds just before `position`,
/// following the calls and stores of `identity` that precede it. `analysis`
/// reads the descriptor rows that contain `descriptor`.
pub(crate) fn selected_payload_contract_in(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    analysis: &mut DescriptorAnalysis<'_>,
    descriptor: Option<&DescriptorMachine>,
    identity: MachineId,
    position: DescriptorPosition,
    root: PlaceId,
    path: &[StructuralPathSegment],
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    let root_contract = source(root).ok_or("selected payload root is absent")?;
    let query = descriptor_contents_query(types, root, root_contract.carrier, path, None)
        .ok_or("selected payload path has no typed coordinate")?;
    let targets = analysis
        .payload_targets(identity, position, &query)
        .ok_or("selected payload backing is unresolved")?;
    let incoming = descriptor.and_then(|machine| incoming_flow(&machine.flow));
    let mut dataflow = PayloadDataflow::default();
    let mut history_failure = None;
    let contract = payload_memberships(types, domains, targets, |place| {
        current_payload_contract_reusing(
            types,
            domains,
            descriptor,
            incoming.as_ref(),
            analysis,
            position,
            place,
            source,
            &[],
            &mut dataflow,
        )
        .map_err(|reason| history_failure = Some(reason))
        .ok()
    });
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
    let descriptor = descriptor_machine(graph, identity);
    let incoming = descriptor.and_then(|machine| incoming_flow(&machine.flow));
    current_payload_contract_reusing(
        types,
        domains,
        descriptor,
        incoming.as_ref(),
        &mut analysis,
        position,
        root,
        source,
        &[],
        &mut PayloadDataflow::default(),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PayloadMembershipCut {
    BeforeOperation,
    BeforeOperationWithDeclaredBytes,
    NormalCompletion,
}

pub(crate) fn completed_payload_contract(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    position: DescriptorPosition,
    root: PlaceId,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<PayloadMembershipContract, &'static str> {
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(types, graph);
    let descriptor = descriptor_machine(graph, identity);
    let incoming = descriptor.and_then(|machine| incoming_flow(&machine.flow));
    payload_contract_at_cut(
        types,
        domains,
        descriptor,
        incoming.as_ref(),
        &mut analysis,
        position,
        root,
        source,
        &[],
        &mut PayloadDataflow::default(),
        PayloadMembershipCut::NormalCompletion,
    )
}

fn current_payload_contract_reusing(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    descriptor: Option<&DescriptorMachine>,
    incoming: Option<&payload_reachability::IncomingFlow>,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    root: PlaceId,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    entry_snapshots: &[(PlaceId, Vec<PayloadScalarObservation>)],
    dataflow: &mut PayloadDataflow,
) -> Result<PayloadMembershipContract, &'static str> {
    payload_contract_at_cut(
        types,
        domains,
        descriptor,
        incoming,
        analysis,
        position,
        root,
        source,
        entry_snapshots,
        dataflow,
        PayloadMembershipCut::BeforeOperationWithDeclaredBytes,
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
    retain_private_grants, retire, retire_incoming_write, retire_scalar_instances,
    writes_incoming_bytes, writes_provider_referent,
};

#[cfg(test)]
mod tests;
