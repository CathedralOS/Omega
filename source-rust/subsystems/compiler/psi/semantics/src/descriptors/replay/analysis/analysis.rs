//! Public query surface over replayed descriptor storage and loan flow.
//!
//! - [`call_origins`]: transitive call-origin resolution across invocation graphs.
//! - [`storage_queries`]: storage resolution, address families, write/access frames and payload targets.
//! - [`source_origins`]: symbolic source origins, unchanged entry checks and call/input substitution.
//! - [`results`]: result slots, local return backing, call summaries and storage preservation.
//! - [`flow_preparation`]: prepared per-machine flow graphs, residence flow and copied-field resolution.
//! - [`invocation_flow`]: invocation effect, result and authority-derivation propagation into flow steps.

use super::engine::{DescriptorReadDepth, EffectObservations, Origin, State, StorageResolution};
use super::*;

pub(crate) mod call_origins;
mod flow_preparation;
mod invocation_flow;
mod results;
mod source_origins;
mod storage_queries;

// Unchanged-entry checks of incoming sources revisit the same storage at the
// same cut. These rows belong only to this immutable graph and contain actual
// flow positions of machines the query has selected, never a raw-ID maximum.
// In-progress replay states remain outside this prepared query owner.
// Storage resolutions are not kept here: nearly every resolution asks a new
// cut and location, so a kept answer would cost more than it saves.
#[derive(Default)]
struct StorageQueries {
    machines: Vec<MachineStorageQueries>,
}

type IncomingSources = Option<Vec<DescriptorSourceOrigin>>;
type IncomingTopology =
    std::sync::Arc<crate::descriptor_results::payload_reachability::IncomingFlow>;

#[derive(Default)]
struct StorageQuery {
    incoming: LocationMap<IncomingSources>,
}

struct MachineStorageQueries {
    identity: MachineId,
    positions: Vec<(DescriptorPosition, StorageQuery)>,
    incoming: Option<Option<IncomingTopology>>,
}

impl StorageQueries {
    fn machine(&mut self, machine: &DescriptorMachine) -> &mut MachineStorageQueries {
        let index = match self
            .machines
            .binary_search_by_key(&machine.id, |row| row.identity)
        {
            Ok(index) => index,
            Err(index) => {
                self.machines.insert(
                    index,
                    MachineStorageQueries {
                        identity: machine.id,
                        incoming: None,
                        positions: machine
                            .flow
                            .keys()
                            .map(|position| (*position, StorageQuery::default()))
                            .collect(),
                    },
                );
                index
            }
        };
        &mut self.machines[index]
    }

    fn incoming_at(
        &mut self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
    ) -> Option<&mut LocationMap<IncomingSources>> {
        let positions = &mut self.machine(machine).positions;
        let index = positions
            .binary_search_by_key(&position, |(position, _)| *position)
            .ok()?;
        Some(&mut positions[index].1.incoming)
    }

    fn incoming(&mut self, machine: &DescriptorMachine) -> Option<IncomingTopology> {
        self.machine(machine)
            .incoming
            .get_or_insert_with(|| {
                crate::descriptor_results::payload_reachability::incoming_flow(&machine.flow)
                    .map(std::sync::Arc::new)
            })
            .clone()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalReturnBacking {
    /// No completed result slot identifies an invocation-local home.
    Unobserved,
    /// A local is one possible backing in the observed results.
    Alternative,
    /// Every normal exit returns a slot whose possible backings are all local.
    EveryReturn,
}

pub struct DescriptorAnalysis<'a> {
    pub(super) replay: Replay<'a>,
    nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    /// Site replay and type information of the module that owns these rows.
    package_sites: Option<(
        &'a terminal_psi::TerminalModule,
        &'a crate::packages::CheckedPackageSites,
    )>,
    storage_queries: StorageQueries,
    flows: Vec<(
        MachineId,
        std::sync::Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>,
    )>,
}

#[derive(Debug, Default)]
pub struct DescriptorPositionObservations {
    entries: Vec<(DescriptorLocation, DescriptorSourceObservation)>,
}

impl DescriptorPositionObservations {
    pub fn get(&self, location: &DescriptorLocation) -> Option<&DescriptorSourceObservation> {
        let index = self
            .entries
            .binary_search_by(|(entry_location, _)| entry_location.cmp(location))
            .ok()?;
        Some(&self.entries[index].1)
    }

    pub fn values(&self) -> impl Iterator<Item = &DescriptorSourceObservation> {
        self.entries.iter().map(|(_, observation)| observation)
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[derive(Debug, Default)]
pub struct DescriptorSourceObservations {
    positions: Vec<(DescriptorPosition, DescriptorPositionObservations)>,
}

impl DescriptorSourceObservations {
    pub fn get(&self, position: &DescriptorPosition) -> Option<&DescriptorPositionObservations> {
        let index = self
            .positions
            .binary_search_by(|(entry_position, _)| entry_position.cmp(position))
            .ok()?;
        Some(&self.positions[index].1)
    }

    pub fn is_empty(&self) -> bool {
        self.positions.is_empty()
    }
}

#[derive(Debug)]
pub struct DescriptorSourceObservation {
    pub storage: Option<DescriptorLocation>,
    pub origins: Option<Vec<DescriptorSourceOrigin>>,
}

impl<'a> DescriptorAnalysis<'a> {
    pub(crate) fn nominal_calls(&self) -> &[terminal_psi::generic_calls::NominalCallType] {
        self.nominal_calls
    }

    pub(crate) fn source_rows(&self) -> crate::module_analyses::DescriptorRowView<'a> {
        self.replay.machines
    }

    pub(crate) fn uses_source_graph<'rows>(
        &self,
        types: &[StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'rows>>,
    ) -> bool {
        std::ptr::eq(self.replay.types, types) && self.replay.machines.same_rows(machines.into())
    }

    pub(crate) fn slot_kind(&self) -> DescriptorSlotKind {
        self.replay.slot_kind
    }

    pub(crate) fn payload_history<'input>(
        &self,
        module: &'input terminal_psi::TerminalModule,
        machine: &'input terminal_psi::TerminalMachine,
    ) -> crate::descriptor_results::PayloadMembershipHistory<'input>
    where
        'a: 'input,
    {
        crate::descriptor_results::PayloadMembershipHistory::new(
            &module.types.structural_types,
            &module.types.structural_domains,
            self.replay.machines,
            machine,
        )
    }

    pub fn source_observations(&mut self, identity: MachineId) -> DescriptorSourceObservations {
        let Some(machine) = self.replay.machine(identity) else {
            return DescriptorSourceObservations::default();
        };
        let slots = machine
            .place_types
            .iter()
            .filter_map(|(place, structural_type)| {
                self.replay
                    .slot_kind
                    .inventory_indexed(&self.replay.type_index, *place, *structural_type)
                    .map(|inventory| inventory.slots)
            })
            .flatten()
            .collect::<Vec<_>>();
        let positions = machine
            .flow
            .iter()
            .filter_map(|(position, step)| {
                let demanded = step
                    .observed_inputs()
                    .chain(step.derivations.iter().map(|(source, _)| source))
                    .chain(step.authority_derivations.iter().map(|(source, _)| source))
                    .chain(
                        step.successors
                            .iter()
                            .flat_map(|edge| edge.derivations().map(|(source, _)| source)),
                    )
                    .collect::<Vec<_>>();
                if demanded.is_empty() {
                    return None;
                }
                let mut requested = slots
                    .iter()
                    .filter(|slot| {
                        demanded
                            .iter()
                            .any(|source| source.contains(slot) || slot.contains(source))
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                for source in &demanded {
                    let Some(root) = machine.place_types.get(&source.root) else {
                        continue;
                    };
                    for length in 0..=source.path.len() {
                        let path = &source.path[..length];
                        if self
                            .replay
                            .type_index
                            .descriptor_location_type(*root, path)
                            .and_then(|leaf| self.replay.type_index.find(leaf))
                            .is_some_and(|declaration| {
                                matches!(declaration.shape, StructuralTypeShape::Reference { .. })
                            })
                        {
                            requested.push(DescriptorLocation {
                                root: source.root,
                                path: path.to_vec(),
                            });
                        }
                    }
                }
                if requested.is_empty() {
                    return None;
                }
                requested.sort_unstable();
                requested.dedup();
                let entries = requested
                    .into_iter()
                    .map(|slot| {
                        let storage = self.location(identity, *position, &slot);
                        let origins = self.symbolic_source_origins(identity, *position, &slot);
                        (slot, DescriptorSourceObservation { storage, origins })
                    })
                    .collect::<Vec<_>>();
                Some((*position, DescriptorPositionObservations { entries }))
            })
            .collect();
        DescriptorSourceObservations { positions }
    }

    pub fn new(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            replay: Replay::new(types, machines),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    /// Native returned-view analysis follows normal exits in current direct
    /// callees. Source contract replay also checks declared continuations.
    pub fn for_native_returned_views(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        let mut analysis = Self::new(types, machines);
        analysis.replay.follows_current_returns = true;
        analysis
    }

    /// An analysis that reads a type index built elsewhere over `types`,
    /// such as a `ModuleAnalyses` bundle's, instead of building its own.
    pub(crate) fn with_type_index(
        analyses: &'a crate::ModuleAnalyses<'_>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        let module = analyses.module();
        let package_sites =
            if !slot_kind.tracks_references() || module.execution.packages.sites.is_empty() {
                None
            } else {
                analyses.package_sites().ok().map(|sites| (module, sites))
            };
        Self {
            replay: Replay::with_type_index(
                &module.types.structural_types,
                analyses.types(),
                machines,
                slot_kind,
            ),
            nominal_calls: analyses.nominal_calls,
            package_sites,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    pub(crate) fn type_index(
        &self,
    ) -> &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_> {
        &self.replay.type_index
    }

    pub fn case_feasibility(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        predicate: &DescriptorCasePredicate,
    ) -> FlowFeasibility {
        if self.replay.prepare_states(identity).is_none() {
            return FlowFeasibility::Unknown;
        }
        let Some(machine) = self.replay.machine(identity) else {
            return FlowFeasibility::Unknown;
        };
        let Some(before) = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|prepared| prepared.state_at(&position))
        else {
            return FlowFeasibility::Unknown;
        };
        super::case_flow::membership(&self.replay, machine, before, predicate)
    }

    pub fn case_is_established(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        predicate: &DescriptorCasePredicate,
    ) -> bool {
        if self.replay.prepare_states(identity).is_none() {
            return false;
        }
        let Some(machine) = self.replay.machine(identity) else {
            return false;
        };
        let Some(state) = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|prepared| prepared.state_at(&position))
        else {
            return false;
        };
        super::case_flow::established(&self.replay, machine, state, predicate)
    }

    /// Cleanup observes the selected edge after its case test and before
    /// its actions. Read that same narrowing without copying the whole
    /// storage state or granting membership from an absent payload.
    pub fn established_case(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        successor: Option<(usize, semantic_vocabulary::EdgeId)>,
        subject: &DescriptorLocation,
    ) -> Option<semantic_vocabulary::StructuralCaseId> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        super::case_flow::established_case(
            &self.replay,
            machine,
            state,
            position,
            successor,
            subject,
        )
    }

    pub fn with_reference_slots(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            replay: Replay::with_slot_kind(types, machines, DescriptorSlotKind::References),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    pub(crate) fn with_reference_slots_indexed(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            replay: Replay::with_type_index(
                types,
                type_index,
                machines.into(),
                DescriptorSlotKind::References,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    pub fn with_borrowed_storage_slots(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            replay: Replay::with_slot_kind(types, machines, DescriptorSlotKind::BorrowedStorage),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    pub(crate) fn index_rows(
        machines: &'a [DescriptorMachine],
    ) -> super::engine::SliceRowsById<'a> {
        super::engine::SliceRowsById::new(machines)
    }

    pub(crate) fn with_borrowed_storage_slots_precomputed(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: &'a [DescriptorMachine],
        slice_rows: &'a super::engine::SliceRowsById<'a>,
        precomputed: &'a [std::sync::OnceLock<Option<std::sync::Arc<super::engine::Summary>>>],
        precomputed_graphs: &'a [std::sync::OnceLock<
            Option<std::sync::Arc<[DescriptorPosition]>>,
        >],
    ) -> Self {
        let mut replay = Replay::with_type_index_and_rows(
            types,
            type_index,
            machines.into(),
            slice_rows,
            DescriptorSlotKind::BorrowedStorage,
        );
        replay.precomputed = Some(precomputed);
        replay.precomputed_graphs = Some(precomputed_graphs);
        Self {
            replay,
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    pub(crate) fn prepare_write_frame_only(
        &mut self,
        identity: MachineId,
    ) -> Result<(), &'static str> {
        self.replay.prepare_write_frame(identity)
    }

    pub(crate) fn summary_for(
        &self,
        identity: MachineId,
    ) -> Option<Option<std::sync::Arc<super::engine::Summary>>> {
        self.replay.summaries.get(&identity).cloned()
    }

    /// Package proof evidence records replayed on the same immutable module as these rows.
    pub fn checked_package_sites(
        &self,
        module: &terminal_psi::TerminalModule,
    ) -> Option<&crate::packages::CheckedPackageSites> {
        let (owner, sites) = self.package_sites?;
        std::ptr::eq(module, owner).then_some(sites)
    }

    fn opened_call_homes(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        owner: Option<DescriptorInvocationOwner>,
    ) -> Vec<(DescriptorLocation, DescriptorLocation)> {
        let Some(DescriptorInvocationOwner::Operation(operation)) = owner else {
            return Vec::new();
        };
        self.package_sites
            .map_or_else(Vec::new, |(module, checked)| {
                crate::packages::opened_call_homes(
                    module, checked, machine, operation, position, self,
                )
            })
    }

    /// Concrete local inputs of this checked invocation, paired with the
    /// operand that denotes them at its evaluation point.
    pub fn local_opened_inputs(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
    ) -> Vec<(DescriptorLocation, DescriptorLocation)> {
        self.opened_call_homes(
            machine,
            position,
            Some(DescriptorInvocationOwner::Operation(operation)),
        )
    }

    fn local_input_home(
        location: &DescriptorLocation,
        homes: &[(DescriptorLocation, DescriptorLocation)],
    ) -> Option<StorageResolution> {
        homes
            .iter()
            .find(|(input, _)| input == location)
            .map(|(_, home)| StorageResolution::Unique(home.clone()))
    }

    /// Replay each callee once per module: take summaries this module's
    /// other analyses completed and publish the ones this analysis
    /// completes. `nominal_calls` are the ones this analysis's rows were
    /// built with. Returns whether these rows can share the table. An
    /// analysis that has already replayed anything keeps only its own.
    pub fn share_summaries(
        &mut self,
        summaries: &'a super::ModuleSummaries<'a>,
        nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    ) -> bool {
        let shares = !self.replay.follows_current_returns
            && self.replay.summaries.is_empty()
            && self.replay.snapshots.is_empty()
            && summaries.serves(
                self.replay.types,
                self.replay.slot_kind,
                self.replay.machines,
                nominal_calls,
            );
        if shares {
            self.replay.shared = Some(summaries);
        }
        shares
    }

    pub(crate) fn with_access_origins(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            replay: Replay::with_slot_kind(types, machines, DescriptorSlotKind::AccessOrigins),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: Vec::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn compatibility_machines(&self) -> impl Iterator<Item = &DescriptorMachine> {
        self.replay.machines.iter()
    }

    /// Compute and publish `identity`'s summary from its prepared storage
    /// snapshots while they are still live so callers and sibling analyses
    /// share it through `ModuleSummaries` before snapshots are released.
    pub(crate) fn publish_summary(&mut self, identity: MachineId) {
        let _ = self.replay.summary(identity, 0);
    }

    /// Install a flow already prepared on the same module rows so later
    /// queries on `identity` reuse it without replaying `identity`'s states.
    pub(crate) fn install_prepared_flow(
        &mut self,
        identity: MachineId,
        flow: std::sync::Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>,
    ) {
        if self.flows.last().is_none_or(|(id, _)| *id < identity) {
            self.flows.push((identity, flow));
            return;
        }
        match self.flows.binary_search_by_key(&identity, |(id, _)| *id) {
            Ok(index) => self.flows[index].1 = flow,
            Err(index) => self.flows.insert(index, (identity, flow)),
        }
    }

    /// Drop per-machine prepared flows retained on this analysis handle.
    pub(crate) fn clear_prepared_flows(&mut self) {
        self.flows.clear();
    }

    /// Completed call summaries still describe this graph. Release the
    /// operation-by-operation states when the current machine no longer needs them.
    pub(crate) fn release_storage_snapshots(&mut self) {
        self.replay.snapshots.clear();
        self.storage_queries = StorageQueries::default();
    }

    pub(crate) fn has_machine(&self, identity: MachineId) -> bool {
        self.replay.machine(identity).is_some()
    }
}
