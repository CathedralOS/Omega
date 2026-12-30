//! Public query surface over analyzed descriptor storage and loan flow.
//!
//! - [`call_origins`]: transitive call-origin resolution across invocation graphs.
//! - [`storage_queries`]: storage resolution, address families, write/access frames and payload targets.
//! - [`source_origins`]: symbolic source origins, unchanged entry checks and call/input substitution.
//! - [`results`]: result slots, local return backing, call summaries and storage preservation.
//! - [`flow_preparation`]: prepared per-machine flow graphs, residence flow and copied-field resolution.
//! - [`invocation_flow`]: invocation effect, result and authority-derivation propagation into flow steps.

// Anchor for the `DescriptorAnalysis` query facade over `DescriptorDataflow`.
// We wrap the core dataflow engine with two lazy, per-machine query caches:
// - `StorageQueries` retains per-position unchanged-incoming results and
//   `IncomingTopology` graphs for machines the caller actually inspects.
// - `PreparedFlowTable` retains `Arc`-shared prepared `DescriptorFlowStep` maps
//   so repeated flow queries on the same machine reuse the canonicalized graph.
// Both tables store only machines the analysis has queried.
//
// Storage resolutions themselves are intentionally left out of `StorageQueries`:
// almost every lookup asks for a new `(position, location)` cut, so caching
// answers would spend more memory and hash work than it saves. Likewise,
// `share_summaries` only binds to a module-wide `ModuleSummaries` table when
// this analysis has no local summaries/snapshots yet and does not enable
// `follows_current_returns` (`for_native_returned_views`).

use super::engine::{DescriptorReadDepth, EffectObservations, Origin, State, StorageResolution};
use super::*;
use crate::descriptor_lifetimes::{DescriptorSteps, PreparedFlow};

pub(crate) mod call_origins;
mod flow_preparation;
mod invocation_flow;
mod results;
mod source_origins;
mod storage_queries;

// Unchanged-entry checks of incoming sources revisit the same storage at the
// same cut. These rows belong only to this immutable graph and contain actual
// flow positions of machines the query has selected, never a raw-ID maximum.
// In-progress compute states remain outside this prepared query owner.
// Storage resolutions are not kept here: nearly every resolution asks a new
// cut and location, so a kept answer would cost more than it saves.
#[derive(Default)]
struct StorageQueries {
    machines: arena::FlatFnvMap<u64, MachineStorageQueries>,
}

type IncomingSources = Option<Vec<DescriptorSourceOrigin>>;
type IncomingTopology =
    std::sync::Arc<crate::descriptor_results::payload_reachability::IncomingFlow>;

type IncomingAtPosition = FlatIdMap<DescriptorLocation, IncomingSources>;

#[derive(Default)]
struct MachineStorageQueries {
    // A lookup result never forks into new snapshots. Store the few queried
    // locations directly and leave untouched flow positions unallocated.
    positions: arena::InlineProbeTable<(DescriptorPosition, IncomingAtPosition)>,
    incoming: Option<Option<IncomingTopology>>,
}

impl StorageQueries {
    fn machine(&mut self, machine: &DescriptorMachine) -> &mut MachineStorageQueries {
        let key = machine.id.get();
        if !self.machines.contains_key(key) {
            self.machines.insert(key, MachineStorageQueries::default());
        }
        self.machines
            .get_mut(key)
            .expect("inserted machine queries")
    }

    fn incoming_at(
        &mut self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
    ) -> Option<&mut IncomingAtPosition> {
        let ordinal = machine.flow.index_of(&position)?;
        let positions = &mut self.machine(machine).positions;
        let (index, _) = positions.insert_or_get_index(
            ordinal as u64,
            |(cut, _)| *cut == position,
            || (position, IncomingAtPosition::new()),
        );
        Some(&mut positions.as_mut_slice()[index].1)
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

#[derive(Default)]
pub(super) struct PreparedFlowTable {
    rows: arena::FlatFnvMap<u64, std::sync::Arc<PreparedFlow>>,
}

impl PreparedFlowTable {
    pub(super) fn get(&self, identity: MachineId) -> Option<&std::sync::Arc<PreparedFlow>> {
        self.rows.get(identity.get())
    }

    pub(super) fn install(&mut self, identity: MachineId, flow: std::sync::Arc<PreparedFlow>) {
        self.rows.insert(identity.get(), flow);
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn clear(&mut self) {
        self.rows.clear();
    }
}

type ResultCallEntry = (PlaceId, Option<(DescriptorPosition, usize)>);

#[derive(Default)]
struct ResultCallIndexTable {
    rows: arena::FlatFnvMap<u64, std::sync::Arc<[ResultCallEntry]>>,
}

impl ResultCallIndexTable {
    pub(super) fn get_or_build(
        &mut self,
        identity: MachineId,
        machine: &DescriptorMachine,
    ) -> &[ResultCallEntry] {
        let key = identity.get();
        if self.rows.contains_key(key) {
            return self.rows.get(key).expect("present result call index");
        }
        let mut raw: Vec<(PlaceId, DescriptorPosition, usize)> = Vec::new();
        for (position, maybe_calls) in machine.calls.iter() {
            let Some(calls) = maybe_calls else {
                continue;
            };
            for (call_index, call) in calls.iter().enumerate() {
                if let Some(location) = &call.result
                    && location.path.is_empty()
                {
                    raw.push((location.root, *position, call_index));
                }
            }
        }
        if raw.len() > 1 && !raw.is_sorted_by_key(|&(place, _, _)| place) {
            raw.sort_unstable_by_key(|&(place, _, _)| place);
        }
        let mut entries: Vec<ResultCallEntry> = Vec::with_capacity(raw.len());
        for (place, position, call_index) in raw {
            if let Some((last_place, last_entry)) = entries.last_mut()
                && *last_place == place
            {
                *last_entry = None;
            } else {
                entries.push((place, Some((position, call_index))));
            }
        }
        self.rows.insert(key, std::sync::Arc::from(entries));
        self.rows.get(key).expect("inserted result call index")
    }
}

pub struct DescriptorAnalysis<'a> {
    pub(super) dataflow: DescriptorDataflow<'a>,
    nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    /// Site analysis and type information of the module that owns these rows.
    package_sites: Option<(
        &'a terminal_psi::TerminalModule,
        &'a crate::packages::CheckedPackageSites,
    )>, // Only populated when `slot_kind.tracks_references()` and the module has package sites.
    storage_queries: StorageQueries, // Cleared alongside snapshots by `release_storage_snapshots`.
    flows: PreparedFlowTable,
    hydrated_flows: PreparedFlowTable,
    result_calls: ResultCallIndexTable,
}

pub type DescriptorSourceObservations = crate::descriptors::descriptor_results::FlatIdMap<
    DescriptorPosition,
    crate::descriptors::descriptor_results::FlatIdMap<
        DescriptorLocation,
        DescriptorSourceObservation,
    >,
>;

#[derive(Debug)]
pub struct DescriptorSourceObservation {
    pub storage: Option<DescriptorLocation>,
    pub origins: Option<Vec<DescriptorSourceOrigin>>,
}

/// Immutable type/row indexes and thread-safe summary/state tables shared across
/// workers during a single native returned-view resolution pass.
pub struct ReturnedViewTable<'a> {
    types: &'a [StructuralTypeDeclaration],
    type_index: crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
    slice_rows: super::engine::SliceRowsById<'a>,
    summaries: super::module_summaries::ModuleSummaries<'a>,
}

impl<'a> DescriptorAnalysis<'a> {
    pub(crate) fn nominal_calls(&self) -> &[terminal_psi::generic_calls::NominalCallType] {
        self.nominal_calls
    }

    pub(crate) fn source_rows(&self) -> crate::module_analyses::DescriptorRowView<'a> {
        self.dataflow.machines
    }

    pub(crate) fn uses_source_graph<'rows>(
        &self,
        types: &[StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'rows>>,
    ) -> bool {
        std::ptr::eq(self.dataflow.types, types)
            && self.dataflow.machines.same_rows(machines.into())
    }

    pub(crate) fn slot_kind(&self) -> DescriptorSlotKind {
        self.dataflow.slot_kind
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
            self.dataflow.machines,
            machine,
        )
    }

    pub fn source_observations(&mut self, identity: MachineId) -> DescriptorSourceObservations {
        let Some(machine) = self.dataflow.machine(identity) else {
            return DescriptorSourceObservations::new();
        };
        let slots = machine
            .place_types
            .iter()
            .filter_map(|(place, structural_type)| {
                self.dataflow
                    .slot_kind
                    .inventory_indexed(&self.dataflow.type_index, *place, *structural_type)
                    .map(|inventory| inventory.slots)
            })
            .flatten()
            .collect::<Vec<_>>();
        machine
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
                            .dataflow
                            .type_index
                            .descriptor_location_type(*root, path)
                            .and_then(|leaf| self.dataflow.type_index.find(leaf))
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
                if requested.len() > 1 && requested.windows(2).any(|pair| pair[0] >= pair[1]) {
                    requested.sort();
                    requested.dedup();
                }
                let current = requested
                    .iter()
                    .map(|slot| {
                        (
                            slot.clone(),
                            DescriptorSourceObservation {
                                storage: self.location(identity, *position, slot),
                                origins: self.symbolic_source_origins(identity, *position, slot),
                            },
                        )
                    })
                    .collect::<crate::descriptors::descriptor_results::FlatIdMap<_, _>>();
                (!current.is_empty()).then_some((*position, current))
            })
            .collect()
    }

    pub fn new(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            dataflow: DescriptorDataflow::new(types, machines),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    /// Native returned-view analysis follows normal exits in current direct
    /// callees. Source contract analysis also checks declared continuations.
    /// Build shared type, row, summary, and state tables once for parallel
    /// `for_native_returned_views_shared` workers over an immutable `graph`.
    pub fn new_returned_view_table(
        types: &'a [StructuralTypeDeclaration],
        machines: &'a [DescriptorMachine],
    ) -> ReturnedViewTable<'a> {
        let type_index = crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(types);
        let slice_rows = super::engine::SliceRowsById::new(machines);
        let summaries = super::module_summaries::ModuleSummaries::for_returned_views(
            types,
            machines.iter().map(|machine| machine.id),
        );
        ReturnedViewTable {
            types,
            type_index,
            slice_rows,
            summaries,
        }
    }

    /// Returned-view analysis sharing `table`'s type index, row lookup, summaries,
    /// and prepared states across workers.
    pub fn for_native_returned_views_shared(
        table: &'a ReturnedViewTable<'a>,
        machines: &'a [DescriptorMachine],
    ) -> Self {
        let mut dataflow = DescriptorDataflow::with_type_index_and_rows(
            table.types,
            &table.type_index,
            crate::module_analyses::DescriptorRowView::from(machines),
            &table.slice_rows,
            DescriptorSlotKind::BorrowedStorage,
        );
        dataflow.follows_current_returns = true;
        dataflow.shared = Some(&table.summaries);
        Self {
            dataflow,
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    pub fn for_native_returned_views(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        // A callee can lend a record whose inline array backs a later
        // returned slice. Trace both kinds of loan so that projecting
        // through the reference reaches the original storage.
        let mut analysis = Self::with_borrowed_storage_slots(types, machines);
        analysis.dataflow.follows_current_returns = true;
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
            dataflow: DescriptorDataflow::with_type_index(
                &module.types.structural_types,
                analyses.types(),
                machines,
                slot_kind,
            ),
            nominal_calls: analyses.nominal_calls,
            package_sites,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    pub(crate) fn type_index(
        &self,
    ) -> &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_> {
        &self.dataflow.type_index
    }

    pub fn case_feasibility(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        predicate: &DescriptorCasePredicate,
    ) -> FlowFeasibility {
        if self.dataflow.prepare_states(identity).is_none() {
            return FlowFeasibility::Unknown;
        }
        let Some(machine) = self.dataflow.machine(identity) else {
            return FlowFeasibility::Unknown;
        };
        let Some(before) = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|prepared| prepared.state_at(&position))
        else {
            return FlowFeasibility::Unknown;
        };
        super::case_flow::membership(&self.dataflow, machine, before, predicate)
    }

    pub fn case_is_established(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        predicate: &DescriptorCasePredicate,
    ) -> bool {
        if self.dataflow.prepare_states(identity).is_none() {
            return false;
        }
        let Some(machine) = self.dataflow.machine(identity) else {
            return false;
        };
        let Some(state) = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|prepared| prepared.state_at(&position))
        else {
            return false;
        };
        super::case_flow::established(&self.dataflow, machine, state, predicate)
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
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        super::case_flow::established_case(
            &self.dataflow,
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
            dataflow: DescriptorDataflow::with_slot_kind(
                types,
                machines,
                DescriptorSlotKind::References,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    pub(crate) fn with_reference_slots_indexed(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            dataflow: DescriptorDataflow::with_type_index(
                types,
                type_index,
                machines.into(),
                DescriptorSlotKind::References,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    pub(crate) fn with_borrowed_storage_slots_indexed(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            dataflow: DescriptorDataflow::with_type_index(
                types,
                type_index,
                machines.into(),
                DescriptorSlotKind::BorrowedStorage,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    pub fn with_borrowed_storage_slots(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            dataflow: DescriptorDataflow::with_slot_kind(
                types,
                machines,
                DescriptorSlotKind::BorrowedStorage,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    /// Package proof evidence records verified on the same immutable module as these rows.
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

    /// Analyze each callee once per module: take summaries this module's
    /// other analyses completed and publish the ones this analysis
    /// completes. `nominal_calls` are the ones this analysis's rows were
    /// built with. Returns whether these rows can share the table. An
    /// analysis with existing summaries keeps only its own.
    pub fn share_summaries(
        &mut self,
        summaries: &'a super::ModuleSummaries<'a>,
        nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    ) -> bool {
        let shares = !self.dataflow.follows_current_returns
            && self.dataflow.summaries.is_empty()
            && self.dataflow.snapshots.is_empty()
            && summaries.serves(
                self.dataflow.types,
                self.dataflow.slot_kind,
                self.dataflow.machines,
                nominal_calls,
            );
        if shares {
            self.dataflow.shared = Some(summaries);
        }
        shares
    }

    /// Use a private table for frames, states, and graph validation over the
    /// hybrid rows. Only complete summaries of unaffected callees may cross
    /// between this scope and the original module.
    pub(crate) fn share_with_replaced_rows(
        &mut self,
        scoped: &'a super::ModuleSummaries<'a>,
        replaced: crate::descriptors::dataflow::engine::ReplacedRows<'a>,
    ) {
        assert!(!self.dataflow.follows_current_returns);
        assert!(self.dataflow.summaries.is_empty() && self.dataflow.snapshots.is_empty());
        assert!(self.dataflow.slot_kind == DescriptorSlotKind::BorrowedStorage);
        self.dataflow.shared = Some(scoped);
        self.dataflow.replaced_rows = Some(replaced);
    }

    pub(crate) fn with_access_origins(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self {
            dataflow: DescriptorDataflow::with_slot_kind(
                types,
                machines,
                DescriptorSlotKind::AccessOrigins,
            ),
            nominal_calls: &[],
            package_sites: None,
            storage_queries: StorageQueries::default(),
            flows: PreparedFlowTable::default(),
            hydrated_flows: PreparedFlowTable::default(),
            result_calls: ResultCallIndexTable::default(),
        }
    }

    #[cfg(test)]
    pub(crate) fn compatibility_machines(&self) -> impl Iterator<Item = &DescriptorMachine> {
        self.dataflow.machines.iter()
    }

    /// Compute and publish `identity`'s summary from its prepared storage
    /// snapshots while they are still live so callers and sibling analyses
    /// share it through `ModuleSummaries` before snapshots are released.
    pub(crate) fn publish_summary(&mut self, identity: MachineId) {
        let _ = self.dataflow.summary(identity, 0);
    }

    /// Install a flow already prepared on the same module rows so later
    /// queries on `identity` reuse it without recomputing `identity`'s states.
    #[cfg(test)]
    pub(crate) fn install_prepared_flow(
        &mut self,
        identity: MachineId,
        flow: std::sync::Arc<PreparedFlow>,
    ) {
        self.flows.install(identity, std::sync::Arc::clone(&flow));
        self.hydrated_flows.install(identity, flow);
    }

    /// Completed call summaries still describe this graph. Release all
    /// per-machine snapshots, query caches, prepared flows, and result-call
    /// indices when the current machine no longer needs them.
    pub fn release_storage_snapshots(&mut self) {
        self.dataflow.snapshots.clear();
        self.storage_queries.machines.clear();
        self.flows.clear();
        self.hydrated_flows.clear();
        self.result_calls.rows.clear();
    }

    /// Releases cached per-machine operation snapshots only once the total
    /// retained position count exceeds `max_positions`, keeping small modules
    /// warm while bounding memory on large modules.
    pub fn release_storage_snapshots_if_over(&mut self, max_positions: usize) {
        let mut retained = 0usize;
        let mut should_release = false;
        for (_, cached) in self.dataflow.snapshots.iter() {
            if let Some(prepared) = cached.ready() {
                retained = retained.saturating_add(prepared.before.len());
                if retained > max_positions {
                    should_release = true;
                    break;
                }
            }
        }
        if should_release {
            self.release_storage_snapshots();
        }
    }

    pub(crate) fn has_machine(&self, identity: MachineId) -> bool {
        self.dataflow.has_machine(identity)
    }
}

#[cfg(test)]
mod prepared_flow_table_tests {
    use super::*;

    #[test]
    fn prepared_flow_table_promotes_and_overwrites_past_inline_threshold() {
        let mut table = PreparedFlowTable::default();
        for raw_id in (1u64..=32u64).rev() {
            let machine = MachineId::new(raw_id).unwrap();
            let flow = std::sync::Arc::new(PreparedFlow::default());
            table.install(machine, flow);
        }
        assert_eq!(table.len(), 32);
        for raw_id in 1u64..=32u64 {
            let machine = MachineId::new(raw_id).unwrap();
            assert!(table.get(machine).is_some());
        }
        let target = MachineId::new(7).unwrap();
        let replacement = std::sync::Arc::new(PreparedFlow::default());
        let replacement_pointer = std::sync::Arc::as_ptr(&replacement);
        table.install(target, replacement);
        assert_eq!(table.len(), 32);
        assert_eq!(
            table.get(target).map(std::sync::Arc::as_ptr),
            Some(replacement_pointer)
        );
        assert!(table.get(MachineId::new(99).unwrap()).is_none());
        table.clear();
        assert_eq!(table.len(), 0);
        assert!(table.get(target).is_none());
    }
}
