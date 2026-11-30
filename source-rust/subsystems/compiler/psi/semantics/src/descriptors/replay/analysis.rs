use super::engine::{DescriptorReadDepth, EffectObservations, Origin, State, StorageResolution};
use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_location;
use crate::descriptors::descriptor_lifetimes::descriptor_location_type;

pub(crate) mod call_origins;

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
        std::sync::Arc<BTreeMap<DescriptorPosition, DescriptorFlowStep>>,
    )>,
}

pub type DescriptorSourceObservations =
    BTreeMap<DescriptorPosition, BTreeMap<DescriptorLocation, DescriptorSourceObservation>>;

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
            return BTreeMap::new();
        };
        let slots = machine
            .place_types
            .iter()
            .filter_map(|(place, structural_type)| {
                self.replay
                    .slot_kind
                    .inventory(self.replay.types, *place, *structural_type)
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
                let mut requested = slots
                    .iter()
                    .filter(|slot| {
                        demanded
                            .iter()
                            .any(|source| source.contains(slot) || slot.contains(source))
                    })
                    .cloned()
                    .collect::<BTreeSet<_>>();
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
                            requested.insert(DescriptorLocation {
                                root: source.root,
                                path: path.to_vec(),
                            });
                        }
                    }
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
                    .collect::<BTreeMap<_, _>>();
                (!current.is_empty()).then_some((*position, current))
            })
            .collect()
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
            .and_then(|cached| cached.ready())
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
            .and_then(|cached| cached.ready())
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

    pub(crate) fn with_borrowed_storage_slots_precomputed(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a crate::descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: &'a [DescriptorMachine],
        precomputed: &'a [Option<Option<std::sync::Arc<super::engine::Summary>>>],
    ) -> Self {
        let mut replay = Replay::with_type_index(
            types,
            type_index,
            machines.into(),
            DescriptorSlotKind::BorrowedStorage,
        );
        replay.precomputed = Some(precomputed);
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
    /// Package certificates replayed on the same immutable module as these rows.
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
        let shares = self.replay.summaries.is_empty()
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
    pub fn location(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        Self::resolved_storage(&self.replay, machine, state, location)?
            .local_coordinate()
            .cloned()
    }

    /// The local homes actually held by a reference value before an operation.
    /// Only direct, complete addresses can justify handing back erased storage.
    /// Incoming values, opaque accounts and indirect projections require the
    /// ordinary typed reference replay.
    pub(crate) fn local_reference_homes(
        &mut self,
        identity: MachineId,
        at: DescriptorPosition,
        slot: &DescriptorLocation,
    ) -> Option<Vec<(PlaceId, Vec<terminal_psi::StructuralPathSegment>)>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&at)?;
        let values = self.replay.read(machine, state, slot)?;
        if values.is_empty() {
            return None;
        }
        values
            .into_iter()
            .map(|origin| {
                let (source, path) = match origin {
                    Origin::Storage(location) if &location != slot => {
                        let ty = *machine.place_types.get(&location.root)?;
                        (
                            location.root,
                            descriptor_path(self.replay.types, ty, &location.path)?,
                        )
                    }
                    Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                        (source, projection.captured_storage_path()?)
                    }
                    _ => return None,
                };
                (!path.contains(&terminal_psi::StructuralPathSegment::Referent))
                    .then_some((source, path))
            })
            .collect()
    }

    /// Remove lenders whose captured address and type match this initializer.
    /// An unresolved initializer supplies no evidence for any pending lender.
    pub(crate) fn match_reference_initializer(
        &mut self,
        machine: MachineId,
        at: DescriptorPosition,
        input: &DescriptorLocation,
        reference: semantic_vocabulary::StructuralTypeId,
        pending: &mut std::collections::BTreeSet<&(
            PlaceId,
            Vec<terminal_psi::StructuralPathSegment>,
        )>,
    ) -> Option<bool> {
        if let Some(captures) = self.local_reference_homes(machine, at, input) {
            let types = self.replay.types;
            let flow = self.replay.machine(machine)?;
            for capture in &captures {
                if crate::reference_source_projection_compatible(
                    types.iter(),
                    *flow.place_types.get(&capture.0)?,
                    &capture.1,
                    reference,
                ) {
                    pending.remove(capture);
                }
            }
        }
        Some(pending.is_empty())
    }

    /// One complete captured storage address, including indexed backing.
    /// Unknown or competing addresses cannot establish a singular projection.
    pub fn storage_projection(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorCallOrigin> {
        let mut family = self
            .captured_storage_family(identity, position, location)
            .ok()?;
        if family.len() != 1 {
            return None;
        }
        family.pop()
    }

    /// A use through a stored input reference follows the pointer present at
    /// this cut. An indexed address can be exact without naming a static
    /// descriptor slot in the machine.
    pub fn observed_storage_family(
        &mut self,
        machine: &TerminalMachine,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Option<Vec<DescriptorCallOrigin>>, &'static str> {
        let detail = match self.captured_storage_family_if_active(machine.id, position, location) {
            Ok(family) => return Ok(family),
            Err(detail) => detail,
        };
        let crossing = location
            .path
            .iter()
            .rposition(|step| *step == DescriptorPathSegment::Referent)
            .ok_or(detail)?;
        let slot = DescriptorLocation {
            root: location.root,
            path: location.path[..crossing].to_vec(),
        };
        let types = self.replay.types;
        let reference = descriptor_location_type(
            types,
            machine.structural_place_type(slot.root).ok_or(detail)?,
            &slot.path,
        )
        .ok_or(detail)?;
        let StructuralTypeShape::Reference { referent, .. } =
            terminal_psi::find_structural_type(types, reference)
                .ok_or(detail)?
                .shape
        else {
            return Err(detail);
        };
        let rest = crate::descriptor_lifetimes::descriptor_path(
            types,
            reference,
            &location.path[crossing..],
        )
        .ok_or(detail)?;
        let Some((terminal_psi::StructuralPathSegment::Referent, suffix)) = rest.split_first()
        else {
            return Err(detail);
        };
        if !crate::projection_stays_in_inline_storage(types.iter(), referent, suffix) {
            return Err(detail);
        }
        let DescriptorCallOrigin::Argument { source, projection } = self
            .unchanged_selected_input_reference(machine, position, &slot)
            .ok_or(detail)?
        else {
            return Err(detail);
        };
        let target = DescriptorCallOrigin::Argument {
            source,
            projection: projection.then(&Projection::new(&rest)),
        };
        let graph = self.replay.machine(machine.id).ok_or(detail)?;
        let before = self
            .replay
            .snapshots
            .get(&machine.id)
            .and_then(|row| row.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or(detail)?;
        self.replay.checked_storage_family_if_active(
            graph,
            before,
            StorageResolution::Projected(target),
        )
    }

    /// All captured addresses that this storage use can name. This is a
    /// complete address family, not loan permission or proof that two
    /// independently selected families choose the same member. Unknown
    /// arrivals invalidate the whole query; no partial family is returned.
    pub fn captured_storage_family(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.captured_storage_family_if_active(identity, position, location)?
            .ok_or("captured storage family is empty")
    }

    /// Like `captured_storage_family`, returning `Ok(None)` when every arrival
    /// of this reference slot comes from an inactive sum case (`Empty`).
    pub fn captured_storage_family_if_active(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Option<Vec<DescriptorCallOrigin>>, &'static str> {
        let machine = self
            .replay
            .machine(identity)
            .ok_or("captured storage machine is absent or stale")?;
        self.replay
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("captured storage snapshots could not be reconstructed")
            })?;
        let package_homes = self.opened_call_homes(
            identity,
            position,
            machine.direct_call(position).map(|call| call.owner),
        );
        let state = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or("captured storage position has no reachable snapshot")?;
        let resolution = Self::resolved_storage(&self.replay, machine, state, location)
            .or_else(|| Self::local_input_home(location, &package_homes))
            .ok_or("captured storage family has a missing, cyclic or unknown arrival")?;
        self.replay
            .checked_storage_family_if_active(machine, state, resolution)
    }

    /// Capture an actual source before it is transported. This keeps
    /// its selector proofs and formation position; it grants no access.
    pub fn borrowed_source_storage_family(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        source: PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.replay
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("borrowed argument snapshots cannot be reconstructed")
            })?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or("borrowed argument machine is absent or stale")?;
        let state = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or("borrowed argument has no reachable formation snapshot")?;
        let root = *machine
            .place_types
            .get(&source)
            .ok_or("borrowed argument source has no declared type")?;
        let (prefix, projection, _) =
            crate::descriptors::descriptor_results::terminal_flow::captured_storage_source(
                self.replay.types,
                source,
                path,
                root,
                position,
            )
            .ok_or("borrowed argument has no complete source projection")?;
        let depth = DescriptorReadDepth::at(machine, state, None);
        let values = self
            .replay
            .captured_source_value(machine, state, &prefix, projection.as_ref(), &depth)
            .ok_or("borrowed argument has no captured source value")?;
        let resolution = self
            .replay
            .captured_value_storage(
                machine,
                state,
                &DescriptorLocation::whole(source),
                &values,
                &depth,
                None,
                BTreeMap::new(),
                None,
            )
            .ok_or("borrowed argument has missing or unresolved captured storage")?;
        self.replay
            .checked_storage_family(machine, state, resolution)
    }

    // Actions at one flow position can have different genuine prestates.
    // Their queries stay outside the position-only storage memo.
    pub fn location_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        location: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        self.replay.canonical_storage(
            machine,
            self.replay.invocation_state(identity, position, owner)?,
            location,
            None,
        )
    }

    /// The same complete-family query at an invocation action's genuine
    /// prestate. Cleanup prefixes can differ at one flow position, so this
    /// follows location_at and deliberately stays outside position-only memoization.
    pub fn captured_storage_family_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.replay
            .machine(identity)
            .ok_or("captured storage machine is absent or stale")?;
        self.replay
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("captured storage snapshots could not be reconstructed")
            })?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or("captured storage machine is absent or stale")?;
        let package_homes = self.opened_call_homes(identity, position, Some(owner));
        let state = self
            .replay
            .invocation_state(identity, position, owner)
            .ok_or("captured storage action has no reachable prestate")?;
        let resolution = self
            .replay
            .resolve_storage(machine, state, location, None)
            .or_else(|| Self::local_input_home(location, &package_homes))
            .ok_or("captured storage family has a missing, cyclic or unknown arrival")?;
        self.replay
            .checked_storage_family(machine, state, resolution)
    }

    /// Resolve `location` in the snapshot `state` of `machine`, afresh on
    /// every call (see `StorageQueries`).
    fn resolved_storage(
        replay: &Replay<'_>,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
    ) -> Option<StorageResolution> {
        let depth = DescriptorReadDepth::at(machine, state, None);
        replay.resolve_storage_with_depth(machine, state, location, &depth)
    }

    pub fn storage_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorLocation>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.replay.storage_origins(machine, state, location)
    }

    /// A write matters even if the old value is restored before return.
    /// Read the operation's actual invalidations and transfers at its
    /// pre-operation cut, rather than comparing final descriptor values.
    /// `None` means the storage effect could not be placed; it must use
    /// the caller's conservative ceiling, never an empty frame.
    pub(crate) fn storage_writes(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
    ) -> Result<Option<Vec<DescriptorLocation>>, &'static str> {
        self.replay.storage_writes(identity, position)
    }

    /// Completed call summaries still describe this graph. Release the
    /// operation-by-operation states when the current machine no longer needs them.
    pub(crate) fn release_storage_snapshots(&mut self) {
        self.replay.snapshots.clear();
        self.storage_queries = StorageQueries::default();
    }

    /// The frame names entry storage that this body may write, including
    /// delegated writes. It says nothing about the final values or about
    /// permission to invoke the body. Unknown calls and unresolved origins
    /// keep the conservative ceiling (`None`).
    pub(crate) fn write_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<Vec<StorageWriteTarget>>, &'static str> {
        self.replay.prepare_write_frame(identity)?;
        let Some(frame) = self
            .replay
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .and_then(|summary| summary.storage_frame.writes.as_ref())
            .and_then(|writes| writes.as_ref().as_ref())
        else {
            return Ok(None);
        };
        // Keep precise crossings in the internal transitive frame. Only
        // publication widens to the existing field-only contract shape.
        let mut published = frame
            .iter()
            .cloned()
            .map(|mut target| {
                let StorageWriteTarget::Storage(write) = &mut target else {
                    return target;
                };
                write.path.truncate(
                    write
                        .path
                        .iter()
                        .take_while(|segment| matches!(segment, DescriptorPathSegment::Field(_)))
                        .count(),
                );
                target
            })
            .collect::<Vec<_>>();
        published.sort_unstable();
        let mut normalized: Vec<StorageWriteTarget> = Vec::with_capacity(published.len());
        for write in published {
            if normalized
                .last()
                .is_none_or(|prior| !prior.contains(&write))
            {
                normalized.push(write);
            }
        }
        Ok(Some(normalized))
    }

    pub(crate) fn has_machine(&self, identity: MachineId) -> bool {
        self.replay.machine(identity).is_some()
    }

    pub(crate) fn direct_write_frame_dependency(
        &mut self,
        identity: MachineId,
        static_callbacks: &[engine::StaticCallbackWriteSite<'_>],
        forwarded_calls: &[engine::ForwardedWriteSite<'_>],
        tracks_native_addresses: bool,
    ) -> Result<engine::RawDirectWriteFrameDependency, &'static str> {
        let mut raw = self.replay.infer_direct_write_frame_dependency(
            identity,
            static_callbacks,
            forwarded_calls,
            tracks_native_addresses,
        )?;
        if let Some((fixed, _)) = &mut raw.fixed {
            for target in fixed.iter_mut() {
                if let StorageWriteTarget::Storage(write) = target {
                    write.path.truncate(
                        write
                            .path
                            .iter()
                            .take_while(|segment| {
                                matches!(segment, DescriptorPathSegment::Field(_))
                            })
                            .count(),
                    );
                }
            }
            fixed.sort_unstable();
            let mut normalized: Vec<StorageWriteTarget> = Vec::with_capacity(fixed.len());
            for write in fixed.drain(..) {
                if normalized
                    .last()
                    .is_none_or(|prior| !prior.contains(&write))
                {
                    normalized.push(write);
                }
            }
            *fixed = normalized;
        }
        Ok(raw)
    }

    /// Keep each operation at its original instruction and operand. A
    /// complete frame also requires complete frames for actual callees,
    /// reached through the existing invocation graph. Callers traverse
    /// that shared graph with their own argument context; the summary
    /// never expands all possible call paths.
    pub(crate) fn storage_access_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<&[(DescriptorPosition, usize)]>, &'static str> {
        self.replay.prepare_access_frame(identity)?;
        Ok(self
            .replay
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .and_then(|summary| summary.storage_frame.accesses.as_ref())
            .and_then(|accesses| accesses.as_ref().as_deref()))
    }

    /// The permission checker proved these abstract calls cannot reach
    /// its governed storage. Keep that local proof out of shared caller summaries.
    pub(crate) fn accesses_outside_isolated_calls(
        &mut self,
        identity: MachineId,
        sites: &[(DescriptorPosition, terminal_psi::InvocationOwner)],
    ) -> Result<Option<Vec<(DescriptorPosition, usize)>>, &'static str> {
        self.replay.infer_access_frame(identity, sites)
    }

    pub fn storage_access(
        &self,
        identity: MachineId,
        (position, input): (DescriptorPosition, usize),
    ) -> Option<(
        access_vocabulary::AccessOperation,
        &crate::descriptor_lifetimes::DescriptorFlowSource,
    )> {
        let step = self.replay.machine(identity)?.flow.get(&position)?;
        let (operation, source) = step.inputs.get(input)?.1.as_ref()?;
        Some((*operation, source))
    }

    pub fn payload_targets(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorPayloadTarget>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.replay
            .contents_targets(machine, state, query)
            .map(|targets| targets.into_iter().collect())
    }

    pub(crate) fn arrival_payload_targets(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorPayloadTarget>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let states = &self.replay.snapshots.get(&identity)?.ready()?.arrivals;
        self.replay
            .contents_targets(machine, states.get(&position)?, query)
            .map(|targets| targets.into_iter().collect())
    }

    pub fn source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorCallOrigin>> {
        let origins = self.symbolic_source_origins(identity, position, location)?;
        let machine = self.replay.machine(identity)?;
        origins
            .into_iter()
            .map(|origin| self.replay.flatten(machine, origin))
            .collect()
    }
    /// Read the length of a view sourced from a fixed byte array. Only the
    /// original machine can resolve live endpoint IDs in its captured window.
    pub fn fixed_byte_view_extent(
        &self,
        identity: MachineId,
        origin: &DescriptorSourceOrigin,
    ) -> Option<u64> {
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, projection }) =
            origin
        else {
            return None;
        };
        let machine = self.replay.machine(identity)?;
        let root_type = *machine.place_types.get(source)?;
        machine
            .export_input_projection(projection)
            .fixed_byte_view_extent(self.replay.types, root_type)
    }

    pub fn symbolic_source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.symbolic_read_at(identity, position, |replay, machine, state| {
            replay.read(machine, state, location)
        })
    }

    /// A byte view can be selected from a field or an indexed collection of
    /// views. Read the selected value before the operation changes the program.
    pub(crate) fn symbolic_contents_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        if let Some(location) = query.exact_location() {
            return self.symbolic_source_origins(identity, position, &location);
        }
        self.symbolic_read_at(identity, position, |replay, machine, state| {
            replay.read_contents(machine, state, query)
        })
    }

    fn symbolic_read_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        read: impl FnOnce(&Replay<'_>, &DescriptorMachine, &State) -> super::engine::Value,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.replay
            .symbolic(machine, read(&self.replay, machine, state)?)
    }

    /// The address of a reference inside a borrowed slice is distinct from
    /// the pointer stored there. Recover its input loan only when the checked
    /// capture selects a single element and the input value still reaches
    /// this observation on every path.
    pub(crate) fn unchanged_selected_input_reference(
        &mut self,
        machine: &TerminalMachine,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorCallOrigin> {
        let types = self.replay.types;
        let graph = self.replay.machine(machine.id)?;
        if self.replay.slot_kind != DescriptorSlotKind::BorrowedStorage {
            return None;
        }
        let current = descriptor_location_type(
            types,
            machine.structural_place_type(location.root)?,
            &location.path,
        )?;
        let StructuralTypeShape::Reference { access, .. } =
            terminal_psi::find_structural_type(types, current)?.shape
        else {
            return None;
        };
        if !matches!(
            access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) {
            return None;
        }
        let origin = self.storage_projection(machine.id, position, location)?;
        let DescriptorCallOrigin::Argument { source, projection } = &origin else {
            return None;
        };
        let parameter = exactly_one(machine.structural_parameters.iter(), |p| p.place == *source)?;
        if !matches!(
            parameter.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) {
            return None;
        }
        let StructuralTypeShape::ElementView { .. } =
            terminal_psi::find_structural_type(types, parameter.structural_type)?.shape
        else {
            return None;
        };
        let path = projection.captured_storage_path()?;
        let [StructuralPathSegment::RuntimeIndex { .. }, ..] = path.as_slice() else {
            return None;
        };
        if !crate::reference_source_projection_accessible(
            types.iter(),
            parameter.structural_type,
            parameter.multiplicity,
            parameter.access,
            &path,
            access,
        ) {
            return None;
        }
        let query = crate::descriptor_results::descriptor_contents_query_with(
            types,
            *source,
            parameter.structural_type,
            &path,
            None,
            |id| {
                let scalar = machine.parameters.iter().find(|p| p.id == id)?;
                Some(semantic_vocabulary::ScalarTerm::Value {
                    id,
                    scalar_type: scalar.scalar_type,
                })
            },
        )?;
        if !query.is_symbolic_location()
            || query.selected_type(types, parameter.structural_type)? != Some(current)
            || !matches!(query.inline_steps(types, parameter.structural_type)?.as_slice(),
                [false, suffix @ ..] if suffix.iter().all(|step| *step))
        {
            return None;
        }
        let targets = self.payload_targets(machine.id, position, &query)?;
        let [DescriptorPayloadTarget::Incoming(incoming)] = targets.as_slice() else {
            return None;
        };
        if *incoming != query && *incoming != query.without_selectors() {
            return None;
        }
        let flow = self.storage_queries.incoming(graph)?;
        crate::descriptor_results::payload_versions::require_unchanged_entry_storage_with_incoming(
            types,
            self.replay.machines,
            self,
            machine.id,
            position,
            &DescriptorPayloadTarget::Incoming(query),
            &flow,
        )
        .ok()?;
        Some(origin)
    }

    /// Recover incoming contents only when their entry version still
    /// reaches this exact observation on every path. Descriptor custody
    /// alone does not establish that the borrowed bytes are unchanged.
    pub(crate) fn unchanged_incoming_source_origins(
        &mut self,
        types: &[StructuralTypeDeclaration],
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        if !std::ptr::eq(types, self.replay.types)
            || self.replay.slot_kind != DescriptorSlotKind::BorrowedStorage
        {
            return None;
        }
        let machine = self.replay.machine(identity)?;
        if let Some(cached) = self
            .storage_queries
            .incoming_at(machine, position)?
            .get(location)
        {
            return cached.clone();
        }
        let result = (|| {
            let incoming = self.storage_queries.incoming(machine)?;
            let origins = self.symbolic_source_origins(identity, position, location)?;
            if origins.is_empty() {
                return None;
            }
            for origin in &origins {
                let query = match origin {
                    DescriptorSourceOrigin::IncomingSlot(slot) => {
                        DescriptorContentsQuery::from_location(slot)
                    }
                    DescriptorSourceOrigin::IncomingContents { query, .. } => query.clone(),
                    // A view parameter already is the descriptor value;
                    // reference parameters instead carry IncomingSlot.
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        ..
                    }) => {
                        let DescriptorDefinition::Parameter {
                            structural_type,
                            access: StructuralAccess::SharedBorrow,
                            ..
                        } = machine.place_definition(*source)?
                        else {
                            return None;
                        };
                        if !terminal_psi::find_structural_type(types, *structural_type)?
                            .shape
                            .is_shared_readable_byte_view()
                        {
                            return None;
                        }
                        DescriptorContentsQuery::from_location(&DescriptorLocation::whole(*source))
                    }
                    _ => return None,
                };
                crate::descriptor_results::payload_versions::require_unchanged_entry_storage_with_incoming(
                    self.replay.types,
                    self.replay.machines,
                    self,
                    identity,
                    position,
                    &DescriptorPayloadTarget::Incoming(query),
                    &incoming,
                ).ok()?;
            }
            Some(origins)
        })();
        self.storage_queries
            .incoming_at(machine, position)?
            .insert(location.clone(), result.clone());
        result
    }

    /// Preserve the failing stage when an operation requires an exact
    /// origin. Optional discovery queries can still use the Option API.
    pub fn try_symbolic_source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorSourceOrigin>, String> {
        let context =
            || format!("view loan in {identity:?} at {position:?}, descriptor {location:?}");
        self.replay.prepare_states(identity).ok_or_else(|| {
            format!(
                "{}: descriptor snapshots cannot be reconstructed",
                context()
            )
        })?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or_else(|| format!("{}: descriptor machine is absent", context()))?;
        let prepared = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .ok_or_else(|| format!("{}: descriptor snapshots are absent", context()))?;
        let state = prepared
            .state_at(&position)
            .ok_or_else(|| format!("{}: the query point is unreachable", context()))?;
        let value = self.replay.read(machine, state, location);
        let missing_value = value.is_none();
        if let Some(value) = value
            && let Some(origins) = self.replay.symbolic(machine, value)
        {
            return Ok(origins);
        }
        let detail = if missing_value {
            "the descriptor has no established value at this point"
        } else {
            "the descriptor's original borrow cannot be represented"
        };
        Err(format!("{}: {detail}", context()))
    }

    #[cfg(test)]
    pub(crate) fn substitute_call_source(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        let owner = self.replay.machine(identity)?.direct_call(position)?.owner;
        self.substitute_call_source_at(identity, position, owner, origin)
    }
    pub fn substitute_call_source_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.substitute_call_source_with_target(identity, position, owner, origin, false)
    }
    fn substitute_call_source_with_target(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        origin: &DescriptorSourceOrigin,
        stored_effects: bool,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let call = machine.invocation(position, owner)?;
        let callee = self.replay.machine(if stored_effects {
            call.stored_effects_callee()?
        } else {
            call.callee()?
        })?;
        let exported = self.export_source_origin(callee, origin)?;
        let state = self.replay.invocation_state(identity, position, owner)?;
        self.replay.symbolic(
            machine,
            self.replay.substitute(machine, state, call, &exported)?,
        )
    }
    pub fn substitute_input_source(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        callee: MachineId,
        actuals: DescriptorActualInputs<'_>,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let callee = self.replay.machine(callee)?;
        let parameter_count = callee
            .places
            .iter()
            .filter(|row| matches!(row.definition, DescriptorDefinition::Parameter { .. }))
            .count();
        if actuals.arguments.len() != parameter_count
            || actuals.argument_contents.len() != parameter_count
        {
            return None;
        }
        let exported = self.export_source_origin(callee, origin)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.replay.symbolic(
            machine,
            self.replay
                .substitute_actuals(machine, state, actuals, &exported)?,
        )
    }

    fn export_source_origin(
        &self,
        callee: &DescriptorMachine,
        origin: &DescriptorSourceOrigin,
    ) -> Option<DescriptorStoredOrigin> {
        Some(match origin {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation {
                carrier_type,
                projection,
            }) => DescriptorStoredOrigin::Invocation {
                carrier_type: *carrier_type,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::OwnerBacking(_) | DescriptorSourceOrigin::Provider(_) => self
                .replay
                .exported(callee, &Replay::source_origin(origin)?)?,
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::AccessFormation {
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => DescriptorStoredOrigin::AccessFormation {
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                opaque,
                exact_parameters,
                parameters,
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => DescriptorStoredOrigin::NativeAddress {
                opaque: *opaque,
                exact_parameters: *exact_parameters,
                parameters: parameters.clone(),
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::IncomingSlot(location) => {
                let (position, _, ty) = self.replay.parameter(callee, location.root)?;
                if !self
                    .replay
                    .slot_kind
                    .slots(self.replay.types, location.root, ty)?
                    .contains(location)
                {
                    return None;
                }
                DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: location.path.clone(),
                }
            }
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                let (position, _, root_type) = self.replay.parameter(callee, query.root)?;
                query.validate(self.replay.types, root_type)?;
                DescriptorStoredOrigin::IncomingContents {
                    position,
                    steps: query.steps.clone(),
                    projection: callee.export_input_projection(projection),
                }
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => {
                let (position, _, _) = self.replay.parameter(callee, *source)?;
                DescriptorStoredOrigin::Parameter {
                    position,
                    projection: callee.export_input_projection(projection),
                }
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => {
                DescriptorStoredOrigin::Empty
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { machine, place }) => {
                DescriptorStoredOrigin::Literal {
                    machine: *machine,
                    place: *place,
                }
            }
        })
    }

    pub fn result_slots(&mut self, identity: MachineId) -> Option<Vec<DescriptorResultSlot>> {
        self.replay
            .summary(identity, 0)?
            .result
            .slots_without_contents()
            .cloned()
    }

    /// Keep a failed storage replay available to callers that report
    /// why a result's origins could not be reconstructed.
    pub fn preparation_error(&self, identity: MachineId) -> Option<DescriptorGraphError> {
        match self.replay.snapshots.get(&identity)? {
            super::engine::PreparedStateCache::Failed(error) => Some(*error),
            _ => None,
        }
    }

    /// Describe a failed result using only the completed normal exits of
    /// this machine. Unknown descriptors cannot establish a lifetime violation.
    pub fn local_return_backing(&self, identity: MachineId) -> LocalReturnBacking {
        let Some(machine) = self.replay.machine(identity) else {
            return LocalReturnBacking::Unobserved;
        };
        let Some(returns) = &machine.returns else {
            return LocalReturnBacking::Unobserved;
        };
        let Some(states) = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
        else {
            return LocalReturnBacking::Unobserved;
        };
        let local = |origin: &Origin| {
            let root = match origin {
                Origin::Storage(location) => location.root,
                Origin::Backing(DescriptorCallOrigin::Argument { source, projection })
                    if projection.is_native_enclosing_storage() =>
                {
                    *source
                }
                _ => return false,
            };
            machine.places.iter().any(|row| {
                row.place == root && matches!(row.definition, DescriptorDefinition::Local)
            })
        };
        let mut any_local = false;
        let mut every_return = !returns.is_empty();
        for (position, result) in returns {
            let mut definite_slot = false;
            if let Some(state) = states.normal_exits.get(position)
                && let Some(ty) = machine.place_types.get(&result.root)
                && let Some(slots) =
                    self.replay
                        .slot_kind
                        .slots(self.replay.types, result.root, *ty)
            {
                for slot in slots.iter() {
                    if let Some(origins) = self.replay.read(machine, state, slot) {
                        any_local |= origins.iter().any(&local);
                        definite_slot |= !origins.is_empty() && origins.iter().all(&local);
                    }
                }
            }
            every_return &= definite_slot;
        }
        if every_return {
            LocalReturnBacking::EveryReturn
        } else if any_local {
            LocalReturnBacking::Alternative
        } else {
            LocalReturnBacking::Unobserved
        }
    }

    /// The exact backing of this descriptor after this return's cleanup.
    pub(crate) fn returned_origins(
        &mut self,
        identity: MachineId,
        at: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorStoredOrigin>> {
        self.replay.prepare_states(identity)?;
        let machine = self.replay.machine(identity)?;
        let state = self
            .replay
            .snapshots
            .get(&identity)?
            .ready()?
            .normal_exits
            .get(&at)?;
        self.replay
            .read(machine, state, location)?
            .iter()
            .map(|origin| self.replay.exported(machine, origin))
            .collect()
    }

    /// Pair each lender of a callee result with the caller origins obtained by
    /// substituting that lender alone at this call.
    pub(crate) fn forwarded_origins(
        &mut self,
        caller: MachineId,
        at: DescriptorPosition,
        field: &[DescriptorPathSegment],
    ) -> Option<Vec<(DescriptorStoredOrigin, Vec<DescriptorStoredOrigin>)>> {
        self.replay.prepare_states(caller)?;
        let row = self.replay.machine(caller)?;
        let call = row.direct_call(at)?;
        let summary = self.replay.summary(call.callee()?, 0)?;
        let summary = self.replay.result_for_arguments(caller, call, summary, 0);
        let slots = summary.result.slots()?;
        let origins = DescriptorResultSlot::matching(slots, field)?.origins_at(field)?;
        let state = self.replay.invocation_state(caller, at, call.owner)?;
        origins
            .into_iter()
            .map(|formal| {
                let actuals = self.replay.substitute(row, state, call, formal)?;
                Some((
                    formal.clone(),
                    actuals
                        .iter()
                        .map(|origin| self.replay.exported(row, origin))
                        .collect::<Option<_>>()?,
                ))
            })
            .collect()
    }

    pub fn result_contents(
        &mut self,
        module: &terminal_psi::TerminalModule,
        identity: MachineId,
    ) -> Option<DescriptorResultContents> {
        let summary = self.replay.summary(identity, 0)?;
        let super::engine::ResultObservations::Observed {
            slots,
            contents,
            unknown,
        } = &summary.result
        else {
            return None;
        };
        let slots = slots.clone()?;
        let package_referents = crate::packages::returned_referents(
            module,
            identity,
            self.replay.machines,
            self,
            &slots,
        );
        Some(DescriptorResultContents {
            slots,
            package_referents,
            unknown_contents: contents.clone(),
            unresolved_slots: unknown.clone(),
            case_facts: summary.result_cases.clone(),
        })
    }

    /// Read possible lenders at this invocation after substituting its known
    /// Boolean arguments. The machine header still describes every caller.
    pub(crate) fn result_slots_at_call(
        &mut self,
        caller: MachineId,
        at: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
    ) -> Option<Vec<DescriptorResultSlot>> {
        let machine = self.replay.machine(caller)?;
        let call = crate::exactly_one::exactly_one(machine.calls_at(at).iter(), |call| {
            call.owner == DescriptorInvocationOwner::Operation(operation)
        })?;
        let general = self.replay.invocation_summary(call, 0)?;
        let applied = self.replay.result_for_arguments(caller, call, general, 0);
        applied.result.slots().cloned()
    }

    pub(crate) fn call_summary(
        &self,
        identity: MachineId,
        at: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
    ) -> Option<std::sync::Arc<super::engine::Summary>> {
        let machine = self.replay.machine(identity)?;
        let call = crate::exactly_one::exactly_one(machine.calls_at(at).iter(), |call| {
            call.owner == DescriptorInvocationOwner::Operation(operation)
        })?;
        self.replay.cached_invocation_summary(call)
    }

    /// A helper can update referenced storage while leaving its descriptor
    /// unchanged. Every normal return must retain the invocation's original
    /// descriptor; facts about the stored data still need invalidation.
    pub fn call_preserves_descriptor_storage(
        &mut self,
        caller: MachineId,
        position: DescriptorPosition,
        parameter: usize,
        path: &[DescriptorPathSegment],
    ) -> Result<bool, &'static str> {
        let callee = {
            let machine = self
                .replay
                .machine(caller)
                .ok_or("descriptor preservation has no caller")?;
            let Some(call) = machine.direct_call(position) else {
                return Ok(false);
            };
            let Some(callee) = call.stored_effects_callee() else {
                return Ok(false);
            };
            callee
        };
        self.preserves_descriptor_storage(callee, parameter, path)
    }

    pub(crate) fn preserves_descriptor_storage(
        &mut self,
        callee: MachineId,
        parameter: usize,
        path: &[DescriptorPathSegment],
    ) -> Result<bool, &'static str> {
        let descriptor = {
            let body = self
                .replay
                .machine(callee)
                .ok_or("descriptor preservation has no callee")?;
            let root = exactly_one(body.places.iter(), |place| {
                matches!(place.definition,
                DescriptorDefinition::Parameter { position, .. } if position == parameter)
            })
            .ok_or("descriptor preservation has no unique parameter")?;
            let root_type = *body
                .place_types
                .get(&root.place)
                .ok_or("descriptor parameter has no type")?;
            let Some(selected) = self
                .replay
                .type_index
                .descriptor_location_type(root_type, path)
            else {
                return Ok(false);
            };
            if !self.replay.slot_kind.is_slot(self.replay.types, selected) {
                return Ok(false);
            }
            DescriptorLocation {
                root: root.place,
                path: path.to_vec(),
            }
        };
        if self.replay.prepare_states(callee).is_none() {
            return Ok(false);
        }
        let body = self
            .replay
            .machine(callee)
            .ok_or("descriptor preservation owner disappeared")?;
        let states = self
            .replay
            .snapshots
            .get(&callee)
            .and_then(|cached| cached.ready())
            .map(|prepared| &prepared.normal_exits)
            .ok_or("descriptor preservation snapshots disappeared")?;
        // A loop can replace the descriptor before revisiting the entry block.
        // Compare returns with invocation inputs, not the widened loop state.
        let Some(entry) = self.replay.initial(body) else {
            return Ok(false);
        };
        let Some(incoming) = self
            .replay
            .read(body, &entry, &descriptor)
            .filter(|value| !value.is_empty())
        else {
            return Ok(false);
        };
        let mut returns = false;
        for exit in &body.normal_exits {
            let Some(state) = states.get(exit) else {
                continue;
            };
            returns = true;
            if self.replay.read(body, state, &descriptor).as_ref() != Some(&incoming) {
                return Ok(false);
            }
        }
        Ok(returns)
    }

    pub fn stored_effects(&mut self, identity: MachineId) -> Option<Vec<DescriptorStoredEffect>> {
        let summary = self.replay.summary(identity, 0)?;
        if summary.invalidates_contents {
            return None;
        }
        summary.effects.observed().cloned()
    }
    pub fn invocation_flow_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Result<DescriptorFlowStep, DescriptorGraphError> {
        self.replay.prepare_states_checked(identity)?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or(DescriptorGraphError::MissingOrAmbiguousMachine(identity))?;
        let call =
            machine
                .invocation(position, owner)
                .ok_or(DescriptorGraphError::IncompleteMachine {
                    machine: identity,
                    position: Some(position),
                    successor: None,
                    detail: None,
                })?;
        let package_homes = self.opened_call_homes(identity, position, Some(owner));
        let before = self
            .replay
            .invocation_state(identity, position, owner)
            .ok_or(DescriptorGraphError::IncompleteMachine {
                machine: identity,
                position: Some(position),
                successor: None,
                detail: None,
            })?;
        let mut step = DescriptorFlowStep::default();
        self.append_invocation_flow(
            machine,
            position,
            call,
            before,
            &mut step,
            &package_homes,
            None,
        )?;
        Ok(step)
    }
    pub fn flow_arc(
        &mut self,
        identity: MachineId,
    ) -> Result<
        std::sync::Arc<BTreeMap<DescriptorPosition, DescriptorFlowStep>>,
        DescriptorGraphError,
    > {
        if let Ok(index) = self.flows.binary_search_by_key(&identity, |(id, _)| *id) {
            return Ok(std::sync::Arc::clone(&self.flows[index].1));
        }
        let prepared = std::sync::Arc::new(self.prepare_flow(identity, None)?);
        let index = self
            .flows
            .binary_search_by_key(&identity, |(id, _)| *id)
            .unwrap_or_else(|index| index);
        self.flows
            .insert(index, (identity, std::sync::Arc::clone(&prepared)));
        Ok(prepared)
    }

    pub fn flow(
        &mut self,
        identity: MachineId,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        self.flow_arc(identity).map(|arc| (*arc).clone())
    }

    pub(crate) fn residence_flow(
        &mut self,
        identity: MachineId,
        rules: &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        let mut formations = std::mem::take(&mut rules.observations);
        formations.extend(
            std::mem::take(&mut rules.captures)
                .into_iter()
                .map(|(at, source, destination)| (at, at, source, destination)),
        );
        let mut flow = self.prepare_flow(identity, Some(rules))?;
        for (position, observed_at, source, destination) in formations {
            let failed = |detail| DescriptorGraphError::IncompleteMachine {
                machine: identity,
                position: Some(position),
                successor: None,
                detail: Some(detail),
            };
            let destination = self
                .location(identity, position, &destination)
                .ok_or_else(|| failed("captured reference has no local destination"))?;
            if let Some(source) = self.location(identity, observed_at, &source) {
                let edge = (source.clone(), destination.clone());
                let step = flow
                    .get_mut(&position)
                    .ok_or_else(|| failed("captured residence has no flow step"))?;
                if !step.derivations.contains(&edge) {
                    step.derivations.push(edge);
                }
                rules.captures.insert((position, source, destination));
                continue;
            }
            // A block input can borrow an indexed element without a local
            // storage home. Keep each possible backing residence live through
            // the new reference. An unknown address cannot supply this edge.
            let origins = self
                .captured_storage_family(identity, observed_at, &source)
                .map_err(failed)?;
            let machine = self
                .replay
                .machine(identity)
                .ok_or(DescriptorGraphError::MissingOrAmbiguousMachine(identity))?;
            for origin in origins {
                // An independently admitted native address or placed access formation
                // has no local home to retain beyond its establishing operation.
                if matches!(
                    origin,
                    DescriptorCallOrigin::NativeAddress { .. }
                        | DescriptorCallOrigin::AccessFormation { .. }
                ) {
                    continue;
                }
                let DescriptorCallOrigin::Argument { source, projection } = origin else {
                    return Err(failed("captured residence has no input-relative storage"));
                };
                if projection
                    .has_captured_reference_crossing()
                    .map_err(failed)?
                {
                    return Err(failed(
                        "captured residence requires the storage on the far side of a reference",
                    ));
                }
                let fixed = machine.export_input_projection(&projection);
                let path = fixed
                    .captured_storage_path()
                    .ok_or_else(|| failed("captured residence has no fixed inline address"))?;
                let location = descriptor_location(
                    self.replay.types,
                    source,
                    *machine
                        .place_types
                        .get(&source)
                        .ok_or_else(|| failed("captured residence has no local storage type"))?,
                    &path,
                    None,
                )
                .ok_or_else(|| failed("captured residence does not name storage in its input"))?;
                let edge = (location, destination.clone());
                let step = flow
                    .get_mut(&position)
                    .ok_or_else(|| failed("captured residence has no flow step"))?;
                if !step.derivations.contains(&edge) {
                    step.derivations.push(edge.clone());
                }
                rules.captures.insert((position, edge.0, edge.1));
            }
        }
        Ok(flow)
    }

    fn prepare_flow(
        &mut self,
        identity: MachineId,
        mut residence_rules: Option<
            &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
        >,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        let incomplete = |position| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: None,
        };
        self.replay.prepare_states_checked(identity)?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or_else(|| incomplete(None))?;
        let (states, pruned_states) = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .map(|prepared| (prepared.before.clone(), prepared.pruned_before.clone()))
            .ok_or_else(|| incomplete(None))?;
        let mut flow = machine.flow.clone();
        let normal_exits = machine
            .normal_exits
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        for (position, step) in &mut flow {
            let Some(before) = states.get(position).or_else(|| pruned_states.get(position)) else {
                continue;
            };
            self.resolve_copied_fields(machine, *position, before, step);
            let incomplete_step = || incomplete(Some(*position));
            let call = machine.direct_call(*position);
            // A projected address need not have a static descriptor location.
            // Its checked callee still has a body summary. When there is no
            // borrowed result, stored effect, or invalidation, the address is
            // observed at the invocation and need not survive its return.
            if let Some(call) = call
                && step.may_escape
                && matches!(call.owner, DescriptorInvocationOwner::Operation(_))
                && matches!(call.target, DescriptorInvocationTarget::Machine(_))
                && call.arguments.iter().any(Option::is_none)
                && call.result.is_none()
                && let Some(summary) = self.replay.invocation_summary(call, 0)
                && !summary.result.is_unobserved()
                && !summary.invalidates_contents
                && summary.effects.observed().is_some_and(Vec::is_empty)
            {
                step.may_escape = false;
            }
            let package_homes =
                self.opened_call_homes(identity, *position, call.map(|call| call.owner));
            let replay = &self.replay;
            let mut canonical = |location: &DescriptorLocation| {
                let resolution = Self::resolved_storage(replay, machine, before, location);
                replay
                    .flow_location(
                        machine,
                        before,
                        location,
                        resolution.or_else(|| Self::local_input_home(location, &package_homes)),
                    )
                    .map_err(|detail| DescriptorGraphError::IncompleteMachine {
                        machine: identity,
                        position: Some(*position),
                        successor: None,
                        detail: Some(detail),
                    })
            };
            step.definitions = step
                .definitions
                .iter()
                .map(&mut canonical)
                .collect::<Result<_, _>>()?;
            if !step.definitions.is_empty() {
                let aliases = before
                    .slots
                    .aliases(&step.definitions, |location| canonical(location).ok());
                step.definitions.extend(aliases);
            }
            step.definitions.sort();
            step.definitions.dedup();
            // This is a derived loan-liveness account. Canonical alias
            // observations do not become additional memory operations.
            let mut observations = step
                .observed_inputs()
                .map(&mut canonical)
                .collect::<Result<Vec<_>, _>>()?;
            for input in step.observed_inputs() {
                if input.path.is_empty()
                    && let Some(Some(origins)) = before.slots.get(input)
                {
                    observations.extend(origins.iter().filter_map(|origin| match origin {
                        Origin::Storage(location) => Some(location.clone()),
                        Origin::CapturedStorage(account) => account.local_coordinate().cloned(),
                        _ => None,
                    }));
                }
            }
            let mut inputs: Vec<_> = step.observed_inputs().cloned().collect();
            inputs.extend(observations);
            inputs.sort();
            inputs.dedup();
            step.inputs = inputs
                .into_iter()
                .map(|input| (Some(input), None))
                .collect();
            step.derivations = step
                .derivations
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.value_transfers = step
                .value_transfers
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.scalar_value_stores = step
                .scalar_value_stores
                .iter()
                .map(|(destination, source)| Ok((canonical(destination)?, *source)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.authority_derivations = step
                .authority_derivations
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            for edge in &mut step.successors {
                edge.definitions = edge
                    .definitions
                    .iter()
                    .map(&mut canonical)
                    .collect::<Result<_, DescriptorGraphError>>()?;
            }
            if residence_rules.is_some() {
                for edge in &mut step.successors {
                    for binding in &mut edge.bindings {
                        if let crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Location(source) =
                            &mut binding.source
                        {
                            *source = canonical(source)?;
                        }
                    }
                }
            }
            if let Some(call) =
                call.filter(|call| call.argument_contents.iter().all(Option::is_some))
            {
                self.append_invocation_flow(
                    machine,
                    *position,
                    call,
                    before,
                    step,
                    &package_homes,
                    residence_rules.as_deref_mut(),
                )?;
            }
            for edge in &mut step.successors {
                edge.effects.clear();
            }
            let edge_positions = step
                .successors
                .iter()
                .enumerate()
                .filter_map(|(index, edge)| edge.edge.map(|edge| (edge, index)))
                .collect::<BTreeMap<_, _>>();
            for call in machine.calls_at(*position) {
                let DescriptorInvocationOwner::Cleanup {
                    edge: owner_edge, ..
                } = call.owner
                else {
                    continue;
                };
                let Some(before) = self
                    .replay
                    .invocation_state(identity, *position, call.owner)
                else {
                    continue;
                };
                let mut effect = DescriptorFlowStep::default();
                self.append_invocation_flow(
                    machine,
                    *position,
                    call,
                    before,
                    &mut effect,
                    &[],
                    residence_rules.as_deref_mut(),
                )?;
                step.inputs.extend(effect.inputs.iter().cloned());
                step.inputs.extend(
                    effect
                        .derivations
                        .iter()
                        .map(|(source, _)| (Some(source.clone()), None)),
                );
                step.may_escape |= effect.may_escape;
                if let Some(index) = edge_positions.get(&owner_edge) {
                    step.successors[*index].effects.push((call.owner, effect));
                } else if !normal_exits.contains(position) {
                    return Err(incomplete_step());
                }
            }
            let mut inputs: Vec<_> = step.observed_inputs().cloned().collect();
            inputs.sort_unstable();
            inputs.dedup();
            step.replace_value_inputs(inputs);
        }
        Ok(flow)
    }
    /// A copy through a slice preserves the loan stored in each selected
    /// field. The slice itself borrows the array containing those fields.
    fn resolve_copied_fields(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        before: &State,
        step: &mut DescriptorFlowStep,
    ) {
        if !step.may_escape || step.derivations.is_empty() || machine.contents_queries.is_empty() {
            return;
        }
        let mut copied = Vec::new();
        let mut authority = Vec::new();
        for (source, destination) in &step.derivations {
            let key = (position, source.clone(), destination.clone());
            let Some(query) = machine.contents_queries.get(&key) else {
                return;
            };
            // A subslice or fixed-array reference applies a projection to the
            // observed value. Neither copies the descriptor unchanged.
            if machine.storage_derivations.contains(&key)
                || machine.projections.contains_key(&key)
                || destination
                    .path
                    .contains(&DescriptorPathSegment::UnknownContents)
            {
                return;
            }
            let Some(targets) = self.replay.contents_targets(machine, before, query) else {
                return;
            };
            if targets.is_empty() {
                return;
            }
            let transports_authority = step
                .authority_derivations
                .contains(&(source.clone(), destination.clone()));
            for target in targets {
                let DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } = target
                else {
                    // Historical values and unlocated input contents keep their
                    // conservative escape account.
                    return;
                };
                let transfer = (location, destination.clone());
                if transports_authority {
                    authority.push(transfer.clone());
                }
                copied.push(transfer);
            }
        }
        // Every copied field now transports from all its possible current
        // slots. Only later uses of those copies need their original loans.
        step.may_escape = false;
        step.derivations = copied;
        step.authority_derivations = authority;
    }

    #[allow(clippy::too_many_arguments)]
    fn append_invocation_flow(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        call: &DescriptorInvocation,
        before: &super::engine::State,
        step: &mut DescriptorFlowStep,
        package_homes: &[(DescriptorLocation, DescriptorLocation)],
        mut residence_rules: Option<
            &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
        >,
    ) -> Result<(), DescriptorGraphError> {
        let incomplete_step = || DescriptorGraphError::IncompleteMachine {
            machine: machine.id,
            position: Some(position),
            successor: None,
            detail: None,
        };
        let canonical = |location: &DescriptorLocation| {
            let resolution = self.replay.resolve_storage(machine, before, location, None);
            self.replay
                .flow_location(
                    machine,
                    before,
                    location,
                    resolution.or_else(|| Self::local_input_home(location, package_homes)),
                )
                .map_err(|detail| DescriptorGraphError::IncompleteMachine {
                    machine: machine.id,
                    position: Some(position),
                    successor: None,
                    detail: Some(detail),
                })
        };
        let summary = self
            .replay
            .cached_invocation_summary(call)
            .ok_or_else(incomplete_step)?;
        step.may_escape |= summary.invalidates_contents;
        let mut outputs = Vec::new();
        if let EffectObservations::Incomplete {
            unobserved: writes, ..
        } = &summary.effects
        {
            let unknown = self
                .replay
                .unobserved_effect_replacements(
                    machine,
                    before,
                    call,
                    writes,
                    &DescriptorReadDepth::at(machine, before, None),
                    |_| {},
                )
                .ok_or_else(incomplete_step)?;
            if !unknown.is_empty() {
                step.may_escape = true;
                for (argument, contents) in call.arguments.iter().zip(&call.argument_contents) {
                    let input = match argument {
                        Some(source) => canonical(source)?,
                        None => contents.as_ref().ok_or_else(incomplete_step)?.observation(),
                    };
                    step.inputs.push((Some(input), None));
                }
            }
            for target in unknown.keys() {
                match target {
                    // Losing an opaque packet retires an observation. The
                    // input above keeps its backing live across this call.
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    } if location.path.last() == Some(&DescriptorPathSegment::UnknownContents) => {}
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    } => step.definitions.push(canonical(location)?),
                    DescriptorPayloadTarget::Incoming(query) => {
                        step.inputs.push((Some(query.observation()), None));
                        step.may_escape = true;
                    }
                    DescriptorPayloadTarget::Storage {
                        completed: Some(_), ..
                    } => return Err(incomplete_step()),
                }
            }
        }
        for effect in summary.effects.known_writes() {
            // The callee returns with this storage holding what it
            // held on entry: nothing was written, so no descriptor
            // is defined, copied or handed anywhere here. Reading it
            // as a write from unknown contents would keep every loan
            // the call uses live to the end of the machine.
            if !effect.origins.is_empty()
                && effect
                    .origins
                    .iter()
                    .all(|origin| effect.keeps_incoming(origin))
            {
                continue;
            }
            let query = self
                .replay
                .actual_contents(machine, call, effect.parameter, &effect.steps)
                .ok_or_else(incomplete_step)?;
            let targets = self
                .replay
                .contents_targets(machine, before, &query)
                .ok_or_else(incomplete_step)?;
            let strong = targets.len() == 1
                && matches!(
                    targets.first(),
                    Some(DescriptorPayloadTarget::Storage {
                        completed: None,
                        ..
                    })
                );
            for target in targets {
                match target {
                    DescriptorPayloadTarget::Storage {
                        location: destination,
                        completed: None,
                    } => {
                        outputs.push((destination, effect.origins.as_slice(), strong));
                    }
                    DescriptorPayloadTarget::Storage {
                        completed: Some(_), ..
                    } => return Err(incomplete_step()),
                    DescriptorPayloadTarget::Incoming(query) => {
                        step.inputs.push((Some(query.observation()), None));
                        step.may_escape = true;
                        for origin in &effect.origins {
                            match origin {
                                DescriptorStoredOrigin::IncomingSlot { position, path } => {
                                    step.inputs.push((
                                        Some(
                                            self.replay
                                                .actual_slot(call, *position, path)
                                                .ok_or_else(incomplete_step)?,
                                        ),
                                        None,
                                    ))
                                }
                                DescriptorStoredOrigin::IncomingContents {
                                    position,
                                    steps,
                                    ..
                                } => step.inputs.push((
                                    Some(
                                        self.replay
                                            .actual_contents(machine, call, *position, steps)
                                            .ok_or_else(incomplete_step)?
                                            .observation(),
                                    ),
                                    None,
                                )),
                                DescriptorStoredOrigin::Parameter { position, .. } => {
                                    step.inputs.push((
                                        Some(
                                            call.arguments
                                                .get(*position)
                                                .and_then(Option::as_ref)
                                                .ok_or_else(incomplete_step)?
                                                .clone(),
                                        ),
                                        None,
                                    ))
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        if let Some(result) = &call.result {
            let result_type = *machine
                .place_types
                .get(&result.root)
                .ok_or_else(incomplete_step)?;
            let slots: &[DescriptorResultSlot] = if summary.result.is_unobserved() {
                &[]
            } else {
                summary
                    .result
                    .slots()
                    .ok_or_else(incomplete_step)?
                    .as_slice()
            };
            for slot in slots {
                slot.visit(result_type, &mut Vec::new(), &mut |path, _, slot| {
                    let mut destination = result.clone();
                    destination.path.extend_from_slice(path);
                    outputs.push((destination, slot.origins.as_slice(), true));
                    Ok::<(), DescriptorGraphError>(())
                })?;
            }
            for packet in summary.result.contents() {
                let mut destination = result.clone();
                destination.path.extend_from_slice(&packet.path);
                let expected = self
                    .replay
                    .unknown_contents_type(machine, &destination)
                    .ok_or_else(incomplete_step)?;
                step.definitions.push(destination.clone());
                if packet.origins.is_empty() {
                    if !summary
                        .result_cases
                        .excludes_payload(result_type, &packet.path)
                    {
                        return Err(incomplete_step());
                    }
                    continue;
                }
                for origin in &packet.origins {
                    if let DescriptorStoredOrigin::ProducedContents(produced) = origin {
                        if produced.structural_type != expected {
                            return Err(incomplete_step());
                        }
                        outputs.push((destination.clone(), std::slice::from_ref(origin), true));
                        continue;
                    }
                    let source = self
                        .replay
                        .returned_packet_input(machine, before, call, origin, expected)
                        .ok_or(DescriptorGraphError::IncompleteMachine {
                            machine: machine.id,
                            position: Some(position),
                            successor: None,
                            detail: Some(
                                "the returned generic value has no matching input contents",
                            ),
                        })?;
                    step.inputs.push((Some(source.clone()), None));
                    step.derivations.push((source, destination.clone()));
                }
            }
            // A result slot of unknown origin may be any descriptor
            // the call was given, or reach through one: everything
            // passed in stays live for as long as that slot is used.
            // lifetimes.md, "Carried-loan transport": an unresolved
            // selection "conservatively retains all possible sources".
            let unknown = if summary.result.is_unobserved() {
                self.replay
                    .slot_kind
                    .owned_slots(self.replay.types, result.root, result_type)
                    .ok_or_else(incomplete_step)?
                    .into_iter()
                    .map(|slot| slot.path)
                    .collect::<Vec<_>>()
            } else {
                summary.result.unknown().to_vec()
            };
            for path in &unknown {
                let mut destination = result.clone();
                destination.path.extend_from_slice(path);
                let destination = canonical(&destination)?;
                if !step.definitions.contains(&destination) {
                    step.definitions.push(destination.clone());
                }
                for (argument, contents) in call.arguments.iter().zip(&call.argument_contents) {
                    match argument {
                        Some(source) => step
                            .derivations
                            .push((canonical(source)?, destination.clone())),
                        None => {
                            step.inputs.push((
                                Some(contents.as_ref().ok_or_else(incomplete_step)?.observation()),
                                None,
                            ));
                            step.may_escape = true;
                        }
                    }
                }
            }
        }
        let mut strong_outputs = Vec::new();
        for (destination, origins, strong) in outputs {
            let destination = canonical(&destination)?;
            if strong {
                strong_outputs.push(destination.clone());
            }
            // A provider's inputs constrain the result's lifetime,
            // not its address. Keep those loans alive without making
            // any input the provider view's spatial source.
            let mut pending = origins
                .iter()
                .map(|origin| (origin, true))
                .collect::<Vec<_>>();
            while let Some((origin, spatial)) = pending.pop() {
                let dependencies = match origin {
                    DescriptorStoredOrigin::Provider(provider) => {
                        Some(&provider.lifetime_dependencies)
                    }
                    DescriptorStoredOrigin::ProducedContents(contents) => {
                        Some(&contents.lifetime_dependencies)
                    }
                    _ => None,
                };
                if let Some(dependencies) = dependencies {
                    pending.extend(
                        dependencies
                            .iter()
                            .map(|dependency| (&dependency.origin, false)),
                    );
                    continue;
                }
                let source = match origin {
                    DescriptorStoredOrigin::OwnerBacking(query) => {
                        // The hidden owner keeps the loan alive. The actual
                        // spatial origin comes from its checked preparation.
                        pending.push((&query.owner, false));
                        continue;
                    }
                    DescriptorStoredOrigin::Invocation { .. }
                    | DescriptorStoredOrigin::Literal { .. }
                    | DescriptorStoredOrigin::Empty
                    | DescriptorStoredOrigin::Carried { .. }
                    | DescriptorStoredOrigin::Provider(_)
                    | DescriptorStoredOrigin::ProducedContents(_)
                    | DescriptorStoredOrigin::AccessFormation { .. }
                    | DescriptorStoredOrigin::NativeAddress { .. } => {
                        continue;
                    }
                    DescriptorStoredOrigin::IncomingSlot { position, path } => {
                        let Some(source) = call
                            .arguments
                            .get(*position)
                            .ok_or_else(incomplete_step)?
                            .as_ref()
                        else {
                            let mut query = call
                                .argument_contents
                                .get(*position)
                                .and_then(Option::as_ref)
                                .ok_or_else(incomplete_step)?
                                .clone();
                            query
                                .steps
                                .extend(path.iter().cloned().map(DescriptorContentsStep::Address));
                            step.inputs.push((Some(query.observation()), None));
                            step.may_escape = true;
                            continue;
                        };
                        let mut source = source.clone();
                        source.path.extend_from_slice(path);
                        source
                    }
                    DescriptorStoredOrigin::IncomingContents {
                        position, steps, ..
                    } => {
                        let mut query = call
                            .argument_contents
                            .get(*position)
                            .and_then(Option::as_ref)
                            .ok_or_else(incomplete_step)?
                            .clone();
                        query.steps.extend_from_slice(steps);
                        step.inputs.push((Some(query.observation()), None));
                        step.may_escape = true;
                        continue;
                    }
                    DescriptorStoredOrigin::Parameter {
                        position,
                        projection,
                    } => {
                        let Some(source) = call
                            .arguments
                            .get(*position)
                            .ok_or_else(incomplete_step)?
                            .as_ref()
                        else {
                            let query = call
                                .argument_contents
                                .get(*position)
                                .and_then(Option::as_ref)
                                .ok_or_else(incomplete_step)?;
                            step.inputs.push((Some(query.observation()), None));
                            step.may_escape = true;
                            continue;
                        };
                        let mut source = source.clone();
                        if !projection.path.is_empty() {
                            let root_type = *machine
                                .place_types
                                .get(&source.root)
                                .ok_or_else(incomplete_step)?;
                            let mut spelling =
                                descriptor_path(self.replay.types, root_type, &source.path)
                                    .ok_or_else(incomplete_step)?;
                            spelling.extend_from_slice(&projection.path);
                            let types = self.replay.types;
                            if let Some(home) =
                                descriptor_location(types, source.root, root_type, &spelling, None)
                            {
                                source = home;
                            } else {
                                // An element of a view lives in its backing storage.
                                // Keep the lending descriptor live without treating
                                // its header as the returned element's address.
                                let segments = crate::resolved_structural_path(
                                    types.iter(),
                                    root_type,
                                    &spelling,
                                )
                                .map_err(|_| incomplete_step())?;
                                let element =
                                    crate::descriptor_lifetimes::view_element_descriptor_prefix(
                                        types, root_type, &segments,
                                    )
                                    .map_err(|_| incomplete_step())?
                                    .ok_or_else(incomplete_step)?;
                                let descriptor =
                                    DescriptorLocation::captured(source.root, &segments[..element])
                                        .ok_or_else(incomplete_step)?;
                                step.derivations
                                    .push((canonical(&descriptor)?, destination.clone()));
                                continue;
                            }
                        }
                        source
                    }
                };
                let pair = (canonical(&source)?, destination.clone());
                if spatial
                    && matches!(origin, DescriptorStoredOrigin::Parameter { .. })
                    && residence_rules.is_some()
                    && let Some(referent_at) = pair
                        .0
                        .path
                        .iter()
                        .position(|segment| matches!(segment, DescriptorPathSegment::Referent))
                {
                    // When canonicalization cannot resolve past a `Referent`
                    // (for example, a reference to a runtime-indexed element),
                    // the call derives from the lending descriptor's address
                    // rather than capturing new inline storage from the
                    // reference place itself.
                    let descriptor = DescriptorLocation {
                        root: pair.0.root,
                        path: pair.0.path[..referent_at].to_vec(),
                    };
                    step.derivations.push((descriptor, destination.clone()));
                    continue;
                }
                if spatial
                    && matches!(origin, DescriptorStoredOrigin::Parameter { .. })
                    && let Some(rules) = residence_rules.as_deref_mut()
                {
                    let source_type = descriptor_location_type(
                        self.replay.types,
                        *machine
                            .place_types
                            .get(&pair.0.root)
                            .ok_or_else(incomplete_step)?,
                        &pair.0.path,
                    )
                    .ok_or_else(incomplete_step)?;
                    if !DescriptorSlotKind::Views.is_slot(self.replay.types, source_type) {
                        rules
                            .captures
                            .insert((position, pair.0.clone(), pair.1.clone()));
                    }
                }
                step.derivations.push(pair.clone());
                if spatial
                    && strong
                    && match origin {
                        DescriptorStoredOrigin::Parameter { projection, .. } => {
                            // Descriptor permission follows its exact
                            // original input even when a representation
                            // view forgets element addresses. That does
                            // not recover geometry or authorize a
                            // different field. A reference to parameter
                            // storage still needs its retained call loan.
                            let transfers_authority = match self.replay.slot_kind {
                                DescriptorSlotKind::References => false,
                                DescriptorSlotKind::BorrowedStorage => {
                                    let root = *machine
                                        .place_types
                                        .get(&destination.root)
                                        .ok_or_else(incomplete_step)?;
                                    let leaf = self
                                        .replay
                                        .type_index
                                        .descriptor_location_type(root, &destination.path);
                                    !leaf.is_some_and(|ty| {
                                        DescriptorSlotKind::References
                                            .is_slot(self.replay.types, ty)
                                    })
                                }
                                DescriptorSlotKind::Views | DescriptorSlotKind::AccessOrigins => {
                                    true
                                }
                            };
                            transfers_authority
                                && !projection.upgraded_mutability
                                && projection.original_descriptor_path().is_some()
                                && !projection.indirect
                                && projection.window.is_none()
                                && projection.captured_at.is_none()
                        }
                        DescriptorStoredOrigin::IncomingSlot { .. } => true,
                        _ => false,
                    }
                {
                    step.authority_derivations.push(pair);
                }
            }
        }
        if !strong_outputs.is_empty() {
            let aliases = before.slots.aliases(&strong_outputs, |location| {
                self.replay
                    .canonical_storage(machine, before, location, None)
            });
            step.definitions.extend(strong_outputs);
            step.definitions.extend(aliases);
            step.definitions.sort_unstable();
            step.definitions.dedup();
        }
        Ok(())
    }
}
