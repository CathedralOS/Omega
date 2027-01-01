// Runs per-machine forward membership dataflow over borrowed-storage descriptor graphs to check call preconditions, termination premises, normal-return promises, and `MembershipTest` queries.

use crate::descriptor_lifetimes::DescriptorSteps;
use std::borrow::Cow;
use std::hash::BuildHasher;

use crate::machine_arena::ReusableArena;
use arena::BuildIndexHasher;

use super::*;

enum PositionSlot<V> {
    Empty,
    Tombstone,
    Occupied(DescriptorPosition, V),
}

struct PositionMap<V> {
    slots: Vec<PositionSlot<V>>, // Power-of-two open-addressed linear-probing table.
    len: usize,                  // Count of `Occupied` entries.
    filled: usize, // Count of `Occupied` + `Tombstone` slots; triggers rehash at 70% load.
}

impl<V> Default for PositionMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> PositionMap<V> {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            filled: 0,
        }
    }

    fn clear(&mut self) {
        if self.filled > 0 {
            for slot in &mut self.slots {
                *slot = PositionSlot::Empty;
            }
            self.len = 0;
            self.filled = 0;
        }
    }

    fn trim_oversized(&mut self, max_slots: usize) {
        self.clear();
        if self.slots.capacity() > max_slots {
            self.slots = Vec::new();
        }
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.len
    }

    fn hash_key(key: DescriptorPosition) -> usize {
        BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self) {
        let target_len = if self.len * 2 >= self.slots.len() {
            (self.slots.len() * 2).max(16)
        } else {
            self.slots.len().max(16)
        };
        let old = std::mem::replace(
            &mut self.slots,
            (0..target_len).map(|_| PositionSlot::Empty).collect(),
        );
        self.len = 0;
        self.filled = 0;
        let mask = target_len - 1;
        for slot in old {
            if let PositionSlot::Occupied(key, value) = slot {
                let mut index = Self::hash_key(key) & mask;
                loop {
                    if matches!(self.slots[index], PositionSlot::Empty) {
                        self.slots[index] = PositionSlot::Occupied(key, value);
                        self.len += 1;
                        self.filled += 1;
                        break;
                    }
                    index = (index + 1) & mask;
                }
            }
        }
    }

    fn get(&self, key: &DescriptorPosition) -> Option<&V> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(*key) & mask;
        loop {
            match &self.slots[index] {
                PositionSlot::Empty => return None,
                PositionSlot::Tombstone => {}
                PositionSlot::Occupied(existing, value) if existing == key => return Some(value),
                PositionSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }

    fn get_mut(&mut self, key: &DescriptorPosition) -> Option<&mut V> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(*key) & mask;
        loop {
            match &self.slots[index] {
                PositionSlot::Empty => return None,
                PositionSlot::Tombstone => {}
                PositionSlot::Occupied(existing, _) if existing == key => {
                    if let PositionSlot::Occupied(_, value) = &mut self.slots[index] {
                        return Some(value);
                    }
                    unreachable!("checked occupied slot");
                }
                PositionSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }

    fn insert(&mut self, key: DescriptorPosition, value: V) {
        // Integer 70% load check avoids floating-point division on every insert.
        if self.slots.is_empty() || (self.filled + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(key) & mask;
        let mut first_tombstone = None;
        loop {
            match &mut self.slots[index] {
                PositionSlot::Empty => {
                    let target = first_tombstone.unwrap_or(index);
                    if first_tombstone.is_none() {
                        self.filled += 1;
                    }
                    self.slots[target] = PositionSlot::Occupied(key, value);
                    self.len += 1;
                    return;
                }
                PositionSlot::Tombstone => {
                    if first_tombstone.is_none() {
                        first_tombstone = Some(index);
                    }
                }
                PositionSlot::Occupied(existing, existing_value) if *existing == key => {
                    *existing_value = value;
                    return;
                }
                PositionSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }

    fn remove(&mut self, key: &DescriptorPosition) -> Option<V> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(*key) & mask;
        loop {
            match &self.slots[index] {
                PositionSlot::Empty => return None,
                PositionSlot::Tombstone => {}
                PositionSlot::Occupied(existing, _) if existing == key => {
                    let old = std::mem::replace(&mut self.slots[index], PositionSlot::Tombstone);
                    self.len -= 1;
                    if let PositionSlot::Occupied(_, value) = old {
                        return Some(value);
                    }
                    unreachable!("checked occupied slot");
                }
                PositionSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }

    fn values(&self) -> impl Iterator<Item = &V> {
        self.slots.iter().filter_map(|slot| match slot {
            PositionSlot::Occupied(_, value) => Some(value),
            PositionSlot::Empty | PositionSlot::Tombstone => None,
        })
    }

    fn entries(&self) -> impl Iterator<Item = (DescriptorPosition, &V)> {
        self.slots.iter().filter_map(|slot| match slot {
            PositionSlot::Occupied(key, value) => Some((*key, value)),
            PositionSlot::Empty | PositionSlot::Tombstone => None,
        })
    }
}

#[derive(Default)]
struct PendingPositions {
    heap: std::collections::BinaryHeap<std::cmp::Reverse<DescriptorPosition>>, // Min-heap by `(block, ordinal)` so earlier program points settle first.
    queued: PositionMap<()>, // Deduplicates pending positions so each cut is queued at most once.
}

impl PendingPositions {
    #[cfg(test)]
    fn with_entry(entry: DescriptorPosition) -> Self {
        let mut pending = Self {
            heap: std::collections::BinaryHeap::with_capacity(8),
            queued: PositionMap::new(),
        };
        pending.insert(entry);
        pending
    }

    fn clear(&mut self) {
        self.heap.clear();
        self.queued.clear();
    }

    fn reset_with_entry(&mut self, entry: DescriptorPosition) {
        self.clear();
        self.insert(entry);
    }

    fn trim_oversized(&mut self, max_slots: usize) {
        self.clear();
        if self.heap.capacity() > max_slots {
            self.heap = std::collections::BinaryHeap::new();
        }
        self.queued.trim_oversized(max_slots);
    }

    fn insert(&mut self, position: DescriptorPosition) {
        if self.queued.get(&position).is_none() {
            self.queued.insert(position, ());
            self.heap.push(std::cmp::Reverse(position));
        }
    }

    fn pop_first(&mut self) -> Option<DescriptorPosition> {
        let std::cmp::Reverse(position) = self.heap.pop()?;
        self.queued.remove(&position);
        Some(position)
    }
}

/// Reusable per-machine buffers for membership dataflow, pooled in
/// `MachineSemanticArena` so per-machine maps and worklists stay warm across
/// all machines without repeated heap allocation.
#[derive(Default)]
struct MembershipArena {
    events: PositionMap<Event>,
    arrivals: PositionMap<Vec<Fact>>,
    returns: PositionMap<SubjectBinding>,
    before: PositionMap<Facts>,
    completed: PositionMap<bool>,
    unsatisfied_calls: PositionMap<Option<CallSite>>,
    pending: PendingPositions,
    declarations: Vec<(PlaceId, Fact)>,
    entries: Vec<semantic_vocabulary::BlockId>,
    joins: Vec<DescriptorPosition>,
    edge_facts: Vec<(DescriptorPosition, Option<Facts>)>,
    goals: Vec<Fact>,
    transfers: Vec<(DescriptorLocation, DescriptorLocation)>,
}

const MEMBERSHIP_ARENA_RETENTION_LIMIT: usize = 4_096;

impl crate::machine_arena::ReusableArena for MembershipArena {
    fn reset(&mut self) {
        self.events.clear();
        self.arrivals.clear();
        self.returns.clear();
        self.before.clear();
        self.completed.clear();
        self.unsatisfied_calls.clear();
        self.pending.clear();
        self.declarations.clear();
        self.entries.clear();
        self.joins.clear();
        self.edge_facts.clear();
        self.goals.clear();
        self.transfers.clear();
    }

    fn trim_oversized(&mut self) {
        self.events.trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.arrivals
            .trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.returns
            .trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.before.trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.completed
            .trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.unsatisfied_calls
            .trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.pending
            .trim_oversized(MEMBERSHIP_ARENA_RETENTION_LIMIT);
        self.declarations.clear();
        if self.declarations.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.declarations = Vec::new();
        }
        self.entries.clear();
        if self.entries.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.entries = Vec::new();
        }
        self.joins.clear();
        if self.joins.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.joins = Vec::new();
        }
        self.edge_facts.clear();
        if self.edge_facts.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.edge_facts = Vec::new();
        }
        self.goals.clear();
        if self.goals.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.goals = Vec::new();
        }
        self.transfers.clear();
        if self.transfers.capacity() > MEMBERSHIP_ARENA_RETENTION_LIMIT {
            self.transfers = Vec::new();
        }
    }
}

thread_local! {
    static MEMBERSHIP_ARENA_POOL: std::cell::RefCell<Vec<MembershipArena>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = MEMBERSHIP_ARENA_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

/// Prepared once for a module's qualification judgment. These are checking
/// facts, not declared defaults or runtime custody owners.
#[derive(Default)]
pub(crate) struct MembershipFacts {
    pub(super) machines: Vec<MachineMembershipFacts>,
}

/// The membership facts that the scalar qualification check proved for one
/// module's checked bodies. The structural check of the same bodies reads
/// them rather than replaying every body again. They borrow the module they
/// were proved from, so it cannot change while they are kept.
pub struct BodyMemberships<'m> {
    module: &'m TerminalModule,
    facts: MembershipFacts,
}

impl<'m> BodyMemberships<'m> {
    pub(crate) fn new(module: &'m TerminalModule, facts: MembershipFacts) -> Self {
        Self { module, facts }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn facts(&self) -> &MembershipFacts {
        &self.facts
    }
}

pub(super) struct MachineMembershipFacts {
    pub(super) machine: MachineId,
    #[cfg(test)]
    pub(super) peak_incoming_states: usize,
    pub(super) before: Vec<(DescriptorPosition, Facts)>, // Sorted by `DescriptorPosition`; retained only at observed edges and test points.
    edges: Vec<(EdgeId, DescriptorPosition)>, // Sorted by `EdgeId`, mapping each terminator edge to its terminator cut.
    cast_sources: Vec<CastMembershipSource>, // Sorted by `(edge, argument_ordinal, referent)` for `structural_on_edge`.
}

pub(super) struct CastMembershipSource {
    key: (EdgeId, u32, bool),
    location: Option<DescriptorLocation>,
}

impl MachineMembershipFacts {
    pub(super) fn edge_position(&self, edge: EdgeId) -> Option<DescriptorPosition> {
        self.edges
            .binary_search_by_key(&edge, |(id, _)| *id)
            .ok()
            .map(|index| self.edges[index].1)
    }

    pub(super) fn on_edge(&self, edge: EdgeId) -> Option<&Facts> {
        let position = self.edge_position(edge)?;
        self.before
            .binary_search_by_key(&position, |(position, _)| *position)
            .ok()
            .map(|index| &self.before[index].1)
    }
}

impl MembershipFacts {
    pub(super) fn machine(&self, id: MachineId) -> Option<&MachineMembershipFacts> {
        self.machines
            .binary_search_by_key(&id, |facts| facts.machine)
            .ok()
            .map(|index| &self.machines[index])
    }

    /// A missing program point has no observation from which to blame a cast.
    pub(crate) fn scalar_on_edge(
        &self,
        module: &TerminalModule,
        machine: MachineId,
        edge: EdgeId,
        value: ValueId,
        domain: ScalarDomainId,
    ) -> Option<bool> {
        let facts = self.machine(machine)?.on_edge(edge)?;
        Some(facts.proves(
            module,
            &Fact {
                subject: Subject::Value(value),
                domain: Domain::Scalar(domain),
            },
        ))
    }

    pub(crate) fn structural_on_edge(
        &self,
        module: &TerminalModule,
        change: &terminal_psi::StructuralQualificationChange,
        referent: bool,
        domain: StructuralDomainId,
    ) -> Option<bool> {
        let machine = self.machine(change.machine)?;
        let key = (change.edge, change.argument_ordinal, referent);
        let index = machine
            .cast_sources
            .binary_search_by_key(&key, |source| source.key)
            .ok()?;
        let location = machine.cast_sources[index].location.as_ref()?;
        let facts = machine.on_edge(change.edge)?;
        Some(facts.proves(
            module,
            &Fact {
                subject: Subject::Storage {
                    version: ContentPlaceVersion::Current,
                    location: location.clone(),
                },
                domain: Domain::Structural(domain),
            },
        ))
    }
}

pub(super) fn declared_roots<'a>(
    rows: impl IntoIterator<Item = &'a Fact>,
    roots: &mut Vec<(PlaceId, Fact)>,
) {
    // Whole-value and non-case field declarations are already introduced at
    // their definition site and must stay invalidated after a write or opaque
    // call. Only sum-case payload declarations (which `observe` skips until
    // the active case is established) are deferred for `observed_defaults`.
    for fact in rows {
        if let Subject::Storage { location, .. } = &fact.subject
            && location
                .path
                .iter()
                .any(|step| matches!(step, DescriptorPathSegment::Case(_)))
        {
            roots.push((location.root, fact.clone()));
        }
    }
}

pub(super) fn observed_defaults(
    module: &TerminalModule,
    machine: &TerminalMachine,
    storage: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    location: &DescriptorLocation,
    declarations: &[(PlaceId, Fact)],
    state: &mut Facts,
) {
    if declarations.is_empty() {
        return;
    }
    let first = declarations.partition_point(|(root, _)| *root < location.root);
    let end = declarations.partition_point(|(root, _)| *root <= location.root);
    if first == end {
        return;
    }
    introduce(module, machine, storage, position, declarations[first..end].iter().filter(|(_, fact)| {
        matches!(&fact.subject, Subject::Storage { location: subject, .. } if location.contains(subject))
    }).map(|(_, fact)| fact.clone()), state);
}

pub(super) fn returned_binding(
    module: &TerminalModule,
    machine: &TerminalMachine,
    terminator: &terminal_psi::Terminator,
    inhabitation: &mut Option<crate::inhabitation::Inhabitation>,
) -> Judged<Option<SubjectBinding>> {
    Ok(match (terminator, &machine.result) {
        (
            terminal_psi::Terminator::Return { value, .. },
            terminal_psi::TerminalMachineResult::Scalar(result),
        ) => Some(SubjectBinding::Scalar {
            formal: result.id,
            carrier: result.scalar_type,
            actual: *value,
        }),
        (
            terminal_psi::Terminator::ReturnStructural { source, .. },
            terminal_psi::TerminalMachineResult::Structural(result),
        ) if machine.structural_place_type(*source) == Some(result.structural_type) => {
            Some(SubjectBinding::Structural {
                formal: result.place,
                carrier: result.structural_type,
                actual: DescriptorLocation::whole(*source),
            })
        }
        (
            terminal_psi::Terminator::ReturnUnit { .. },
            terminal_psi::TerminalMachineResult::Unit,
        ) => Some(SubjectBinding::Unit),
        (terminal_psi::Terminator::ReturnStructural { .. }, _) => {
            // Match `ReturnSources::validate_return`: an owned `ProvedEmpty`
            // value ends control without completing normally with the declared
            // result type.
            let query = match inhabitation {
                Some(query) => query,
                None => inhabitation.insert(
                    crate::inhabitation::Inhabitation::prepare(
                        &crate::inhabitation::TerminalContracts::from_slice(
                            &module.types.structural_types,
                        ),
                    )
                    .map_err(|_| {
                        unavailable(
                            machine.id,
                            "membership completion has no valid inhabitation table",
                        )
                    })?,
                ),
            };
            let uninhabited = crate::normal_completion::ReturnSources::new(machine)
                .and_then(|sources| sources.is_uninhabited_return(terminator, query))
                .map_err(|detail| unavailable(machine.id, detail))?;
            if uninhabited {
                None
            } else {
                return Err(unavailable(
                    machine.id,
                    "membership completion differs from its declared result",
                ));
            }
        }
        (
            terminal_psi::Terminator::Return { .. } | terminal_psi::Terminator::ReturnUnit { .. },
            _,
        ) => {
            return Err(unavailable(
                machine.id,
                "membership completion differs from its declared result",
            ));
        }
        _ => None,
    })
}

/// A return captures the value before cleanup. Its own image moves to the
/// result, while contained references keep depending on their original storage.
pub(super) fn capture_return(state: &mut Facts, source: &SubjectBinding) {
    let SubjectBinding::Structural { actual: source, .. } = source else {
        return;
    };
    let first = Fact {
        subject: Subject::Storage {
            version: ContentPlaceVersion::Current,
            location: source.clone(),
        },
        domain: Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one")),
    };
    for (_, dependencies) in state
        .range_from_mut(&first)
        .iter_mut()
        .take_while(|(fact, _)| {
            matches!(
                &fact.subject,
                Subject::Storage {
                    version: ContentPlaceVersion::Current,
                    location,
                } if source.contains(location)
            )
        })
    {
        if let Some(dependencies) = dependencies {
            dependencies.retain(|dependency| !matches!(dependency, Dependency::ValueImage(location) if source.contains(location)));
        }
    }
}

#[cfg(test)]
pub(crate) fn analyze(module: &TerminalModule) -> Judged<MembershipFacts> {
    analyze_from(&DescriptorRowSource::new(module))
}

/// `analyze`, reading the reference rows from `rows`.
pub(crate) fn analyze_from(rows: &DescriptorRowSource<'_, '_>) -> Judged<MembershipFacts> {
    let bodies = rows
        .module()
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    analyze_bodies_from(rows, &bodies)
}

/// Check every header, but prove normal completion only for these exact bodies.
/// A check form retains abstract requirements as callable contracts, not bodies.
pub(crate) fn analyze_bodies(
    module: &TerminalModule,
    bodies: &[MachineId],
) -> Judged<MembershipFacts> {
    analyze_bodies_from(&DescriptorRowSource::new(module), bodies)
}

/// `analyze_bodies`, reading the reference rows from `rows`.
pub(crate) fn analyze_bodies_from(
    rows: &DescriptorRowSource<'_, '_>,
    bodies: &[MachineId],
) -> Judged<MembershipFacts> {
    analyze_observations(rows, bodies, &[], &mut [], true, None)
}

/// Nominal provenance of an exact completed operand at one position. A
/// membership test reads that provenance without introducing a qualification.
pub enum TestedMembership {
    Scalar {
        value: ValueId,
        domain: ScalarDomainId,
    },
    Structural {
        place: DescriptorLocation,
        domain: StructuralDomainId,
    },
}

pub struct MembershipTest {
    pub position: DescriptorPosition,
    pub subject: TestedMembership,
}

pub(crate) struct PreparedMembershipHeaders {
    has_input_memberships: bool,
    has_result_memberships: bool,
    promises: Box<[(MachineId, ReturnPromise)]>,
}

pub(crate) fn prepare_membership_headers(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
) -> Judged<PreparedMembershipHeaders> {
    let contracts = module
        .machines
        .iter()
        .map(|machine| &machine.contract)
        .chain(&module.execution.declaration_contracts)
        .chain(
            module
                .execution
                .callables
                .contracts
                .iter()
                .map(|callable| &callable.proof),
        );
    // Progress premises are judged like input memberships: each call binds
    // them to its actual arguments and the caller's facts must cover them.
    let has_progress_premises = contracts
        .clone()
        .any(|contract| !contract.termination_premises.is_empty());
    let headers = contracts
        .map(|contract| (&contract.membership_requires, &contract.membership_ensures))
        .chain(
            module
                .interfaces
                .boundary_machines
                .iter()
                .map(|boundary| (&boundary.membership_requires, &boundary.membership_ensures)),
        );
    let (has_input_memberships, has_result_memberships) = headers.fold(
        (has_progress_premises, false),
        |(inputs, outputs), (requires, ensures)| {
            (
                inputs || !requires.is_empty(),
                outputs || !ensures.is_empty(),
            )
        },
    );
    let promises = if has_result_memberships || has_input_memberships {
        validate_headers(module, type_index)?;
        prepare_promises(module, type_index)?.into_boxed_slice()
    } else {
        Box::new([])
    };
    Ok(PreparedMembershipHeaders {
        has_input_memberships,
        has_result_memberships,
        promises,
    })
}

/// Answer the body's tests together using the same dataflow that checks
/// cast provenance and normal-result membership. Answers retain source order.
/// The reference rows come from the module's shared analyses, so testing
/// several bodies adapts each reached body once.
pub fn test_memberships_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: MachineId,
    tests: &[MembershipTest],
) -> Result<Vec<bool>, &'static str> {
    if tests.is_empty() {
        return Ok(Vec::new());
    }
    let mut answers = vec![false; tests.len()];
    analyze_observations(
        &DescriptorRowSource::of(analyses),
        &[machine],
        tests,
        &mut answers,
        false,
        None,
    )
    .map_err(|error| error.detail)?;
    Ok(answers)
}

/// Like [`test_memberships_in`], reusing an already-prepared borrowed-storage
/// closure and analysis handle when `machine` is present in `rows`.
pub fn test_memberships_in_storage(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: MachineId,
    tests: &[MembershipTest],
    rows: &crate::module_analyses::DescriptorRows<'_>,
    storage: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Result<Vec<bool>, &'static str> {
    if tests.is_empty() {
        return Ok(Vec::new());
    }
    let mut answers = vec![false; tests.len()];
    analyze_observations(
        &DescriptorRowSource::of(analyses),
        &[machine],
        tests,
        &mut answers,
        false,
        Some((rows, storage)),
    )
    .map_err(|error| error.detail)?;
    Ok(answers)
}

pub(super) fn analyze_observations(
    rows: &DescriptorRowSource<'_, '_>,
    bodies: &[MachineId],
    tests: &[MembershipTest],
    answers: &mut [bool],
    collect_facts: bool,
    provided_storage: Option<(
        &crate::module_analyses::DescriptorRows<'_>,
        &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    )>,
) -> Judged<MembershipFacts> {
    use crate::descriptor_results::{DescriptorAnalysis, DescriptorSlotKind};
    let module = rows.module();
    let result = MembershipFacts::default();
    let type_index = rows.type_index();
    let owned_headers;
    let headers = if let Ok(analyses) = rows.analyses() {
        analyses.membership_headers().map_err(Clone::clone)?
    } else {
        owned_headers = prepare_membership_headers(module, type_index)?;
        &owned_headers
    };
    let has_input_memberships = headers.has_input_memberships;
    let has_result_memberships = headers.has_result_memberships;
    let promises = headers.promises.as_ref();
    if has_result_memberships || has_input_memberships {
        if let Ok(analyses) = rows.analyses() {
            if bodies
                .iter()
                .any(|id| analyses.machine_slots().slot(*id).is_none())
            {
                return Err(unavailable(
                    None,
                    "membership checking names an absent body",
                ));
            }
        } else {
            let mut declared = module
                .machines
                .iter()
                .map(|machine| machine.id)
                .collect::<Vec<_>>();
            if !declared.is_sorted_by(|left, right| left < right) {
                declared.sort_unstable();
                declared.dedup();
            }
            if bodies.iter().any(|id| declared.binary_search(id).is_err()) {
                return Err(unavailable(
                    None,
                    "membership checking names an absent body",
                ));
            }
        }
    }
    // A forwarded scalar completion can use an incoming membership. The
    // other scalar completion origins use their route or predicate directly.
    // Structural changes, executable tests and normal-result promises have
    // their own observation sites.
    let mut bodies = bodies.to_vec();
    if !bodies.is_sorted_by(|left, right| left < right) {
        bodies.sort_unstable();
        bodies.dedup();
    }
    if tests.is_empty() {
        let catalog = &module.types.scalar_qualifications;
        let mut observed = catalog
            .returns
            .iter()
            .filter(|row| {
                matches!(row.site, terminal_psi::ScalarReturnSite::Completion { .. })
                    && row
                        .origins
                        .contains(&terminal_psi::ScalarReturnOrigin::Forwarded)
            })
            .map(|row| row.machine)
            .chain(
                module
                    .types
                    .structural_qualification_changes
                    .iter()
                    .map(|row| row.machine),
            )
            .chain(promises.iter().map(|(machine, _)| *machine))
            .collect::<Vec<_>>();
        // A scalar successor checks a known prerequisite list against its
        // displayed domains. Only an opaque prerequisite can ask whether the
        // incoming value already carries the membership.
        let mut opaque_domains = catalog
            .domains
            .iter()
            .filter(|domain| domain.required_memberships.is_none())
            .map(|domain| domain.id)
            .collect::<Vec<_>>();
        if !opaque_domains.is_sorted_by(|left, right| left < right) {
            opaque_domains.sort_unstable();
            opaque_domains.dedup();
        }
        if !opaque_domains.is_empty() {
            let mut opaque_sets = catalog
                .sets
                .iter()
                .filter(|set| {
                    set.domains
                        .iter()
                        .any(|id| opaque_domains.binary_search(id).is_ok())
                })
                .map(|set| set.id)
                .collect::<Vec<_>>();
            if !opaque_sets.is_sorted_by(|left, right| left < right) {
                opaque_sets.sort_unstable();
                opaque_sets.dedup();
            }
            observed.extend(module.machines.iter().filter_map(|machine| {
                machine
                    .block_parameters()
                    .any(|parameter| opaque_sets.binary_search(&parameter.qualifications).is_ok())
                    .then_some(machine.id)
            }));
        }
        if has_input_memberships {
            for machine in &module.machines {
                let required = machine.module_invocations().any(|call| {
                    module
                        .invocation_machine_contract(
                            call.inputs.callee,
                            call.inputs.required_contract,
                        )
                        .is_some_and(|header| {
                            !header.membership_requires.is_empty()
                                || !header.termination_premises.is_empty()
                        })
                }) || machine.boundary_invocations().any(|call| {
                    module
                        .boundary_machine(call.boundary)
                        .is_some_and(|boundary| !boundary.membership_requires.is_empty())
                }) || machine.callable_invocations().any(|call| {
                    module
                        .execution
                        .callables
                        .contract(call.inputs.contract)
                        .is_some_and(|contract| {
                            !contract.proof.membership_requires.is_empty()
                                || !contract.proof.termination_premises.is_empty()
                        })
                });
                if required {
                    observed.push(machine.id);
                }
            }
        }
        if !observed.is_sorted_by(|left, right| left < right) {
            observed.sort_unstable();
            observed.dedup();
        }
        // Both `bodies` and `observed` are strictly ascending: intersect in
        // place with a single linear two-pointer compaction pass.
        let mut observed_cursor = 0usize;
        let mut write_cursor = 0usize;
        for read_cursor in 0..bodies.len() {
            let body_id = bodies[read_cursor];
            while observed_cursor < observed.len() && observed[observed_cursor] < body_id {
                observed_cursor += 1;
            }
            if observed_cursor < observed.len() && observed[observed_cursor] == body_id {
                bodies[write_cursor] = body_id;
                write_cursor += 1;
            }
        }
        bodies.truncate(write_cursor);
    }
    if bodies.is_empty() {
        return Ok(result);
    }
    match provided_storage {
        Some((provided_rows, provided_analysis))
            if bodies
                .iter()
                .all(|body_id| provided_rows.view().unique(*body_id).is_some()) =>
        {
            analyze_observations_in_storage(
                module,
                type_index,
                rows.analyses().ok(),
                promises,
                &bodies,
                tests,
                answers,
                collect_facts,
                provided_rows,
                provided_analysis,
                false,
                result,
            )
        }
        _ => {
            // The descriptor builder follows calls from exactly these bodies, so a
            // callee's returned storage and writes still constrain its caller.
            let owned_graphs = rows
                .closure(DescriptorSlotKind::BorrowedStorage, bodies.iter().copied())
                .map_err(|_| {
                    unavailable(
                        None,
                        "runtime membership has no complete storage transfer graph",
                    )
                })?;
            let mut owned_storage = if let Ok(analyses) = rows.analyses() {
                analyses.analysis(DescriptorSlotKind::BorrowedStorage, &owned_graphs)
            } else {
                DescriptorAnalysis::with_borrowed_storage_slots_indexed(
                    &module.types.structural_types,
                    type_index,
                    &owned_graphs,
                )
            };
            analyze_observations_in_storage(
                module,
                type_index,
                rows.analyses().ok(),
                promises,
                &bodies,
                tests,
                answers,
                collect_facts,
                &owned_graphs,
                &mut owned_storage,
                true,
                result,
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_observations_in_storage(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    analyses_opt: Option<&crate::ModuleAnalyses<'_>>,
    promises: &[(MachineId, ReturnPromise)],
    bodies: &[MachineId],
    tests: &[MembershipTest],
    answers: &mut [bool],
    collect_facts: bool,
    graphs_ref: &crate::module_analyses::DescriptorRows<'_>,
    storage: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    owns_storage: bool,
    mut result: MembershipFacts,
) -> Judged<MembershipFacts> {
    let graphs_view = graphs_ref.view();
    let sorted_slice: Option<Vec<&crate::descriptor_results::DescriptorMachine>> =
        if let Some(slice) = graphs_view.as_slice() {
            let mut graphs_by_id: Vec<_> = slice.iter().collect();
            if !graphs_by_id.is_sorted_by_key(|graph| graph.id) {
                graphs_by_id.sort_unstable_by_key(|graph| graph.id);
            }
            if graphs_by_id.windows(2).any(|pair| pair[0].id == pair[1].id) {
                return Err(unavailable(
                    None,
                    "runtime membership has duplicate machine storage graphs",
                ));
            }
            let mut graph_cursor = 0usize;
            for &body_id in bodies {
                while graph_cursor < graphs_by_id.len() && graphs_by_id[graph_cursor].id < body_id {
                    graph_cursor += 1;
                }
                if graph_cursor == graphs_by_id.len() || graphs_by_id[graph_cursor].id != body_id {
                    return Err(unavailable(
                        None,
                        "membership checking names an absent body",
                    ));
                }
            }
            Some(graphs_by_id)
        } else {
            for &body_id in bodies {
                if graphs_view.unique(body_id).is_none() {
                    return Err(unavailable(
                        None,
                        "membership checking names an absent body",
                    ));
                }
            }
            None
        };
    let changes_by_machine: Vec<&terminal_psi::StructuralQualificationChange> = if collect_facts {
        let mut list: Vec<&terminal_psi::StructuralQualificationChange> = module
            .types
            .structural_qualification_changes
            .iter()
            .collect();
        if !list.is_sorted_by_key(|change| change.machine) {
            list.sort_by_key(|change| change.machine);
        }
        list
    } else {
        Vec::new()
    };
    let mut inhabitation = None;
    let mut membership_arena =
        crate::machine_arena::MachineSemanticArena::acquire(&MEMBERSHIP_ARENA_POOL);
    for &body_id in bodies {
        let Some(machine) = (match analyses_opt {
            Some(analyses) => analyses
                .machine_slots()
                .slot(body_id)
                .and_then(|slot| module.machines.get(slot)),
            None => module.machine(body_id),
        }) else {
            continue;
        };
        let graph = match &sorted_slice {
            Some(graphs_by_id) => graphs_by_id
                .binary_search_by_key(&machine.id, |graph| graph.id)
                .ok()
                .map(|index| graphs_by_id[index]),
            None => graphs_view.unique(machine.id),
        }
        .ok_or_else(|| {
            unavailable(
                machine.id,
                "runtime membership lost its machine's storage graph",
            )
        })?;
        let flow = storage.flow_arc(machine.id).map_err(|_| {
            unavailable(
                machine.id,
                "runtime membership storage aliases could not be resolved",
            )
        })?;
        let mut machine_facts = MachineMembershipFacts {
            machine: machine.id,
            #[cfg(test)]
            peak_incoming_states: 0,
            before: Vec::new(),
            edges: Vec::new(),
            cast_sources: Vec::new(),
        };
        membership_arena.reset();
        let MembershipArena {
            events,
            arrivals,
            returns,
            before,
            completed,
            unsatisfied_calls,
            pending,
            declarations,
            entries,
            joins,
            edge_facts,
            goals,
            transfers,
        } = &mut *membership_arena;
        // Only block entries can receive multiple edges. Count the initial
        // call as an arrival so a back edge also meets the entry facts.
        entries.push(machine.entry);
        let entry_seed = seed_entry(module, type_index, machine)?;
        declared_roots(&entry_seed, declarations);
        for block in &machine.blocks {
            let mut declared = scalar_declarations(module, &block.parameters)?;
            declared.extend(parameter_declarations(
                type_index,
                machine.id,
                &block.structural_parameters,
            )?);
            declared_roots(&declared, declarations);
            if !declared.is_empty() {
                arrivals.insert((block.id, 0), declared);
            }
            for (ordinal, operation) in block.operations.iter().enumerate() {
                let ordinal = u32::try_from(ordinal).map_err(|_| {
                    unavailable(machine.id, "membership operation ordinal overflow")
                })?;
                let event = operation_event(module, type_index, machine, operation)?;
                declared_roots(&event.declared, declarations);
                if !event.required.is_empty()
                    || !event.premises.is_empty()
                    || !event.produced.is_empty()
                    || !event.declared.is_empty()
                {
                    events.insert((block.id, ordinal), event);
                }
            }
            let cut = (
                block.id,
                u32::try_from(block.operations.len()).map_err(|_| {
                    unavailable(machine.id, "membership terminator ordinal overflow")
                })?,
            );
            let mut required = Vec::new();
            let mut premises = Vec::new();
            if let Some((_, call)) = block.terminator.declared_invocation() {
                let site = CallSite::Edge(block.terminator.edge());
                if let Some((preconditions, _)) =
                    call_contract(module, type_index, machine, Some(call), None, None)?
                {
                    required.extend(preconditions.into_iter().map(|fact| (site, fact)));
                }
                premises.extend(
                    call_premises(module, type_index, machine, Some(call), None)?
                        .into_iter()
                        .map(|fact| (site, fact)),
                );
            }
            for (edge, actions) in block.terminator.cleanup_rosters() {
                let mut prior_call = false;
                for action in actions {
                    let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) = action
                    else {
                        continue;
                    };
                    let call = invocation.module_invocation().declared();
                    premises.extend(
                        call_premises(module, type_index, machine, Some(call), None)?
                            .into_iter()
                            .map(|fact| (CallSite::Edge(edge), fact)),
                    );
                    if let Some((preconditions, _)) =
                        call_contract(module, type_index, machine, Some(call), None, None)?
                    {
                        if prior_call && !preconditions.is_empty() {
                            return Err(unavailable(
                                machine.id,
                                "a later cleanup has no checked post-cleanup input membership",
                            ));
                        }
                        required.extend(
                            preconditions
                                .into_iter()
                                .map(|fact| (CallSite::Edge(edge), fact)),
                        );
                    }
                    prior_call = true;
                }
            }
            if !required.is_empty() || !premises.is_empty() {
                events.insert(
                    cut,
                    Event {
                        required,
                        premises,
                        produced: Vec::new(),
                        declared: Vec::new(),
                    },
                );
            }
            if let Some(step) = flow.get(&cut) {
                step.for_each_successor_target(|target| entries.push(target.0));
            }
            if collect_facts {
                for edge in block.terminator.edges() {
                    machine_facts.edges.push((edge, cut));
                }
            }
            if let Some(binding) =
                returned_binding(module, machine, &block.terminator, &mut inhabitation)?
            {
                returns.insert(cut, binding);
            }
        }
        if !entries.is_sorted() {
            entries.sort_unstable();
        }
        joins.extend(
            entries
                .chunk_by(|left_membership, right_membership| left_membership == right_membership)
                .filter(|incoming| incoming.len() > 1)
                .map(|incoming| (incoming[0], 0)),
        );
        if !declarations.is_sorted_by_key(|(root, _)| *root) {
            declarations.sort_by_key(|(root, _)| *root);
        }
        let first_promise = promises.partition_point(|(id, _)| *id < machine.id);
        let end_promise = promises.partition_point(|(id, _)| *id <= machine.id);
        let machine_promises = &promises[first_promise..end_promise];
        if collect_facts
            && !machine_facts
                .edges
                .is_sorted_by(|left, right| left.0 < right.0)
        {
            machine_facts.edges.sort_by_key(|(edge, _)| *edge);
            machine_facts.edges.dedup_by(|later, earlier| {
                if later.0 != earlier.0 {
                    return false;
                }
                *earlier = *later;
                true
            });
        }
        let mut entry = Facts::default();
        introduce(
            module,
            machine,
            storage,
            graph.entry,
            entry_seed
                .into_iter()
                .chain(inputs::of_contract(
                    module,
                    type_index,
                    &machine.contract,
                    None,
                )?)
                .chain(inputs::premises_of_contract(
                    module,
                    type_index,
                    &machine.contract,
                    None,
                )?),
            &mut entry,
        );
        before.insert(graph.entry, entry);
        // Casts read facts on edges. Edges leaving the same terminator share
        // one observation, and an unreachable terminator has no observation.
        if collect_facts {
            edge_facts.extend(
                machine_facts
                    .edges
                    .iter()
                    .map(|(_, position)| (*position, None)),
            );
        }
        for test in tests {
            if !flow.contains_key(&test.position) {
                return Err(unavailable(
                    machine.id,
                    "membership test has no execution point",
                ));
            }
            edge_facts.push((test.position, None));
        }
        if !edge_facts.is_sorted_by(|left, right| left.0 < right.0) {
            edge_facts.sort_unstable_by_key(|(position, _)| *position);
            edge_facts.dedup_by_key(|(position, _)| *position);
        }
        let terminates =
            machine.contract.termination == semantic_vocabulary::Termination::Terminates;
        let mut uncovered = None;
        pending.reset_with_entry(graph.entry);
        let mut straight_line = None;
        loop {
            let (position, mut incoming) = if let Some(next) = straight_line.take() {
                next
            } else if let Some(position) = pending.pop_first() {
                let incoming = if joins.binary_search(&position).is_ok() {
                    before.get(&position).cloned()
                } else {
                    before.remove(&position)
                }
                .ok_or_else(|| {
                    unavailable(machine.id, "membership point lost its incoming facts")
                })?;
                (position, incoming)
            } else {
                break;
            };
            let step = flow
                .get(&position)
                .ok_or_else(|| unavailable(machine.id, "membership point has no storage event"))?;
            #[cfg(test)]
            {
                machine_facts.peak_incoming_states =
                    machine_facts.peak_incoming_states.max(before.len() + 1);
            }
            if let Some(declared) = arrivals.get(&position) {
                introduce(
                    module,
                    machine,
                    storage,
                    position,
                    declared.iter().cloned(),
                    &mut incoming,
                );
            }
            for source in step
                .observed_inputs()
                .chain(step.value_transfers.iter().map(|(source, _)| source))
            {
                observed_defaults(
                    module,
                    machine,
                    storage,
                    position,
                    source,
                    declarations,
                    &mut incoming,
                );
            }
            for edge in &step.successors {
                for (source, _) in edge.derivations() {
                    observed_defaults(
                        module,
                        machine,
                        storage,
                        position,
                        source,
                        declarations,
                        &mut incoming,
                    );
                }
            }
            goals.clear();
            if let Some(binding) = returns.get(&position) {
                if let SubjectBinding::Structural { actual, .. } = binding {
                    observed_defaults(
                        module,
                        machine,
                        storage,
                        position,
                        actual,
                        declarations,
                        &mut incoming,
                    );
                }
                for (_, goal) in machine_promises {
                    let goal = match goal {
                        ReturnPromise::Result(fact) => bind_return_fact(machine.id, binding, fact)?,
                        ReturnPromise::Input(fact) => fact.clone(),
                    };
                    if let (Domain::Scalar(_), Subject::Storage { location, .. }) =
                        (goal.domain, &goal.subject)
                        && let Some(carrier) = machine.structural_place_type(location.root)
                        && let Some(domains) =
                            declared_scalar_domains(module, type_index, carrier, location)
                    {
                        introduce(
                            module,
                            machine,
                            storage,
                            position,
                            domains.iter().map(|domain| Fact {
                                subject: goal.subject.clone(),
                                domain: Domain::Scalar(*domain),
                            }),
                            &mut incoming,
                        );
                    }
                    match observe(module, machine, storage, position, goal) {
                        Some((goal, _)) => goals.push(goal),
                        None => {
                            return Err(unavailable(
                                machine.id,
                                "normal membership guarantee has no exact returned storage observation",
                            ));
                        }
                    }
                }
            }
            if let Some(event) = events.get(&position)
                && !event.required.is_empty()
            {
                let missing = event.required.iter().find_map(|(site, goal)| {
                    (!observe(module, machine, storage, position, goal.clone())
                        .is_some_and(|(goal, _)| incoming.proves(module, &goal)))
                    .then_some(*site)
                });
                unsatisfied_calls.insert(position, missing);
            }
            // A machine that promises termination covers each callee
            // progress premise with its own premise on that exact subject
            // or an issuer receipt (termination.md, "Opaque progress
            // profiles"). Without a promise the premises bind nothing.
            if terminates
                && let Some(event) = events.get(&position)
                && let Some(site) = event.premises.iter().find_map(|(site, goal)| {
                    (!observe(module, machine, storage, position, goal.clone())
                        .is_some_and(|(goal, _)| incoming.proves(module, &goal)))
                    .then_some(*site)
                })
            {
                uncovered.get_or_insert(site);
            }
            if let Ok(pos) = edge_facts.binary_search_by_key(&position, |(key, _)| *key) {
                edge_facts[pos].1 = Some(incoming.clone());
            }
            let mut transferred = incoming.transferred(&step.value_transfers);
            if let Some(reads) = graph.scalar_payload_reads.get(&position) {
                for (source, destination) in reads {
                    let ScalarTerm::Value { id, .. } = destination else {
                        continue;
                    };
                    if let Some(source) = storage.location(machine.id, position, source) {
                        transferred.extend(incoming.scalar_read(&source, *id));
                    }
                }
            }
            for (destination, source) in &step.scalar_value_stores {
                transferred.extend(incoming.scalar_store(*source, destination));
            }
            let mut after = incoming;
            if let Some(binding) = returns.get(&position) {
                capture_return(&mut after, binding);
            }
            let writes = storage
                .storage_writes(machine.id, position)
                .map_err(|detail| unavailable(machine.id, detail))?;
            if let Some(writes) = writes.as_deref() {
                after.invalidate(writes);
            } else {
                // A checked machine or closed provider preserves facts whose
                // dependencies are entirely inline images of unexposed homes.
                let private_call = graph.private_storage.typed_memory
                    && graph.private_storage.no_native_write_reach
                    && graph.direct_call(position).is_some_and(|call| {
                        use crate::descriptor_results::DescriptorInvocationTarget;
                        match call.target {
                            DescriptorInvocationTarget::Machine(_) => true,
                            DescriptorInvocationTarget::Provider { .. } => graph
                                .private_storage
                                .closed_provider_calls
                                .binary_search(&position)
                                .is_ok(),
                            _ => false,
                        }
                    });
                after.invalidate_unknown_writes(|location| {
                    private_call && graph.is_unexposed_local_image_indexed(type_index, location)
                });
            }
            after.invalidate(&step.definitions);
            if let Some(defined) = graph.payload_scalar_definitions.get(&position) {
                after.0.retain(|(fact, _)| !matches!(fact.subject, Subject::Value(value) if defined.contains(&value)));
            }
            after.accept_transfers(transferred, writes.as_deref());
            if !goals.is_empty() {
                completed.insert(
                    position,
                    goals.iter().all(|goal| after.proves(module, goal)),
                );
            }
            // A compact fallthrough carries the same post-operation facts as
            // a materialized plain edge, including invalidations and receipts.
            let count = step.successor_count();
            for edge_ordinal in 0..count {
                let target = step
                    .successor_target(edge_ordinal)
                    .expect("counted successor");
                let edge = step.successors.get(edge_ordinal);
                transfers.clear();
                transfers.extend(
                    edge.into_iter()
                        .flat_map(|edge| edge.derivations())
                        .filter_map(|(source, destination)| {
                            Some((
                                storage.location(machine.id, position, source)?,
                                storage.location(machine.id, target, destination)?,
                            ))
                        }),
                );
                let transported = if transfers.is_empty() {
                    Vec::new()
                } else {
                    after.transferred(transfers)
                };
                let scalar_transfers = graph
                    .payload_scalar_bindings
                    .get(&(position, edge_ordinal))
                    .map(|bindings| transport_scalar_bindings(&after, bindings));
                let mut next = if edge_ordinal + 1 == count {
                    std::mem::take(&mut after)
                } else {
                    after.clone()
                };
                let defined: Cow<'_, [DescriptorLocation]> = if let Some(edge) = edge {
                    if edge.parameters.is_empty() {
                        Cow::Borrowed(&edge.definitions)
                    } else if edge.definitions.is_empty() {
                        Cow::Borrowed(&edge.parameters)
                    } else {
                        let mut combined =
                            Vec::with_capacity(edge.definitions.len() + edge.parameters.len());
                        combined.extend(edge.definitions.iter().cloned());
                        combined.extend(edge.parameters.iter().cloned());
                        Cow::Owned(combined)
                    }
                } else {
                    Cow::Borrowed(&[])
                };
                if !defined.is_empty() {
                    next.invalidate(&defined);
                }
                if let Some(parameters) = (target.1 == 0)
                    .then(|| graph.payload_scalar_parameters.get(&target.0))
                    .flatten()
                {
                    next.0.retain(|(fact, _)| !matches!(fact.subject, Subject::Value(value) if parameters.contains(&value)));
                }
                if !transported.is_empty() {
                    next.accept_transfers(transported, Some(&defined));
                }
                if let Some(transfers) = scalar_transfers
                    && !transfers.is_empty()
                {
                    next.accept_transfers(transfers, Some(&defined));
                }
                if let Some(event) = events.get(&position) {
                    introduce(
                        module,
                        machine,
                        storage,
                        target,
                        event.declared.iter().chain(&event.produced).cloned(),
                        &mut next,
                    );
                }
                // Within a block only the preceding operation can reach the
                // next cut. Keep its state in hand until the terminator.
                if target.1 != 0 && count == 1 {
                    straight_line = Some((target, next));
                    continue;
                }
                let changed = match before.get_mut(&target) {
                    Some(previous) => previous.intersect(&next),
                    None => {
                        before.insert(target, next);
                        true
                    }
                };
                if changed {
                    pending.insert(target);
                }
            }
        }
        if let Some(site) = unsatisfied_calls
            .entries()
            .filter_map(|(position, site)| site.map(|site| (position, site)))
            .min_by_key(|&(position, _)| position)
            .map(|(_, site)| site)
        {
            return Err(MembershipError {
                failure: MembershipFailure::UnmetInput {
                    machine: machine.id,
                    site,
                },
                detail: "call does not establish the routed membership of its actual input",
            });
        }
        if let Some(site) = uncovered {
            return Err(MembershipError {
                failure: MembershipFailure::UnmetInput {
                    machine: machine.id,
                    site,
                },
                detail: "published termination contract does not cover that exact subject",
            });
        }
        if completed.values().any(|proved| !proved) {
            return Err(MembershipError {
                failure: MembershipFailure::UnmetResult {
                    machine: machine.id,
                },
                detail: "normal completion does not establish its promised runtime membership",
            });
        }
        if collect_facts {
            let first_change =
                changes_by_machine.partition_point(|change| change.machine < machine.id);
            let end_change =
                changes_by_machine.partition_point(|change| change.machine <= machine.id);
            for change in &changes_by_machine[first_change..end_change] {
                let Some(position) = machine_facts.edge_position(change.edge) else {
                    continue;
                };
                for referent in [false, true] {
                    let mut source = DescriptorLocation::whole(change.source);
                    if referent {
                        source.path.push(DescriptorPathSegment::Referent);
                    }
                    let canonical = storage.location(machine.id, position, &source);
                    machine_facts.cast_sources.push(CastMembershipSource {
                        key: (change.edge, change.argument_ordinal, referent),
                        location: canonical,
                    });
                }
            }
            if !machine_facts
                .cast_sources
                .is_sorted_by(|left, right| left.key < right.key)
            {
                machine_facts.cast_sources.sort_by_key(|source| source.key);
                machine_facts.cast_sources.dedup_by(|later, earlier| {
                    if later.key != earlier.key {
                        return false;
                    }
                    std::mem::swap(earlier, later);
                    true
                });
            }
        }
        for (test, answer) in tests.iter().zip(answers.iter_mut()) {
            let query = match &test.subject {
                TestedMembership::Scalar { value, domain } => Fact {
                    subject: Subject::Value(*value),
                    domain: Domain::Scalar(*domain),
                },
                TestedMembership::Structural { place, domain } => Fact {
                    subject: Subject::Storage {
                        version: ContentPlaceVersion::Current,
                        location: place.clone(),
                    },
                    domain: Domain::Structural(*domain),
                },
            };
            if let Ok(pos) = edge_facts.binary_search_by_key(&test.position, |(key, _)| *key)
                && let Some(available) = &edge_facts[pos].1
                && let Some((fact, _)) = observe(module, machine, storage, test.position, query)
            {
                *answer = available.proves(module, &fact);
            }
        }
        if collect_facts {
            machine_facts.before = edge_facts
                .drain(..)
                .filter_map(|(position, facts)| Some((position, facts?)))
                .collect();
            result.machines.push(machine_facts);
        } else {
            edge_facts.clear();
        }
        drop(flow);
        if owns_storage {
            storage.release_storage_snapshots();
        }
    }
    if !result.machines.is_sorted_by_key(|facts| facts.machine) {
        result.machines.sort_unstable_by_key(|facts| facts.machine);
    }
    Ok(result)
}

#[cfg(test)]
mod pending_positions_tests {
    use super::*;
    use semantic_vocabulary::BlockId;

    #[test]
    fn pending_positions_deduplicates_and_pops_in_ascending_order() {
        let first_block = BlockId::new(1).unwrap();
        let second_block = BlockId::new(2).unwrap();
        let third_block = BlockId::new(3).unwrap();
        let mut pending = PendingPositions::with_entry((third_block, 1));
        pending.insert((first_block, 3));
        pending.insert((first_block, 1));
        pending.insert((first_block, 3));
        pending.insert((second_block, 0));

        assert_eq!(pending.pop_first(), Some((first_block, 1)));
        // Re-inserting a popped position succeeds.
        pending.insert((first_block, 1));
        assert_eq!(pending.pop_first(), Some((first_block, 1)));
        assert_eq!(pending.pop_first(), Some((first_block, 3)));
        assert_eq!(pending.pop_first(), Some((second_block, 0)));
        assert_eq!(pending.pop_first(), Some((third_block, 1)));
        assert_eq!(pending.pop_first(), None);
    }

    #[test]
    fn unsatisfied_calls_selects_earliest_position_after_updates() {
        let first_block = BlockId::new(1).unwrap();
        let second_block = BlockId::new(2).unwrap();
        let mut map: PositionMap<Option<u64>> = PositionMap::new();
        map.insert((second_block, 2), Some(22));
        map.insert((first_block, 1), Some(11));
        map.insert((first_block, 4), Some(14));
        // Overwriting earliest entry with None clears it so next earliest wins.
        map.insert((first_block, 1), None);
        let earliest = map
            .entries()
            .filter_map(|(pos, site)| site.map(|site| (pos, site)))
            .min_by_key(|&(pos, _)| pos);
        assert_eq!(earliest, Some(((first_block, 4), 14)));
    }
}
