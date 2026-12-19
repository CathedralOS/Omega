// Call-frame state (`Frame`) and formal/local value maps (`Bindings`) for
// abstract execution of private-cell progress checks.
//
// Each `Frame` tracks one active machine invocation: its current block,
// operation cursor, cleanup cursor, pending `Arrival` (edge arguments captured
// before edge cleanups run), and `Bindings` over copy-on-write `BranchFacts`.
// `Frame::step` evaluates scalar, structural, view, aggregate, and atomic
// operations against abstract `Storage`, delegating private scalar reads,
// writes, and view-length queries to `scalar_access.rs`. On block re-entry,
// `Frame::arrive` clears places/values defined by the re-entered block so prior
// iteration facts cannot leak across loop trips, and caps revisits at 256 on
// certain/terminating paths or 4 on forked/unproved paths.

mod scalar_access;

use super::super::facts::BranchFacts;
use super::super::progress::ScalarFact;
use super::super::spin::{AtomicWordUpdate, constant};
use super::storage::{Location, Storage, Stored, Views};
use crate::ValueTypes;
use crate::synchronization::Scalar;
use crate::synchronization::progress::condition::Assumption;
use semantic_vocabulary::{BlockId, EdgeId, PlaceId, ValueId};
use std::cell::OnceCell;
use std::rc::Rc;
use terminal_psi::{
    AtomicAccessEvent, Block, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralParameterDeclaration, StructuralPathSegment, TerminalAffineCleanupAction,
    TerminalMachine, TerminalModule, ValueDeclaration,
};

#[derive(Clone)]
pub(super) struct Bindings<'m> {
    pub(super) module: &'m TerminalModule,
    pub(super) machine: &'m TerminalMachine,
    pub(super) places: BranchFacts<PlaceId, Location>, // Structural places -> abstract storage locations.
    pub(super) values: BranchFacts<ValueId, Stored>, // Scalar SSA values -> known constants, facts, or predicates.
}

pub(super) enum ScalarArguments<'a> {
    Values(&'a [ValueId]),
    Payload(Vec<Option<Stored>>),
}

impl<'m> Bindings<'m> {
    pub(super) fn new(module: &'m TerminalModule, machine: &'m TerminalMachine) -> Self {
        Self {
            module,
            machine,
            places: BranchFacts::default(),
            values: BranchFacts::default(),
        }
    }

    pub(super) fn entry(module: &'m TerminalModule, machine: &'m TerminalMachine) -> Self {
        let mut bindings = Self::new(module, machine);
        for formal in &machine.parameters {
            bindings.bind_fact(formal.id, ScalarFact::EntryInput(*formal));
        }
        super::super::progress::scalar_equalities(&machine.requires, |input, literal| {
            if matches!(bindings.fact(&input), Some(ScalarFact::EntryInput(formal)) if formal.scalar_type == literal.ty())
            {
                bindings.bind_fact(input, literal);
            }
        });
        bindings
    }

    pub(super) fn fact(&self, id: &ValueId) -> Option<&ScalarFact> {
        match self.values.get(id)? {
            Stored::Scalar(fact) => Some(fact),
            _ => None,
        }
    }

    pub(super) fn bind_fact(&mut self, id: ValueId, fact: ScalarFact) {
        self.values.insert(id, Stored::Scalar(fact));
    }

    pub(super) fn contents(&self, id: &ValueId) -> Stored {
        self.values.get(id).cloned().unwrap_or_default()
    }

    pub(super) fn predicate(&self, value: ValueId) -> Option<Assumption> {
        self.values.get(&value)?.predicate()
    }

    pub(super) fn join(&mut self, other: &Self, arrivals: &mut super::storage::Arrivals<'_>) {
        self.values.intersect(&other.values, |left, right| {
            arrivals.value(left, right);
            true
        });
        self.places.intersect(&other.places, |place, incoming| {
            arrivals.place(place, incoming);
            true
        });
    }

    pub(super) fn arguments(
        &self,
        memory: &mut Storage,
        formals: &[ValueDeclaration],
        places: &[StructuralParameterDeclaration],
        arguments: ScalarArguments<'_>,
        actuals: &[StructuralArgument],
    ) -> Option<Self> {
        let count = match &arguments {
            ScalarArguments::Values(values) => values.len(),
            ScalarArguments::Payload(fields) => fields.len(),
        };
        if places.len() != actuals.len()
            || formals.len() != count
            || places
                .iter()
                .zip(actuals)
                .any(|(formal, actual)| formal.access != actual.access)
        {
            return None;
        }
        let mut bindings = Self::new(self.module, self.machine);
        match arguments {
            ScalarArguments::Values(values) => {
                for (formal, value_id) in formals.iter().zip(values) {
                    if let Some(value) = self.values.get(value_id) {
                        bindings.values.insert(formal.id, value.clone());
                    }
                }
            }
            ScalarArguments::Payload(fields) => {
                for (formal, value) in formals.iter().zip(fields) {
                    if let Some(value) = value {
                        bindings.values.insert(formal.id, value);
                    }
                }
            }
        }
        for (formal, actual) in places.iter().zip(actuals) {
            if let Some(loc) = memory.locate(self, actual.place, &actual.path) {
                let loc = if actual.access == StructuralAccess::Owned {
                    memory.allocate(memory.get(&loc))
                } else {
                    loc
                };
                bindings.places.insert(formal.place, loc);
            }
        }
        Some(bindings)
    }
}

// Some Psi instructions encode their last field separately from the rest
// of the projection. Resolve that field against this machine's actual type.
fn field_location(
    module: &TerminalModule,
    machine: &TerminalMachine,
    bindings: &Bindings,
    memory: &Storage,
    root: PlaceId,
    path: &[StructuralPathSegment],
    field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Option<Location> {
    let base = memory.locate(bindings, root, path)?;
    let Some(field) = field else {
        return Some(base);
    };
    let field = crate::projected_field_declaration(
        module.types.structural_types.iter(),
        machine.structural_place_type(root)?,
        path,
        field,
    )?;
    memory.project(base, &[StructuralPathSegment::Field(field.identity)])
}

#[derive(Clone, Copy)]
pub(super) enum Destination {
    NoReturn,
    Unit,
    Scalar(ValueId),
    Structural(PlaceId),
    Step {
        place: PlaceId,
        returned: semantic_vocabulary::StructuralCaseId,
        value: terminal_psi::TerminalIdentityIndex,
    },
}

impl Destination {
    pub(super) fn of(op: &Operation) -> Self {
        match &op.result {
            terminal_psi::OperationResult::Unit => Self::Unit,
            terminal_psi::OperationResult::Scalar(value) => Self::Scalar(value.id),
            terminal_psi::OperationResult::Structural(value) => Self::Structural(value.place),
        }
    }
}

/// The interpreter selects an edge and captures all block arguments before
/// invoking any cleanup. Its referenced storage remains live until arrival.
#[derive(Clone)]
pub(super) struct Arrival<'m> {
    pub(super) edge: EdgeId,
    pub(super) bindings: Bindings<'m>,
    forgotten_places: Vec<(PlaceId, Location)>,
    forgotten_views: Vec<(PlaceId, Views)>,
    async_shared_places: Vec<PlaceId>,
    pub(super) cleanup: &'m [TerminalAffineCleanupAction],
    block: &'m Block,
}

impl Arrival<'_> {
    pub(super) fn join_sharing(&mut self, other: &Self) {
        self.forgotten_places
            .retain(|entry| other.forgotten_places.contains(entry));
        self.forgotten_views.retain(|(place, view)| {
            other
                .forgotten_views
                .iter()
                .any(|(other_place, other_view)| other_place == place && view.same_view(other_view))
        });
        self.async_shared_places
            .retain(|place| other.async_shared_places.contains(place));
    }
}

fn is_direct_borrow(argument: &StructuralArgument) -> bool {
    argument.access != StructuralAccess::Owned
        && !argument
            .path
            .iter()
            .any(|segment| matches!(segment, StructuralPathSegment::Referent))
}

fn project_forgotten_location(base: &Location, path: &[StructuralPathSegment]) -> Option<Location> {
    base.project_static_path(path)
}

#[derive(Clone)]
pub(super) struct Frame<'m> {
    pub(super) machine: &'m TerminalMachine,
    pub(super) block: &'m Block,
    pub(super) position: usize, // Index of the next operation in `block.operations`.
    pub(super) cleanup_cursor: usize, // Next cleanup action index in `arrival.cleanup`.
    pub(super) selected_arm: Option<usize>, // Chosen branch/case arm when resuming a forked execution.
    pub(super) arrival: Option<Arrival<'m>>, // Captured edge bindings awaiting cleanup completion before `arrive`.
    visited: BranchFacts<BlockId, usize>, // Per-block visit counts enforcing the revisit cap in `arrive`.
    pub(super) bindings: Bindings<'m>,
    /// Allocation identities remembered solely for post-opaque async worker
    /// registration (`pthread_create` after an opaque call like QoS setup).
    /// Never supplies stored values or proves waits.
    pub(super) forgotten_places: BranchFacts<PlaceId, Location>,
    pub(super) forgotten_views: BranchFacts<PlaceId, Views>,
    pub(super) async_shared_places: Vec<PlaceId>, // Places whose storage was shared with an async worker.
    scalar_types: Rc<OnceCell<crate::MachineScalarIndex<'m>>>,
    pub(super) return_to: Destination, // Where this frame writes its return value in the caller.
}

// A place ID names a definition. Re-entering the block evaluates that
// definition again, possibly with fresh storage or a different argument.
pub(super) fn rebound_places(block: &Block) -> impl Iterator<Item = PlaceId> + '_ {
    block
        .structural_parameters
        .iter()
        .map(|arg| arg.place)
        .chain(
            block
                .operations
                .iter()
                .filter_map(|op| op.result.as_structural().map(|res| res.place)),
        )
}

impl<'m> Frame<'m> {
    pub(super) fn enter(
        machine: &'m TerminalMachine,
        mut bindings: Bindings<'m>,
        return_to: Destination,
    ) -> Option<Self> {
        bindings.machine = machine;
        let mut visited = BranchFacts::default();
        visited.insert(machine.entry, 1);
        Some(Self {
            machine,
            block: machine.block(&machine.entry)?,
            position: 0,
            cleanup_cursor: 0,
            selected_arm: None,
            arrival: None,
            visited,
            bindings,
            forgotten_places: BranchFacts::default(),
            forgotten_views: BranchFacts::default(),
            async_shared_places: Vec::new(),
            return_to,
            scalar_types: Rc::default(),
        })
    }
    pub(super) fn forget_storage(&mut self, memory: &Storage) {
        let async_shared_allocations = &memory.async_shared_allocations;
        for (place, loc) in self.bindings.places.entries() {
            if !async_shared_allocations.is_empty()
                && loc.is_async_shared(async_shared_allocations)
                && !self.async_shared_places.contains(place)
            {
                self.async_shared_places.push(*place);
            }
            if let Stored::View(views) = memory.get(loc) {
                self.forgotten_views.insert(*place, views);
            }
            self.forgotten_places.insert(*place, loc.clone());
        }
        self.bindings.places = BranchFacts::default();
        if let Some(arrival) = &mut self.arrival {
            for (place, loc) in arrival.bindings.places.entries() {
                if !async_shared_allocations.is_empty()
                    && loc.is_async_shared(async_shared_allocations)
                    && !arrival.async_shared_places.contains(place)
                {
                    arrival.async_shared_places.push(*place);
                }
                if let Stored::View(views) = memory.get(loc) {
                    if let Some(existing) = arrival
                        .forgotten_views
                        .iter_mut()
                        .find(|(existing_place, _)| *existing_place == *place)
                    {
                        existing.1 = views;
                    } else {
                        arrival.forgotten_views.push((*place, views));
                    }
                }
                if let Some(existing) = arrival
                    .forgotten_places
                    .iter_mut()
                    .find(|(existing_place, _)| *existing_place == *place)
                {
                    existing.1 = loc.clone();
                } else {
                    arrival.forgotten_places.push((*place, loc.clone()));
                }
            }
            arrival.bindings.places = BranchFacts::default();
        }
    }

    pub(super) fn locate_forgotten(&self, argument: &StructuralArgument) -> Option<Location> {
        if !is_direct_borrow(argument) {
            return None;
        }
        if let Some((StructuralPathSegment::FixedIndex(index), rest)) = argument.path.split_first()
            && let Some(views) = self.forgotten_views.get(&argument.place)
        {
            let element = views.fixed_element(*index)?;
            return project_forgotten_location(&element, rest);
        }
        let base = self.forgotten_places.get(&argument.place)?;
        project_forgotten_location(base, &argument.path)
    }

    pub(super) fn is_place_async_shared(
        &self,
        place: PlaceId,
        async_shared_allocations: &[(usize, Vec<terminal_psi::StructuralPathSegment>)],
    ) -> bool {
        self.async_shared_places.contains(&place)
            || self
                .bindings
                .places
                .get(&place)
                .is_some_and(|loc| loc.is_async_shared(async_shared_allocations))
            || self
                .forgotten_places
                .get(&place)
                .is_some_and(|loc| loc.is_async_shared(async_shared_allocations))
    }

    /// Transfers direct non-`Referent` borrowed allocation identities and
    /// async-sharing facts from a caller frame into a newly entered callee frame.
    /// Never supplies stored values; preserves only post-opaque allocation identity
    /// and monotonic async-sharing facts.
    pub(super) fn propagate_call_sharing(
        &mut self,
        caller: &Frame<'_>,
        actuals: &[StructuralArgument],
        async_shared_allocations: &[(usize, Vec<terminal_psi::StructuralPathSegment>)],
    ) {
        for (formal, actual) in self.machine.structural_parameters.iter().zip(actuals) {
            if !is_direct_borrow(actual) {
                continue;
            }
            if caller.is_place_async_shared(actual.place, async_shared_allocations)
                && !self.async_shared_places.contains(&formal.place)
            {
                self.async_shared_places.push(formal.place);
            }
            if self.bindings.places.get(&formal.place).is_none() {
                if actual.path.is_empty()
                    && let Some(view) = caller.forgotten_views.get(&actual.place)
                {
                    self.forgotten_views.insert(formal.place, view.clone());
                }
                if let Some(projected) = caller.locate_forgotten(actual) {
                    if projected.is_async_shared(async_shared_allocations)
                        && !self.async_shared_places.contains(&formal.place)
                    {
                        self.async_shared_places.push(formal.place);
                    }
                    self.forgotten_places.insert(formal.place, projected);
                }
            }
        }
    }

    /// Propagates newly async-shared allocations to any place identity already
    /// moved into `forgotten_places` by an earlier opaque call.
    pub(super) fn promote_forgotten_async_shared(
        &mut self,
        async_shared_allocations: &[(usize, Vec<terminal_psi::StructuralPathSegment>)],
    ) {
        if async_shared_allocations.is_empty() {
            return;
        }
        for (place, loc) in self.forgotten_places.entries() {
            if loc.is_async_shared(async_shared_allocations)
                && !self.async_shared_places.contains(place)
            {
                self.async_shared_places.push(*place);
            }
        }
        if let Some(arrival) = &mut self.arrival {
            for (place, loc) in &arrival.forgotten_places {
                if loc.is_async_shared(async_shared_allocations)
                    && !arrival.async_shared_places.contains(place)
                {
                    arrival.async_shared_places.push(*place);
                }
            }
        }
    }

    pub(super) fn step(
        &mut self,
        module: &TerminalModule,
        op: &Operation,
        memory: &mut Storage,
    ) -> Option<()> {
        let bindings = &mut self.bindings;
        if let Some(value) = constant(op) {
            bindings.bind_fact(op.result.scalar()?.id, ScalarFact::Literal(value));
            return Some(());
        }
        if let Some(access) = scalar_access::resolve(bindings, memory, &op.kind) {
            return access.apply(bindings, memory, op);
        }
        match &op.kind {
            OperationKind::EstablishZeroedStructural {}
            | OperationKind::EstablishStructuralLocal {} => {
                let value = if matches!(op.kind, OperationKind::EstablishZeroedStructural {}) {
                    let shape = &module
                        .structural_type(op.result.structural()?.structural_type)?
                        .shape;
                    match shape.zero_case() {
                        Some((selected, _)) => Stored::ZERO.select_case(selected.id),
                        None if shape.sum_cases().is_some() => Stored::Unknown,
                        None => Stored::ZERO,
                    }
                } else {
                    Stored::Unknown
                };
                bindings
                    .places
                    .insert(op.result.structural()?.place, memory.allocate(value));
            }
            OperationKind::EstablishPrimitiveLocal { value, .. } => {
                let contents = bindings.contents(value);
                bindings
                    .places
                    .insert(op.result.structural()?.place, memory.allocate(contents));
            }
            OperationKind::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                let len = u64::try_from(bytes.len()).ok()?;
                let backing = memory.allocate(Stored::LiteralBytes(Rc::from(bytes.as_slice())));
                let view = memory.allocate(Stored::View(Views::new(backing, 0..len)));
                bindings.places.insert(*destination, view);
            }
            terminal_psi::element_view_establish_pair_pattern!(
                source, region: terminal_psi::ElementViewRegion::WholeCollection, ..
            ) => {
                let backing = memory.locate(bindings, source.place, &source.path)?;
                let view = match memory.get(&backing) {
                    Stored::View(view) => view,
                    _ => {
                        let end = super::super::spin::fixed_extent(
                            module,
                            self.machine.structural_place_type(source.place)?,
                            &source.path,
                        )?;
                        Views::new(backing, 0..end)
                    }
                };
                bindings.places.insert(
                    op.result.structural()?.place,
                    memory.allocate(Stored::View(view)),
                );
            }
            OperationKind::ByteSequenceSubslice {
                source, start, end, ..
            }
            | OperationKind::ElementViewSubslice {
                source, start, end, ..
            } => {
                let start = bindings.fact(start)?.index()?;
                let end = bindings.fact(end)?.index()?;
                let location = memory.locate(bindings, source.place, &source.path)?;
                let Stored::View(views) = memory.get(&location) else {
                    return None;
                };
                let view = memory.allocate(Stored::View(views.subslice(start..end)?));
                bindings.places.insert(op.result.structural()?.place, view);
            }
            OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                let destination_place = op.result.structural()?.place;
                if let Some(location) = memory.locate(bindings, source.place, &source.path) {
                    bindings.places.insert(
                        destination_place,
                        memory.allocate(Stored::Reference(location)),
                    );
                } else {
                    if is_direct_borrow(source) {
                        if self
                            .is_place_async_shared(source.place, &memory.async_shared_allocations)
                            && !self.async_shared_places.contains(&destination_place)
                        {
                            self.async_shared_places.push(destination_place);
                        }
                        if source.path.is_empty()
                            && let Some(view) = self.forgotten_views.get(&source.place)
                        {
                            self.forgotten_views.insert(destination_place, view.clone());
                        }
                        if let Some(projected) = self.locate_forgotten(source) {
                            if projected.is_async_shared(&memory.async_shared_allocations)
                                && !self.async_shared_places.contains(&destination_place)
                            {
                                self.async_shared_places.push(destination_place);
                            }
                            self.forgotten_places.insert(destination_place, projected);
                        } else {
                            self.bindings
                                .places
                                .insert(destination_place, memory.allocate(Stored::Unknown));
                        }
                    } else {
                        self.bindings
                            .places
                            .insert(destination_place, memory.allocate(Stored::Unknown));
                    }
                }
            }
            OperationKind::ReleaseReference { source, path } => {
                if let Some(slot) = memory.locate(bindings, *source, path)
                    && matches!(memory.get(&slot), Stored::Reference(_) | Stored::View(_))
                {
                    memory.set(&slot, Stored::Unknown);
                }
            }
            OperationKind::EstablishScalarArray { elements } => {
                let array = memory.allocate(Stored::Unknown);
                for (element_index, element) in elements.iter().enumerate() {
                    let index = u64::try_from(element_index).ok()?;
                    let location = memory
                        .project(array.clone(), &[StructuralPathSegment::FixedIndex(index)])?;
                    memory.set(&location, bindings.contents(element));
                }
                bindings.places.insert(op.result.structural()?.place, array);
            }
            OperationKind::IeeeFloatConstant { .. } | OperationKind::StorageAddress { .. } => {
                // These observations establish scalars without changing the backing
                // storage. Their bits do not establish a predicate about atomic cells.
                let result = op.result.scalar()?;
                let value = memory.observation(result.scalar_type, false);
                bindings.bind_fact(result.id, value);
            }
            OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. } => {
                let result = op.result.structural()?;
                let shape = &module.structural_type(result.structural_type)?.shape;
                let value = super::aggregate::establish(shape, &op.kind, bindings, memory)?;
                bindings.places.insert(result.place, value);
            }
            OperationKind::StructuralCaseMembership { source, path, case } => {
                if let Some(target) = memory.locate(bindings, *source, path) {
                    let contents = memory.get(&target);
                    let tags = contents.tags();
                    let membership = match tags {
                        [tag] => Some(*tag == *case),
                        [] => None,
                        tags if !tags.contains(case) => Some(false),
                        _ => None,
                    };
                    if let Some(answer) = membership {
                        bindings.bind_fact(
                            op.result.scalar()?.id,
                            ScalarFact::Literal(Scalar::Boolean(answer)),
                        );
                    }
                }
            }
            OperationKind::StructuralLeafCopy { source, path } => {
                // Copying an input of unknown value still creates the checked
                // result. Its possible cases can be visited independently.
                let location = memory.locate(bindings, *source, path);
                match &op.result {
                    terminal_psi::OperationResult::Structural(result) => {
                        let value = location.as_ref().map_or(Stored::Unknown, |v| memory.get(v));
                        let location = memory.allocate(value);
                        bindings.places.insert(result.place, location);
                    }
                    terminal_psi::OperationResult::Scalar(result) => {
                        if let Some(location) = location
                            && let Some(value) =
                                memory.get(&location).scalar_snapshot(result.scalar_type)
                        {
                            bindings.values.insert(result.id, value);
                        }
                    }
                    _ => return None,
                }
            }
            OperationKind::MoveStructuralValue { source } => {
                let location = memory.locate(bindings, source.place, &source.path)?;
                let moved = memory.allocate(memory.get(&location));
                bindings.places.insert(op.result.structural()?.place, moved);
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => {
                let source = memory.locate(bindings, value.place, &value.path)?;
                let dest = field_location(
                    module,
                    self.machine,
                    bindings,
                    memory,
                    *destination,
                    path,
                    *field,
                )?;
                memory.set(&dest, memory.get(&source));
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => {
                let location = field_location(
                    module,
                    self.machine,
                    bindings,
                    memory,
                    *source,
                    path,
                    *field,
                )?;
                let moved = memory.allocate(memory.get(&location));
                bindings.places.insert(op.result.structural()?.place, moved);
            }
            OperationKind::RegisterAccess {
                event: terminal_psi::RegisterAccessEvent::CpuPause,
                ..
            } => {
                // The processor hint does not change the state a retry observes.
            }
            OperationKind::RegisterAccess {
                event: terminal_psi::RegisterAccessEvent::InterruptControl { .. },
                ..
            } if module
                .interfaces
                .installed_interrupt_registrations
                .is_empty() =>
            {
                // Without an installed handler, a mask change cannot touch the
                // caller's storage. Installed handlers require preemption checks.
            }
            OperationKind::DecomposeStructuralValue { .. } => {
                // The checked operation transfers custody of the existing fields.
                // Its selected destructor runs only at an explicit cleanup edge.
            }
            OperationKind::AtomicAccess {
                place,
                path,
                event,
                resident_obligation: _,
            } => {
                let location = memory.locate(bindings, *place, path)?;
                if let AtomicAccessEvent::CompareExchangeOnce {
                    expected,
                    replacement,
                    custody,
                    ..
                } = event
                {
                    let result = op.result.structural()?;
                    let home = super::atomic_attempt::evaluate(
                        bindings,
                        memory,
                        location,
                        result,
                        *custody,
                        *expected,
                        *replacement,
                    )?;
                    bindings.places.insert(result.place, home);
                    return Some(());
                }
                if let AtomicAccessEvent::Store { value, .. } = event {
                    memory.set(&location, bindings.contents(value));
                    return Some(());
                }
                let result = op.result.scalar()?;
                let update = AtomicWordUpdate::from_observation(event, Some)?;
                let prior = super::operands::update_word(
                    bindings,
                    memory,
                    &location,
                    result.scalar_type,
                    update,
                    |id, lookup| lookup(id, result.scalar_type),
                );
                if !location.includes_shared()
                    && let Some(value) = prior.scalar_snapshot(result.scalar_type)
                {
                    bindings.values.insert(result.id, value);
                }
            }
            _ => {
                let result = op.result.scalar()?;
                let types = self
                    .scalar_types
                    .get_or_init(|| crate::MachineScalarIndex::new(self.machine));
                let origin = crate::scalar_operation_origin(op, result.id, types)?;
                let crate::ScalarConstantOrigin::Computed(term) = origin else {
                    return None;
                };
                let word = super::operands::result(
                    bindings,
                    memory,
                    |_, lookup| {
                        let value = |id: &ValueId| lookup(*id, types.value_type(*id)?);
                        if let Some(test) =
                            Assumption::of_operation(&op.kind, value, |id| bindings.predicate(*id))
                        {
                            return Some(Stored::from_test(test));
                        }
                        let (ty, bits) =
                            crate::inhabitation::known_scalar_value_with(&term, |id| {
                                value(&id)?.known_integer()
                            })?;
                        ScalarFact::from_integer(ty, bits).map(Stored::Scalar)
                    },
                    |left, right, arrivals| arrivals.value(left, &right),
                );
                // A checked arithmetic obligation establishes that the operation
                // returns. Its scalar value may still depend on external input.
                if let Some(word) = word {
                    bindings.values.insert(result.id, word);
                } else if crate::goal_free_scalar_leaf_semantics(op, types)
                    .ok()?
                    .is_none()
                    && crate::proof_bearing_scalar_leaf_semantics(op, types)
                        .ok()?
                        .is_none()
                {
                    return None;
                }
            }
        }
        Some(())
    }

    pub(super) fn prepare_arrival(
        &mut self,
        edge: EdgeId,
        target: BlockId,
        scalars: ScalarArguments<'_>,
        places: &[StructuralArgument],
        cleanup: &'m [TerminalAffineCleanupAction],
        memory: &mut Storage,
    ) -> Option<()> {
        let block = self.machine.block(&target)?;
        let bindings = self.bindings.arguments(
            memory,
            &block.parameters,
            &block.structural_parameters,
            scalars,
            places,
        )?;
        let mut arrival_forgotten = Vec::new();
        let mut arrival_forgotten_views = Vec::new();
        let mut arrival_async_shared = Vec::new();
        for (formal, actual) in block.structural_parameters.iter().zip(places) {
            if !is_direct_borrow(actual) {
                continue;
            }
            if self.is_place_async_shared(actual.place, &memory.async_shared_allocations)
                && !arrival_async_shared.contains(&formal.place)
            {
                arrival_async_shared.push(formal.place);
            }
            if bindings.places.get(&formal.place).is_none() {
                if actual.path.is_empty()
                    && let Some(view) = self.forgotten_views.get(&actual.place)
                {
                    arrival_forgotten_views.push((formal.place, view.clone()));
                }
                if let Some(projected) = self.locate_forgotten(actual) {
                    if projected.is_async_shared(&memory.async_shared_allocations)
                        && !arrival_async_shared.contains(&formal.place)
                    {
                        arrival_async_shared.push(formal.place);
                    }
                    arrival_forgotten.push((formal.place, projected));
                }
            }
        }
        self.arrival = Some(Arrival {
            edge,
            block,
            bindings,
            forgotten_places: arrival_forgotten,
            forgotten_views: arrival_forgotten_views,
            async_shared_places: arrival_async_shared,
            cleanup,
        });
        Some(())
    }

    pub(super) fn arrive(&mut self, certain: bool) -> Option<()> {
        const MAX_CERTAIN_BLOCK_REVISITS: usize = 256;
        let Arrival {
            block,
            bindings: binding,
            forgotten_places,
            forgotten_views,
            async_shared_places,
            ..
        } = self.arrival.take()?;
        let visits = self.visited.get(&block.id).copied().unwrap_or(0);
        const MAX_FRAME_BLOCK_VISITS: usize = 4;
        let max_visits = if certain
            || self.machine.contract.termination == semantic_vocabulary::Termination::Terminates
        {
            MAX_CERTAIN_BLOCK_REVISITS
        } else {
            MAX_FRAME_BLOCK_VISITS
        };
        if visits >= max_visits {
            return None;
        }
        self.visited.insert(block.id, visits + 1);
        if visits > 0 {
            if !self.async_shared_places.is_empty() {
                for place in rebound_places(block) {
                    self.async_shared_places.retain(|old| *old != place);
                }
            }
            for place in rebound_places(block) {
                self.forgotten_places.remove(&place);
                self.forgotten_views.remove(&place);
            }
            for op in &block.operations {
                match &op.result {
                    terminal_psi::OperationResult::Scalar(res) => {
                        self.bindings.values.remove(&res.id);
                    }
                    terminal_psi::OperationResult::Structural(res) => {
                        self.bindings.places.remove(&res.place);
                    }
                    terminal_psi::OperationResult::Unit => {}
                }
            }
        }
        for formal in &block.parameters {
            if binding.values.get(&formal.id).is_none() {
                self.bindings.values.remove(&formal.id);
            }
        }
        for formal in &block.structural_parameters {
            if binding.places.get(&formal.place).is_none() {
                self.bindings.places.remove(&formal.place);
            }
            self.async_shared_places.retain(|old| *old != formal.place);
            self.forgotten_places.remove(&formal.place);
            self.forgotten_views.remove(&formal.place);
        }
        for (place, loc) in forgotten_places {
            self.forgotten_places.insert(place, loc);
        }
        for (place, view) in forgotten_views {
            self.forgotten_views.insert(place, view);
        }
        for place in async_shared_places {
            if !self.async_shared_places.contains(&place) {
                self.async_shared_places.push(place);
            }
        }
        self.bindings.values.extend(binding.values);
        self.bindings.places.extend(binding.places);
        self.block = block;
        self.position = 0;
        self.cleanup_cursor = 0;
        self.selected_arm = None;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ContractId, MachineId, StructuralTypeId};
    use terminal_psi::{
        Block, MachineContract, StructuralMultiplicity, StructuralParameterDeclaration,
        TerminalIdentityIndex, TerminalMachine, Terminator,
    };

    fn test_machine(id: u64, parameters: Vec<(PlaceId, StructuralAccess)>) -> TerminalMachine {
        let block_id = BlockId::new(1).unwrap();
        let entry = Block::plain(
            block_id,
            vec![],
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: vec![],
            },
        );
        let mut contract = MachineContract::empty(ContractId::new(id).unwrap());
        contract.structural_parameters = parameters
            .into_iter()
            .enumerate()
            .map(
                |(position, (place, access))| StructuralParameterDeclaration {
                    place,
                    position: position as u32,
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: vec![],
                },
            )
            .collect();
        TerminalMachine {
            id: MachineId::new(id).unwrap(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            entry: block_id,
            blocks: vec![entry],
            contract,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![],
            block_entry_claims: vec![],
            call_formations: vec![],
            loan_completions: vec![],
            content_identity_reshuffles: vec![],
            content_partition_compositions: vec![],
        }
    }

    #[test]
    fn propagate_call_sharing_preserves_direct_borrows_and_refuses_owned_or_referent_paths() {
        let module = TerminalModule::declarations();
        let caller_pool = PlaceId::new(1).unwrap();
        let callee_whole = PlaceId::new(10).unwrap();
        let callee_field = PlaceId::new(11).unwrap();
        let callee_owned = PlaceId::new(12).unwrap();
        let callee_referent = PlaceId::new(13).unwrap();
        let callee_indexed = PlaceId::new(14).unwrap();

        let caller_machine = test_machine(1, vec![(caller_pool, StructuralAccess::MutableBorrow)]);
        let callee_machine = test_machine(
            2,
            vec![
                (callee_whole, StructuralAccess::MutableBorrow),
                (callee_field, StructuralAccess::SharedBorrow),
                (callee_owned, StructuralAccess::Owned),
                (callee_referent, StructuralAccess::SharedBorrow),
                (callee_indexed, StructuralAccess::SharedBorrow),
            ],
        );

        let mut memory = Storage::default();
        let pool_location = memory.allocate(Stored::Unknown);
        let mut caller_bindings = Bindings::new(&module, &caller_machine);
        caller_bindings
            .places
            .insert(caller_pool, pool_location.clone());
        let mut caller = Frame::enter(&caller_machine, caller_bindings, Destination::Unit).unwrap();

        // Simulate an opaque call with `UnknownServiceEffects` (such as `pthread_attr_init`)
        // before any async worker has been spawned.
        caller.forget_storage(&memory);
        memory.forget_storage();
        assert!(caller.bindings.places.get(&caller_pool).is_none());
        assert!(caller.forgotten_places.get(&caller_pool) == Some(&pool_location));

        let ctrl_field = StructuralPathSegment::Field(TerminalIdentityIndex(7));
        let whole_arg = StructuralArgument::whole(caller_pool, StructuralAccess::MutableBorrow);
        let mut field_arg = StructuralArgument::whole(caller_pool, StructuralAccess::SharedBorrow);
        field_arg.path.push(ctrl_field.clone());
        let owned_arg = StructuralArgument::whole(caller_pool, StructuralAccess::Owned);
        let mut referent_arg =
            StructuralArgument::whole(caller_pool, StructuralAccess::SharedBorrow);
        referent_arg.path.push(StructuralPathSegment::Referent);
        let mut indexed_arg =
            StructuralArgument::whole(caller_pool, StructuralAccess::SharedBorrow);
        indexed_arg.path.push(StructuralPathSegment::FixedIndex(0));
        let actuals = [whole_arg, field_arg, owned_arg, referent_arg, indexed_arg];

        // 1. Pre-spawn helper call: direct whole, field, and static FixedIndex borrows
        //    propagate forgotten allocation identities so a downstream async registrar can
        //    locate them, while Owned and Referent fail closed.
        let mut pre_spawn_callee = Frame::enter(
            &callee_machine,
            Bindings::new(&module, &callee_machine),
            Destination::Unit,
        )
        .unwrap();
        pre_spawn_callee.propagate_call_sharing(
            &caller,
            &actuals,
            &memory.async_shared_allocations,
        );
        assert!(pre_spawn_callee.forgotten_places.get(&callee_whole) == Some(&pool_location));
        let expected_field = pool_location.project_static_path(&[ctrl_field]).unwrap();
        assert!(pre_spawn_callee.forgotten_places.get(&callee_field) == Some(&expected_field));
        let expected_indexed = pool_location
            .project_static_path(&[StructuralPathSegment::FixedIndex(0)])
            .unwrap();
        assert!(pre_spawn_callee.forgotten_places.get(&callee_indexed) == Some(&expected_indexed));
        assert!(
            pre_spawn_callee
                .forgotten_places
                .get(&callee_owned)
                .is_none()
        );
        assert!(
            pre_spawn_callee
                .forgotten_places
                .get(&callee_referent)
                .is_none()
        );
        assert!(pre_spawn_callee.async_shared_places.is_empty());

        // 2. Post-spawn wait call: once the worker registers `pool_location`, promoting
        //    forgotten places marks `caller_pool` async-shared, and downstream calls
        //    inherit `async_shared_places` on direct non-Referent borrows only.
        memory.mark_async_shared(&pool_location);
        caller.promote_forgotten_async_shared(&memory.async_shared_allocations);
        assert!(caller.async_shared_places.contains(&caller_pool));

        let mut post_spawn_callee = Frame::enter(
            &callee_machine,
            Bindings::new(&module, &callee_machine),
            Destination::Unit,
        )
        .unwrap();
        post_spawn_callee.propagate_call_sharing(
            &caller,
            &actuals,
            &memory.async_shared_allocations,
        );
        assert!(
            post_spawn_callee
                .async_shared_places
                .contains(&callee_whole)
        );
        assert!(
            post_spawn_callee
                .async_shared_places
                .contains(&callee_field)
        );
        assert!(
            post_spawn_callee
                .async_shared_places
                .contains(&callee_indexed)
        );
        assert!(
            !post_spawn_callee
                .async_shared_places
                .contains(&callee_owned)
        );
        assert!(
            !post_spawn_callee
                .async_shared_places
                .contains(&callee_referent)
        );
    }

    #[test]
    fn arrival_preserves_post_opaque_direct_borrows_and_intersects_on_join() {
        let module = TerminalModule::declarations();
        let entry_block = BlockId::new(1).unwrap();
        let target_block = BlockId::new(2).unwrap();
        let caller_pool = PlaceId::new(1).unwrap();
        let target_borrow = PlaceId::new(20).unwrap();
        let target_owned = PlaceId::new(21).unwrap();

        let mut target = Block::plain(
            target_block,
            vec![],
            Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: vec![],
            },
        );
        for (position, (place, access)) in [
            (target_borrow, StructuralAccess::MutableBorrow),
            (target_owned, StructuralAccess::Owned),
        ]
        .into_iter()
        .enumerate()
        {
            target
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: position as u32,
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: vec![],
                });
        }
        let mut contract = MachineContract::empty(ContractId::new(3).unwrap());
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: caller_pool,
                position: 0,
                structural_type: StructuralTypeId::new(1).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            });
        let machine = TerminalMachine {
            id: MachineId::new(3).unwrap(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            entry: entry_block,
            blocks: vec![
                Block::plain(
                    entry_block,
                    vec![],
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: vec![],
                    },
                ),
                target,
            ],
            contract,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![],
            block_entry_claims: vec![],
            call_formations: vec![],
            loan_completions: vec![],
            content_identity_reshuffles: vec![],
            content_partition_compositions: vec![],
        };

        let mut memory = Storage::default();
        let pool_location = memory.allocate(Stored::Unknown);
        let mut bindings = Bindings::new(&module, &machine);
        bindings.places.insert(caller_pool, pool_location.clone());
        let mut shared_arm = Frame::enter(&machine, bindings, Destination::Unit).unwrap();
        let mut unshared_arm = shared_arm.clone();

        // Both arms forget storage; only `shared_arm` marks `pool_location` async-shared.
        shared_arm.forget_storage(&memory);
        unshared_arm.forget_storage(&memory);
        memory.forget_storage();
        memory.mark_async_shared(&pool_location);
        shared_arm.promote_forgotten_async_shared(&memory.async_shared_allocations);

        let actuals = [
            StructuralArgument::whole(caller_pool, StructuralAccess::MutableBorrow),
            StructuralArgument::whole(caller_pool, StructuralAccess::Owned),
        ];
        shared_arm
            .prepare_arrival(
                EdgeId::new(1).unwrap(),
                target_block,
                ScalarArguments::Values(&[]),
                &actuals,
                &[],
                &mut memory,
            )
            .unwrap();
        let mut unshared_memory = Storage::default();
        unshared_arm
            .prepare_arrival(
                EdgeId::new(1).unwrap(),
                target_block,
                ScalarArguments::Values(&[]),
                &actuals,
                &[],
                &mut unshared_memory,
            )
            .unwrap();

        // Joining an async-shared arrival with an unshared arrival must fail closed
        // on `async_shared_places` while retaining the common forgotten identity.
        let mut joined_arrival = shared_arm.arrival.clone().unwrap();
        joined_arrival.join_sharing(unshared_arm.arrival.as_ref().unwrap());
        assert!(joined_arrival.async_shared_places.is_empty());
        assert!(
            joined_arrival
                .forgotten_places
                .contains(&(target_borrow, pool_location.clone()))
        );
        assert!(
            !joined_arrival
                .forgotten_places
                .iter()
                .any(|(place, _)| *place == target_owned)
        );

        // Arriving on `shared_arm` transfers `target_borrow` as async-shared and keeps
        // the `Owned` parameter private.
        shared_arm.arrive(true).unwrap();
        assert!(shared_arm.async_shared_places.contains(&target_borrow));
        assert!(!shared_arm.async_shared_places.contains(&target_owned));
        assert!(shared_arm.forgotten_places.get(&target_borrow) == Some(&pool_location));
        assert!(shared_arm.forgotten_places.get(&target_owned).is_none());
    }

    #[test]
    fn forgotten_run_slice_view_projects_fixed_index_and_isolates_siblings() {
        let module = TerminalModule::declarations();
        let pool_run = PlaceId::new(1).unwrap();
        let pool_slice = PlaceId::new(2).unwrap();
        let bounded_slice = PlaceId::new(3).unwrap();
        let callee_elem0 = PlaceId::new(10).unwrap();
        let callee_elem0_field = PlaceId::new(11).unwrap();
        let callee_elem1 = PlaceId::new(12).unwrap();
        let callee_oob = PlaceId::new(13).unwrap();
        let callee_owned = PlaceId::new(14).unwrap();
        let callee_referent = PlaceId::new(15).unwrap();

        let caller_machine = test_machine(
            1,
            vec![
                (pool_run, StructuralAccess::MutableBorrow),
                (pool_slice, StructuralAccess::MutableBorrow),
                (bounded_slice, StructuralAccess::MutableBorrow),
            ],
        );
        let callee_machine = test_machine(
            2,
            vec![
                (callee_elem0, StructuralAccess::MutableBorrow),
                (callee_elem0_field, StructuralAccess::SharedBorrow),
                (callee_elem1, StructuralAccess::MutableBorrow),
                (callee_oob, StructuralAccess::SharedBorrow),
                (callee_owned, StructuralAccess::Owned),
                (callee_referent, StructuralAccess::SharedBorrow),
            ],
        );

        let mut memory = Storage::default();
        let run_location = memory.allocate(Stored::Unknown);
        let slice_location =
            memory.allocate(Stored::View(Views::new(run_location.clone(), 0..u64::MAX)));
        let bounded_location =
            memory.allocate(Stored::View(Views::new(run_location.clone(), 0..1)));
        let mut caller_bindings = Bindings::new(&module, &caller_machine);
        caller_bindings
            .places
            .insert(pool_run, run_location.clone());
        caller_bindings.places.insert(pool_slice, slice_location);
        caller_bindings
            .places
            .insert(bounded_slice, bounded_location);

        // Before `forget_storage`, indexing `pool_slice[0]` resolves to `run_location[0]`.
        let elem0_before = memory
            .locate(
                &caller_bindings,
                pool_slice,
                &[StructuralPathSegment::FixedIndex(0)],
            )
            .unwrap();

        let mut caller = Frame::enter(&caller_machine, caller_bindings, Destination::Unit).unwrap();
        caller.forget_storage(&memory);
        memory.forget_storage();

        // Simulate `pthread_create` marking element 0 of the `Run` async-shared.
        memory.mark_async_shared(&elem0_before);
        caller.promote_forgotten_async_shared(&memory.async_shared_allocations);
        // The whole `pool_run` and `pool_slice` are NOT async-shared, only element 0.
        assert!(!caller.is_place_async_shared(pool_run, &memory.async_shared_allocations));
        assert!(!caller.is_place_async_shared(pool_slice, &memory.async_shared_allocations));

        let ctrl_field = StructuralPathSegment::Field(TerminalIdentityIndex(9));
        let mut elem0_arg = StructuralArgument::whole(pool_slice, StructuralAccess::MutableBorrow);
        elem0_arg.path.push(StructuralPathSegment::FixedIndex(0));

        let mut elem0_field_arg =
            StructuralArgument::whole(pool_slice, StructuralAccess::SharedBorrow);
        elem0_field_arg
            .path
            .push(StructuralPathSegment::FixedIndex(0));
        elem0_field_arg.path.push(ctrl_field.clone());

        let mut elem1_arg = StructuralArgument::whole(pool_slice, StructuralAccess::MutableBorrow);
        elem1_arg.path.push(StructuralPathSegment::FixedIndex(1));

        let mut oob_arg = StructuralArgument::whole(bounded_slice, StructuralAccess::SharedBorrow);
        oob_arg.path.push(StructuralPathSegment::FixedIndex(1));

        let mut owned_elem0_arg = StructuralArgument::whole(pool_slice, StructuralAccess::Owned);
        owned_elem0_arg
            .path
            .push(StructuralPathSegment::FixedIndex(0));

        let mut referent_elem0_arg =
            StructuralArgument::whole(pool_slice, StructuralAccess::SharedBorrow);
        referent_elem0_arg
            .path
            .push(StructuralPathSegment::FixedIndex(0));
        referent_elem0_arg
            .path
            .push(StructuralPathSegment::Referent);

        let actuals = [
            elem0_arg,
            elem0_field_arg,
            elem1_arg,
            oob_arg,
            owned_elem0_arg,
            referent_elem0_arg,
        ];

        let mut callee = Frame::enter(
            &callee_machine,
            Bindings::new(&module, &callee_machine),
            Destination::Unit,
        )
        .unwrap();
        callee.propagate_call_sharing(&caller, &actuals, &memory.async_shared_allocations);

        // Positive: `pool_slice[0]` and `pool_slice[0].ctrl` resolve through the forgotten
        // view to `run_location[0]` / `run_location[0].ctrl` and inherit async-sharing.
        assert!(callee.forgotten_places.get(&callee_elem0) == Some(&elem0_before));
        assert!(callee.async_shared_places.contains(&callee_elem0));
        let expected_elem0_field = elem0_before.project_static_path(&[ctrl_field]).unwrap();
        assert!(callee.forgotten_places.get(&callee_elem0_field) == Some(&expected_elem0_field));
        assert!(callee.async_shared_places.contains(&callee_elem0_field));

        // Negative: sibling `pool_slice[1]` keeps its distinct location and is NOT async-shared.
        let expected_elem1 = run_location
            .project_static_path(&[StructuralPathSegment::FixedIndex(1)])
            .unwrap();
        assert!(callee.forgotten_places.get(&callee_elem1) == Some(&expected_elem1));
        assert!(!callee.async_shared_places.contains(&callee_elem1));

        // Negative: out-of-bounds FixedIndex, Owned copy, and Referent indirection fail closed.
        assert!(callee.forgotten_places.get(&callee_oob).is_none());
        assert!(!callee.async_shared_places.contains(&callee_oob));
        assert!(callee.forgotten_places.get(&callee_owned).is_none());
        assert!(!callee.async_shared_places.contains(&callee_owned));
        assert!(callee.forgotten_places.get(&callee_referent).is_none());
        assert!(!callee.async_shared_places.contains(&callee_referent));
    }
}
