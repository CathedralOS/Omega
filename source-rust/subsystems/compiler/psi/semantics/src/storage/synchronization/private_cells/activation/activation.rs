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
    pub(super) cleanup: &'m [TerminalAffineCleanupAction],
    block: &'m Block,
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
            async_shared_places: Vec::new(),
            return_to,
            scalar_types: Rc::default(),
        })
    }
    pub(super) fn forget_storage(
        &mut self,
        async_shared_allocations: &[(usize, Vec<terminal_psi::StructuralPathSegment>)],
    ) {
        for (place, loc) in self.bindings.places.entries() {
            if !async_shared_allocations.is_empty()
                && loc.is_async_shared(async_shared_allocations)
                && !self.async_shared_places.contains(place)
            {
                self.async_shared_places.push(*place);
            }
            self.forgotten_places.insert(*place, loc.clone());
        }
        self.bindings.places = BranchFacts::default();
        if let Some(arrival) = &mut self.arrival {
            arrival.bindings.places = BranchFacts::default();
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
                let contents = memory
                    .locate(bindings, source.place, &source.path)
                    .map_or(Stored::Unknown, Stored::Reference);
                bindings
                    .places
                    .insert(op.result.structural()?.place, memory.allocate(contents));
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
        self.arrival = Some(Arrival {
            edge,
            block,
            bindings,
            cleanup,
        });
        Some(())
    }

    pub(super) fn arrive(&mut self, certain: bool) -> Option<()> {
        const MAX_CERTAIN_BLOCK_REVISITS: usize = 256;
        let Arrival {
            block,
            bindings: binding,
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
