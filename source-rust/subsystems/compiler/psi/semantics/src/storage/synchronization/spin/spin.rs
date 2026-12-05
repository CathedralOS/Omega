//! Derive the condition under which a checked activation must retry. A single
//! cell can change as part of the observation. Read-only waits may combine
//! several observations along different paths to the retry edge.

mod cases;
mod condition;
#[path = "observations/observations.rs"]
mod observations;
mod orbit;
mod returned;
pub(super) use orbit::{Orbit, Trip};
mod subject;
use subject::Subjects;
pub(super) use subject::{Subject, fixed_extent, type_path};
mod update;
pub(super) use condition::Comparison;
pub(super) use condition::Operand;
pub(super) use condition::SpinCondition;
pub(super) use observations::Observation;
pub(super) use update::{AtomicWordUpdate, CellUpdate};

use super::facts::Facts;
use cases::CaseValue;
use language_core::atomic::AtomicCompareExchangeOutcomeCase as Attempt;

use crate::synchronization::Scalar;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, ScalarType, ValueId};
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationKind, OperationResult, StructuralArgument,
    StructuralPathSegment, TargetMachineCallable, TerminalMachine, TerminalModule, Terminator,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpinWait(pub(super) WaitRule);

impl SpinWait {
    /// A retry can release itself even when the caller has no storage facts.
    pub(super) fn can_block_without_inputs(&self) -> bool {
        match &self.0 {
            WaitRule::Cell(cell) => {
                let update = cell
                    .update
                    .try_map(|operand| operand.literal().map(super::progress::ScalarFact::Literal));
                cell.while_value
                    .failure(None, None, update, &Default::default())
                    .is_some()
            }
            WaitRule::Periodic(cell) => cell
                .while_value
                .failure(None, None, Some(CellUpdate::Observe), &Default::default())
                .is_some(),
            WaitRule::Observations(predicate) => {
                predicate.evaluate(
                    |_, _| (Observation::Unproved, None::<((), SpinCondition)>),
                    |_, _| Err(Observation::Unproved),
                    Operand::literal,
                ) != Observation::Known(false)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum WaitRule {
    Cell(CellWait),
    Periodic(CellWait<Orbit<Operand>>),
    Observations(observations::Predicate),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CellWait<U = CellUpdate<Operand>> {
    pub(super) subject: Subject,
    pub(super) while_value: SpinCondition,
    pub(super) update: U,
}

pub(super) fn constant(operation: &Operation) -> Option<Scalar> {
    match operation.kind {
        OperationKind::IntegerConstant { value } => {
            let ScalarType::Integer(scalar_type) = operation.result.scalar()?.scalar_type else {
                return None;
            };
            Some(Scalar::Integer { scalar_type, value })
        }
        OperationKind::BooleanConstant { value } => Some(Scalar::Boolean(value)),
        OperationKind::SelectMachine { descriptor } => {
            let ScalarType::Callable(contract) = operation.result.scalar()?.scalar_type else {
                return None;
            };
            Some(Scalar::Callable {
                contract,
                descriptor,
            })
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Literal(Scalar),
    Observed,
    Masked(Operand),
    Argument(Operand),
    Test(SpinCondition),
}

impl From<Operand> for Word {
    fn from(operand: Operand) -> Self {
        match operand {
            Operand::Literal(value) => Self::Literal(value),
            Operand::Parameter { .. } => Self::Argument(operand),
        }
    }
}

impl Word {
    fn operand(self) -> Option<Operand> {
        match self {
            Self::Literal(value) => Some(Operand::Literal(value)),
            Self::Argument(value) => Some(value),
            _ => None,
        }
    }

    fn bitwise_and(self, other: Self) -> Option<Self> {
        let (word, mask) = if let Some(operand) = other.operand() {
            (self, operand)
        } else {
            (other, self.operand()?)
        };
        match word {
            Self::Observed => Some(Self::Masked(mask)),
            Self::Masked(prior) => Some(Self::Masked(mask.intersect(Some(prior))?)),
            Self::Literal(left) => Some(Self::Literal(condition::masked(
                left,
                Some(mask.literal()?),
            )?)),
            _ => None,
        }
    }

    fn compare(self, comparison: Comparison, positive: bool) -> Option<Self> {
        let condition = SpinCondition {
            comparison,
            positive,
        };
        match self {
            Self::Observed => Some(Self::Test(condition)),
            Self::Masked(mask) => Some(Self::Test(SpinCondition {
                comparison: Comparison {
                    mask: Some(mask),
                    ..comparison
                },
                positive,
            })),
            Self::Test(mut test) if comparison.order.is_eq() => {
                let Scalar::Boolean(value) = comparison.pivot.literal()? else {
                    return None;
                };
                test.positive = test.positive == (value == positive);
                Some(Self::Test(test))
            }
            Self::Test(_) | Self::Argument(_) => None,
            Self::Literal(value) => Some(Self::Literal(Scalar::Boolean(condition.matches(value)?))),
        }
    }

    fn equal(self, value: Scalar) -> Option<Self> {
        self.compare(Comparison::equal(value), true)
    }
}

pub(super) struct ForwardedWait {
    pub(super) callee: TargetMachineCallable,
    borrowed: Vec<Subject>,
    scalars: Vec<Option<Operand>>,
}

impl SpinWait {
    pub(super) fn single_cell(&self) -> Option<&CellWait> {
        match &self.0 {
            WaitRule::Cell(cell) => Some(cell),
            _ => None,
        }
    }

    /// Restate every observed place in the consumer's coordinates. A partial
    /// translation cannot establish the original retry condition.
    pub(super) fn map_subjects(
        &mut self,
        mut map: impl FnMut(&mut Subject) -> Option<()>,
    ) -> Option<()> {
        match &mut self.0 {
            WaitRule::Cell(cell) => map(&mut cell.subject)?,
            WaitRule::Periodic(cell) => map(&mut cell.subject)?,
            WaitRule::Observations(predicate) => {
                for subject in predicate.subjects() {
                    map(subject)?;
                }
            }
        }
        Some(())
    }

    pub(super) fn map_predicate_operands(
        &mut self,
        remap: impl Copy + Fn(Operand) -> Option<Operand>,
    ) -> Option<()> {
        match &mut self.0 {
            WaitRule::Cell(cell) => {
                cell.while_value.comparison.substitute(remap)?;
                cell.update = cell.update.try_map(remap)?;
            }
            WaitRule::Periodic(cell) => {
                cell.while_value.comparison.substitute(remap)?;
                cell.update = cell.update.try_map(remap)?;
            }
            WaitRule::Observations(predicate) => {
                predicate.substitute(remap)?;
            }
        }
        Some(())
    }
}

impl ForwardedWait {
    /// Substitute the actual borrowed argument for each formal in the predicate.
    pub(super) fn apply(&self, mut spin: SpinWait) -> Option<SpinWait> {
        spin.map_predicate_operands(|operand| self.scalar(operand))?;
        spin.map_subjects(|subject| self.apply_subject(subject))?;
        Some(spin)
    }

    pub(super) fn apply_subject(&self, subject: &mut Subject) -> Option<()> {
        let supplied = self.borrowed.get(subject.parameter)?;
        subject.forwarded(supplied, |operand| self.scalar(operand))
    }

    fn scalar(&self, operand: Operand) -> Option<Operand> {
        match operand {
            Operand::Literal(_) => Some(operand),
            Operand::Parameter {
                position,
                scalar_type,
            } => self
                .scalars
                .get(position)
                .copied()
                .flatten()
                .filter(|actual| actual.scalar_type() == scalar_type),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Read {
    site: OperationId,
    cell: Subject,
    update: AtomicWordUpdate,
    single_attempt: bool,
}

#[derive(Default)]
struct Trace {
    follow_scalar_observations: bool,
    cases: Facts<PlaceId, CaseValue>,
    vacant: Facts<PlaceId, ()>,
    subjects: Subjects,
    forwarded: Option<ForwardedWait>,
    values: Facts<ValueId, Word>,
    read: Option<Read>,
    tested: Option<Comparison>,
}

/// A new trip through a block must agree on the original resource and values
/// of its formals. Merely seeing the same instruction twice is insufficient.
fn bind<K: Ord, V: Eq>(bindings: &mut Facts<K, V>, key: K, value: V) -> Option<()> {
    if let Some(prior) = bindings.get(&key) {
        return (*prior == value).then_some(());
    }
    bindings.insert(key, value);
    Some(())
}

/// Scalar arguments are already evaluated. Lending an argument to a checked
/// empty body leaves the observed cell unchanged when the call returns.
fn inert_unit_call(module: &TerminalModule, operation: &Operation) -> bool {
    let Some(call) = operation.declared_invocation() else {
        return false;
    };
    if !matches!(operation.result, OperationResult::Unit)
        || !call.claim_transfers.is_empty()
        || !call.completion_receipts.is_empty()
        || !call.crash_continuations.is_empty()
    {
        return false;
    }
    if let TargetMachineCallable::Machine(callee) = call.callee
        && call.structural_arguments.iter().all(|argument| {
            matches!(
                argument.access,
                terminal_psi::reading_borrow_pair_pattern!()
            )
        })
        && let Some(callee) = module.machine(callee)
        && let Some(entry) = callee.block(&callee.entry)
        && entry.operations.is_empty()
        && matches!(&entry.terminator, Terminator::ReturnUnit { cleanup_actions, .. } if cleanup_actions.is_empty())
    {
        return true;
    }
    false
}

impl Trace {
    fn scalar(&self, value: ValueId) -> Option<Word> {
        self.values.get(&value).copied()
    }

    fn subject(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Option<Subject> {
        self.subjects.subject(module, machine, place, path, |id| {
            self.scalar(id)?.operand()
        })
    }

    fn call_arguments(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        call: &terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>,
    ) -> Option<ForwardedWait> {
        let borrowed = call
            .structural_arguments
            .iter()
            .map(|actual| {
                if !matches!(actual.access, terminal_psi::reading_borrow_pair_pattern!()) {
                    return None;
                }
                self.subject(module, machine, actual.place, &actual.path)
            })
            .collect::<Option<_>>()?;
        Some(ForwardedWait {
            callee: call.callee,
            borrowed,
            scalars: call
                .arguments
                .iter()
                .map(|id| self.scalar(*id).and_then(Word::operand))
                .collect(),
        })
    }

    fn operation(
        &mut self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        operation: &Operation,
        outcome: Attempt,
    ) -> Option<bool> {
        if let Some(call) = operation.declared_invocation() {
            if !call.claim_transfers.is_empty()
                || !call.completion_receipts.is_empty()
                || !call.crash_continuations.is_empty()
            {
                return None;
            }
            if let Some(result) = operation.result.scalar() {
                if !self.follow_scalar_observations {
                    return None;
                }
                let args = self.call_arguments(module, machine, &call)?;
                let (read, tested, returned_word) = returned::observation(module, args, outcome)?;
                self.observe(operation.id, read.cell, read.update, read.single_attempt)?;
                if let Some(comparison) = tested {
                    self.test(comparison)?;
                }
                bind(&mut self.values, result.id, returned_word)?;
                return Some(true);
            }
            if !matches!(operation.result, OperationResult::Unit) {
                return None;
            }
            if inert_unit_call(module, operation) {
                return Some(false);
            }
            if self.forwarded.is_some() {
                return None;
            }
            self.forwarded = Some(self.call_arguments(module, machine, &call)?);
            return Some(false);
        }
        match &operation.kind {
            OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                let supplied = self.subject(module, machine, source.place, &source.path)?;
                bind(
                    &mut self.subjects.borrows,
                    operation.result.as_structural()?.place,
                    supplied,
                )?;
                return Some(false);
            }
            OperationKind::ReleaseReference { source, path } if path.is_empty() => {
                self.subjects.borrows.remove(source)?;
                return Some(false);
            }
            _ => {}
        }
        if let OperationKind::StoreStructuralField {
            disposition: terminal_psi::StructuralStoreDisposition::Vacant,
            destination,
            path,
            field: None,
            value,
        } = &operation.kind
        {
            // A move into a fresh local is a change of home for this exact
            // case. It cannot write through the caller's borrowed resource.
            if !path.is_empty()
                || !value.path.is_empty()
                || value.access != terminal_psi::StructuralAccess::Owned
            {
                return None;
            }
            self.vacant.remove(destination)?;
            let case = self.cases.remove(&value.place)?;
            bind(&mut self.cases, *destination, case)?;
            return Some(false);
        }
        if let Some(result) = operation.result.as_structural() {
            return self.case_result(module, machine, operation, result, outcome);
        }
        let result = operation.result.scalar()?.id;
        let mut reads = false;
        let value = if let Some(constant) = constant(operation) {
            Word::Literal(constant)
        } else {
            match &operation.kind {
                OperationKind::AtomicAccess {
                    place,
                    path,
                    event,
                    resident_obligation: _,
                } => {
                    let update =
                        AtomicWordUpdate::from_observation(event, |id| self.scalar(id)?.operand())?;
                    self.observe(
                        operation.id,
                        self.subject(module, machine, *place, path)?,
                        update,
                        false,
                    )?;
                    reads = true;
                    Word::Observed
                }
                OperationKind::StructuralCaseMembership { source, path, case }
                    if path.is_empty() =>
                {
                    Word::Literal(Scalar::Boolean(self.cases.get(source)?.is(*case)))
                }
                OperationKind::IntegerBitwiseAnd { left, right } => {
                    self.scalar(*left)?.bitwise_and(self.scalar(*right)?)?
                }
                OperationKind::BooleanNot { operand } => {
                    self.scalar(*operand)?.equal(Scalar::Boolean(false))?
                }
                OperationKind::IntegerEqual { left, right }
                | OperationKind::BooleanEqual { left, right }
                | OperationKind::IntegerLessThan { left, right }
                | OperationKind::IntegerLessOrEqual { left, right } => {
                    let (_, _, order, positive) = Comparison::operands(&operation.kind)?;
                    let left = self.scalar(*left)?;
                    let right = self.scalar(*right)?;
                    if let Some(pivot) = right.operand() {
                        left.compare(
                            Comparison {
                                pivot,
                                order,
                                mask: None,
                            },
                            positive,
                        )?
                    } else {
                        right.compare(
                            Comparison {
                                pivot: left.operand()?,
                                order: order.reverse(),
                                mask: None,
                            },
                            positive,
                        )?
                    }
                }
                _ => return None,
            }
        };
        bind(&mut self.values, result, value)?;
        Some(reads)
    }

    fn observe(
        &mut self,
        site: OperationId,
        cell: Subject,
        update: AtomicWordUpdate,
        single_attempt: bool,
    ) -> Option<()> {
        let read = Read {
            site,
            cell,
            update,
            single_attempt,
        };
        if self.read.as_ref().is_some_and(|seen| *seen != read) {
            return None;
        }
        self.read = Some(read);
        Some(())
    }

    fn test(&mut self, value: Comparison) -> Option<()> {
        if self.tested.is_some_and(|prior| prior != value) {
            return None;
        }
        self.tested = Some(value);
        Some(())
    }

    fn branch(&mut self, condition: ValueId, equal_case: bool) -> Option<bool> {
        let condition = match self.scalar(condition)? {
            Word::Literal(Scalar::Boolean(known)) => return Some(known),
            Word::Literal(_) | Word::Masked(_) | Word::Argument(_) => return None,
            Word::Observed => SpinCondition {
                comparison: Comparison::equal(Scalar::Boolean(true)),
                positive: true,
            },
            Word::Test(condition) => condition,
        };
        self.test(condition.comparison)?;
        Some(equal_case == condition.positive)
    }

    fn transfer(
        &mut self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        dest: &terminal_psi::Block,
        arguments: Arguments<'_>,
        places: &[StructuralArgument],
    ) -> Option<()> {
        if arguments.len() != dest.parameters.len()
            || places.len() != dest.structural_parameters.len()
        {
            return None;
        }
        for (index, formal) in dest.parameters.iter().enumerate() {
            let supplied = match arguments {
                Arguments::Values(ids) => self.scalar(ids[index])?,
                Arguments::Case(place, fields) => self.cases.get(&place)?.payload(fields[index])?,
            };
            bind(&mut self.values, formal.id, supplied)?;
        }
        for (formal, actual) in dest.structural_parameters.iter().zip(places) {
            if formal.access == terminal_psi::StructuralAccess::Owned
                && actual.access == terminal_psi::StructuralAccess::Owned
                && actual.path.is_empty()
            {
                let supplied = self.cases.get(&actual.place)?.clone();
                bind(&mut self.cases, formal.place, supplied)?;
                continue;
            }
            if !matches!(formal.access, terminal_psi::reading_borrow_pair_pattern!())
                || !matches!(actual.access, terminal_psi::reading_borrow_pair_pattern!())
            {
                return None;
            }
            let supplied = self.subject(module, machine, actual.place, &actual.path)?;
            bind(&mut self.subjects.places, formal.place, supplied)?;
        }
        Some(())
    }
}

enum Arguments<'a> {
    Values(&'a [ValueId]),
    Case(PlaceId, &'a [semantic_vocabulary::StructuralFieldId]),
}

impl Arguments<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Values(args) => args.len(),
            Self::Case(_, fields) => fields.len(),
        }
    }
}

#[derive(PartialEq, Eq)]
enum Completion {
    Returns,
    Retries,
}

/// Follow one equality outcome. On a single-attempt operation the matched
/// observation has two distinct paths, committed and uncommitted.
fn trace(
    module: &TerminalModule,
    machine: &TerminalMachine,
    outcome: Attempt,
    follow_scalar_observations: bool,
) -> Option<(Trace, Completion)> {
    let mut state = Trace {
        follow_scalar_observations,
        subjects: Subjects::at_entry(machine),
        values: Operand::formals(machine, Word::Argument),
        ..Trace::default()
    };
    let mut seen = Facts::<BlockId, usize>::default();
    let mut block = machine.block(&machine.entry)?;
    let mut observations = 0;
    let completion = loop {
        if let Some(prior) = seen.insert(block.id, observations) {
            // A permanently spinning branch that never rereads the cell has a
            // different enabling condition.
            if prior == observations {
                return None;
            }
            break Completion::Retries;
        }
        for operation in &block.operations {
            observations += usize::from(state.operation(module, machine, operation, outcome)?);
        }
        let (next, arguments, places, cleanup) = match &block.terminator {
            Terminator::ReturnUnit {
                cleanup_actions, ..
            } if cleanup_actions.is_empty() => break Completion::Returns,
            Terminator::Jump {
                target,
                arguments,
                structural_arguments,
                cleanup_actions,
                ..
            } => (
                target,
                Arguments::Values(arguments),
                structural_arguments,
                cleanup_actions,
            ),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let edge = if state.branch(*condition, outcome != Attempt::Mismatched)? {
                    when_true
                } else {
                    when_false
                };
                (
                    &edge.target,
                    Arguments::Values(&edge.arguments),
                    &edge.structural_arguments,
                    &edge.cleanup_actions,
                )
            }
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } if path.is_empty() => {
                let known = state.cases.get(source)?;
                let edge = cases.iter().find(|edge| known.is(edge.case))?;
                (
                    &edge.target,
                    Arguments::Case(*source, &edge.payload_fields),
                    &edge.structural_arguments,
                    &edge.cleanup_actions,
                )
            }
            _ => return None,
        };
        // A case edge captures scalar payloads, then discards the matched
        // affine temporary. Its construction established a scalar-only value
        // with no nominal cleanup or retained claim.
        let discard = match cleanup.as_slice() {
            [] => None,
            [terminal_psi::TerminalAffineCleanupAction::DiscardRoot(root)]
                if matches!(arguments, Arguments::Case(source, _) if source == *root)
                    && places.is_empty() =>
            {
                Some(*root)
            }
            _ => return None,
        };
        block = machine.block(next)?;
        state.transfer(module, machine, block, arguments, places)?;
        if let Some(root) = discard {
            state.cases.remove(&root)?;
        }
    };
    Some((state, completion))
}

pub fn spin_wait(module: &TerminalModule, machine: &TerminalMachine) -> Option<SpinWait> {
    spin_observation(module, machine).map(|(_, wait)| wait)
}

/// Returns true iff `machine`'s control-flow graph contains a directed cycle.
/// Block IDs are not guaranteed to be topologically ordered, so a DAG edge
/// whose target has a lower ID than its source is not a cycle.
pub(super) fn has_control_cycle(machine: &TerminalMachine) -> bool {
    let count = machine.blocks.len();
    if count == 0 {
        return false;
    }
    let mut by_id = Facts::default();
    let mut dense = true;
    for (slot, block) in machine.blocks.iter().enumerate() {
        if block.id.get() != (slot as u64) + 1 {
            dense = false;
        }
        by_id.insert(block.id, slot);
    }
    let slot_of = |id: BlockId| -> Option<usize> {
        if dense {
            let idx = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (idx < count).then_some(idx)
        } else {
            by_id.get(&id).copied()
        }
    };
    // 0 = unvisited, 1 = active on DFS stack, 2 = finished.
    let mut color = vec![0u8; count];
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..count {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, 0));
        while let Some((node, next_edge)) = stack.last_mut() {
            let edges = machine.blocks[*node].terminator.successor_edges();
            if *next_edge < edges.len() {
                let target = edges[*next_edge].1;
                *next_edge += 1;
                let Some(target_slot) = slot_of(target) else {
                    continue;
                };
                match color[target_slot] {
                    1 => return true,
                    0 => {
                        color[target_slot] = 1;
                        stack.push((target_slot, 0));
                    }
                    _ => {}
                }
            } else {
                color[*node] = 2;
                stack.pop();
            }
        }
    }
    false
}

fn block_reaches(machine: &TerminalMachine, start: BlockId, goal: BlockId) -> bool {
    let mut visited = Facts::<BlockId, ()>::default();
    let mut stack = vec![start];
    while let Some(current) = stack.pop() {
        if current == goal {
            return true;
        }
        if visited.insert(current, ()).is_some() {
            continue;
        }
        let Some(block) = machine.block(&current) else {
            continue;
        };
        for (_, target) in block.terminator.successor_edges() {
            if visited.get(&target).is_none() {
                stack.push(target);
            }
        }
    }
    false
}

/// A local atomic retry both observes a cell and traverses a control cycle.
pub(super) fn may_any_machine_spin(module: &TerminalModule) -> bool {
    returned::may_any_machine_spin(module)
}

pub(super) fn may_spin(module: &TerminalModule, machine: &TerminalMachine) -> bool {
    has_control_cycle(machine)
        && machine.operations().any(|op| {
            matches!(op.kind, OperationKind::AtomicAccess { event, .. }
                if !matches!(event, AtomicAccessEvent::Store { .. }))
                || op.declared_invocation().is_some_and(|call| {
                    !call.structural_arguments.is_empty()
                        && returned::may_observe(module, call.callee)
                })
        })
}

/// Returns true when `machine` has a control cycle whose branch decision
/// depends transitively on an atomic observation (directly or through a helper
/// returning a scalar or structural value) and whose back-edge passes unchanged
/// structural arguments and unchanged branch-relevant scalar arguments back to
/// the loop header.
///
/// Used as a fail-closed guard when symbolic execution bails out of an
/// unmodeled atomic spin loop: pure loops with incidental atomic loads and
/// retries that advance an index, cell, or branch-relevant scalar return false,
/// while unused loop counters (e.g. `ticks +% 1`) cannot mask an infinite spin.
pub(super) fn has_atomic_dependent_same_arg_cycle(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> bool {
    // 1. Collect scalar values and structural places tainted by an atomic
    //    observation (directly or through a helper that may observe an atomic cell).
    let mut observed_callees = Facts::<semantic_vocabulary::MachineId, bool>::default();
    let mut callee_may_observe = |callee: TargetMachineCallable| -> bool {
        let TargetMachineCallable::Machine(id) = callee else {
            return false;
        };
        if let Some(&known) = observed_callees.get(&id) {
            return known;
        }
        let observed = returned::may_observe(module, callee);
        observed_callees.insert(id, observed);
        observed
    };
    let mut tainted_values = Facts::<ValueId, ()>::default();
    let mut tainted_places = Facts::<PlaceId, ()>::default();
    let mut changed = true;
    while changed {
        changed = false;
        for block in &machine.blocks {
            for op in &block.operations {
                let is_source = match &op.kind {
                    OperationKind::AtomicAccess { event, .. } => {
                        !matches!(event, AtomicAccessEvent::Store { .. })
                    }
                    _ => {
                        op.kind.callable_invocation().is_some()
                            || op.declared_invocation().is_some_and(|call| {
                                !call.structural_arguments.is_empty()
                                    && callee_may_observe(call.callee)
                            })
                    }
                };
                let mut uses_tainted_scalar = false;
                if let Some(call) = op.declared_invocation()
                    && op.result.scalar().is_some()
                {
                    // For a direct call returning a scalar, only propagate taint from
                    // arguments whose formal parameter actually influences the return.
                    for (index, arg) in call.arguments.iter().enumerate() {
                        if tainted_values.get(arg).is_some()
                            && callee_return_uses_scalar_param(module, call.callee, index, 0)
                        {
                            uses_tainted_scalar = true;
                            break;
                        }
                    }
                } else {
                    op.kind.clone().map_scalar_uses(&mut |v| {
                        if tainted_values.get(&v).is_some() {
                            uses_tainted_scalar = true;
                        }
                        v
                    });
                }
                let mut uses_tainted_place = false;
                op.kind.clone().map_structural_uses(&mut |p| {
                    if tainted_places.get(&p).is_some() {
                        uses_tainted_place = true;
                    }
                    p
                });
                let propagates = is_source || uses_tainted_scalar || uses_tainted_place;
                if propagates {
                    if let Some(res) = op.result.scalar()
                        && tainted_values.insert(res.id, ()).is_none()
                    {
                        changed = true;
                    }
                    if let Some(res) = op.result.as_structural()
                        && tainted_places.insert(res.place, ()).is_none()
                    {
                        changed = true;
                    }
                    for (use_kind, access) in op.kind.storage_uses() {
                        if access == Some(access_vocabulary::AccessOperation::Write) {
                            let dest = match use_kind {
                                terminal_psi::StructuralStorageUse::Place(p) => Some(p),
                                terminal_psi::StructuralStorageUse::Projection(proj) => {
                                    Some(proj.root)
                                }
                                _ => None,
                            };
                            if let Some(dest) = dest
                                && tainted_places.insert(dest, ()).is_none()
                            {
                                changed = true;
                            }
                        }
                    }
                }
            }
            // Propagate taint across block arguments on outgoing edges.
            let mut propagate_edge_args =
                |target: &BlockId,
                 arguments: &[ValueId],
                 structural_arguments: &[StructuralArgument]| {
                    if let Some(dest) = machine.block(target) {
                        for (formal, arg) in dest.parameters.iter().zip(arguments) {
                            if tainted_values.get(arg).is_some()
                                && tainted_values.insert(formal.id, ()).is_none()
                            {
                                changed = true;
                            }
                        }
                        for (formal, arg) in
                            dest.structural_parameters.iter().zip(structural_arguments)
                        {
                            if tainted_places.get(&arg.place).is_some()
                                && tainted_places.insert(formal.place, ()).is_none()
                            {
                                changed = true;
                            }
                        }
                    }
                };
            match &block.terminator {
                Terminator::Jump {
                    target,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    propagate_edge_args(target, arguments, structural_arguments);
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    propagate_edge_args(
                        &when_true.target,
                        &when_true.arguments,
                        &when_true.structural_arguments,
                    );
                    propagate_edge_args(
                        &when_false.target,
                        &when_false.arguments,
                        &when_false.structural_arguments,
                    );
                }
                Terminator::StructuralCase { source, cases, .. } => {
                    for edge in cases {
                        propagate_edge_args(&edge.target, &[], &edge.structural_arguments);
                    }
                    if tainted_places.get(source).is_some() {
                        for edge in cases {
                            if let Some(dest) = machine.block(&edge.target) {
                                for formal in &dest.parameters {
                                    if tainted_values.insert(formal.id, ()).is_none() {
                                        changed = true;
                                    }
                                }
                                for formal in &dest.structural_parameters {
                                    if tainted_places.insert(formal.place, ()).is_none() {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 2. Check whether any branch terminator is tainted by an atomic observation.
    let has_tainted_branch = machine.blocks.iter().any(|block| match &block.terminator {
        Terminator::Conditional { condition, .. } => tainted_values.get(condition).is_some(),
        Terminator::StructuralCase { source, .. } => tainted_places.get(source).is_some(),
        _ => false,
    });
    if !has_tainted_branch {
        return false;
    }

    // 2.5. Backward slice of scalar values that actually influence any branch
    //      condition or atomic/helper cell address. Unused counters (e.g.
    //      `ticks +% 1`) are NOT relevant and cannot mask an infinite spin.
    let mut relevant_scalars = Facts::<ValueId, ()>::default();
    let mut relevant_places = Facts::<PlaceId, ()>::default();
    for block in &machine.blocks {
        match &block.terminator {
            Terminator::Conditional { condition, .. } => {
                relevant_scalars.insert(*condition, ());
            }
            Terminator::StructuralCase { source, .. } => {
                relevant_places.insert(*source, ());
            }
            _ => {}
        }
        for op in &block.operations {
            let touches_atomic = matches!(op.kind, OperationKind::AtomicAccess { .. })
                || op.declared_invocation().is_some_and(|call| {
                    !call.structural_arguments.is_empty() && callee_may_observe(call.callee)
                });
            if touches_atomic {
                op.kind.clone().map_scalar_uses(&mut |v| {
                    relevant_scalars.insert(v, ());
                    v
                });
            }
        }
    }
    let mut rev_changed = true;
    while rev_changed {
        rev_changed = false;
        for block in &machine.blocks {
            for op in &block.operations {
                let result_relevant = op
                    .result
                    .scalar()
                    .is_some_and(|r| relevant_scalars.get(&r.id).is_some())
                    || op
                        .result
                        .as_structural()
                        .is_some_and(|r| relevant_places.get(&r.place).is_some());
                if result_relevant {
                    op.kind.clone().map_scalar_uses(&mut |v| {
                        if relevant_scalars.insert(v, ()).is_none() {
                            rev_changed = true;
                        }
                        v
                    });
                    op.kind.clone().map_structural_uses(&mut |p| {
                        if relevant_places.insert(p, ()).is_none() {
                            rev_changed = true;
                        }
                        p
                    });
                }
            }
        }
    }

    // 3. Check whether a back-edge repeats the loop header with identical
    //    structural parameters and identical branch-relevant scalar parameters.
    for block in &machine.blocks {
        let check_edge = |target: BlockId,
                          arguments: &[ValueId],
                          structural_arguments: &[StructuralArgument]|
         -> bool {
            if !block_reaches(machine, target, block.id) {
                return false;
            }
            let Some(dest) = machine.block(&target) else {
                return false;
            };
            let same_relevant_scalars =
                dest.parameters.iter().zip(arguments).all(|(formal, arg)| {
                    relevant_scalars.get(&formal.id).is_none() || formal.id == *arg
                });
            let same_places = dest
                .structural_parameters
                .iter()
                .zip(structural_arguments)
                .all(|(formal, arg)| formal.place == arg.place && arg.path.is_empty());
            same_relevant_scalars && same_places
        };
        match &block.terminator {
            Terminator::Jump {
                target,
                arguments,
                structural_arguments,
                ..
            } if check_edge(*target, arguments, structural_arguments) => return true,
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } if check_edge(
                when_true.target,
                &when_true.arguments,
                &when_true.structural_arguments,
            ) || check_edge(
                when_false.target,
                &when_false.arguments,
                &when_false.structural_arguments,
            ) =>
            {
                return true;
            }
            Terminator::StructuralCase { cases, .. }
                if cases
                    .iter()
                    .any(|edge| check_edge(edge.target, &[], &edge.structural_arguments)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn callee_return_uses_scalar_param(
    module: &TerminalModule,
    callable: TargetMachineCallable,
    param_index: usize,
    depth: usize,
) -> bool {
    if depth >= 8 {
        return true;
    }
    let TargetMachineCallable::Machine(callee_id) = callable else {
        return true;
    };
    let Some(callee) = module.machine(callee_id) else {
        return true;
    };
    let Some(entry) = callee.block(&callee.entry) else {
        return true;
    };
    let Some(formal) = entry.parameters.get(param_index) else {
        return false;
    };
    let mut tainted = Facts::<ValueId, ()>::default();
    tainted.insert(formal.id, ());
    let mut changed = true;
    while changed {
        changed = false;
        for block in &callee.blocks {
            for op in &block.operations {
                let mut uses = false;
                if let Some(call) = op.declared_invocation()
                    && op.result.scalar().is_some()
                {
                    for (idx, arg) in call.arguments.iter().enumerate() {
                        if tainted.get(arg).is_some()
                            && callee_return_uses_scalar_param(module, call.callee, idx, depth + 1)
                        {
                            uses = true;
                            break;
                        }
                    }
                } else {
                    op.kind.clone().map_scalar_uses(&mut |v| {
                        if tainted.get(&v).is_some() {
                            uses = true;
                        }
                        v
                    });
                }
                if uses
                    && let Some(res) = op.result.scalar()
                    && tainted.insert(res.id, ()).is_none()
                {
                    changed = true;
                }
            }
            match &block.terminator {
                Terminator::Jump {
                    target, arguments, ..
                } => {
                    if let Some(dest) = callee.block(target) {
                        for (formal, arg) in dest.parameters.iter().zip(arguments) {
                            if tainted.get(arg).is_some() && tainted.insert(formal.id, ()).is_none()
                            {
                                changed = true;
                            }
                        }
                    }
                }
                Terminator::Conditional { condition, .. } if tainted.get(condition).is_some() => {
                    return true;
                }
                Terminator::Return { value, .. } if tainted.get(value).is_some() => {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

/// The operation belongs to this defining body; only the resource predicate
/// is substituted into another machine or published provider.
pub(super) fn spin_observation(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<(OperationId, SpinWait)> {
    if !may_spin(module, machine) {
        return None;
    }
    single_cell_wait(module, machine)
        .map(|(site, rule)| (site, SpinWait(rule)))
        .or_else(|| {
            observations::derive(module, machine)
                .map(|(site, predicate)| (site, SpinWait(WaitRule::Observations(predicate))))
        })
}

/// An entry may poll until a worker is free, then dispatch work on the exit.
/// Only the read-only retry is summarized here. The checker still executes the exit.
pub(super) fn leading_retry(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<(OperationId, SpinWait)> {
    if !may_spin(module, machine) {
        return None;
    }
    observations::leading_retry(module, machine)
        .map(|(site, predicate)| (site, SpinWait(WaitRule::Observations(predicate))))
}

fn single_cell_wait(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<(OperationId, WaitRule)> {
    let (equal_trace, equal) = trace(module, machine, Attempt::Exchanged, true)?;
    let (different_trace, different) = trace(module, machine, Attempt::Mismatched, true)?;
    if equal_trace.forwarded.is_some()
        || different_trace.forwarded.is_some()
        || equal_trace.read != different_trace.read
        || equal_trace.tested != different_trace.tested
        || equal == different
    {
        return None;
    }
    let read = equal_trace.read?;
    if read.single_attempt {
        // Failure to commit may retry without another participant. It cannot
        // change the private resident, and a matching cell still permits a
        // commit. Only the mismatching resident can permanently block this loop.
        let (without_commit, completion) = trace(module, machine, Attempt::Uncommitted, true)?;
        if equal != Completion::Returns
            || completion != Completion::Retries
            || without_commit.read.as_ref() != Some(&read)
            || without_commit.tested != equal_trace.tested
            || without_commit.forwarded.is_some()
        {
            return None;
        }
    }
    let comparison = equal_trace.tested?;
    let subject = read.cell;
    let while_value = SpinCondition {
        comparison,
        positive: equal == Completion::Retries,
    };
    let rule = match read.update {
        AtomicWordUpdate::Stable(update) => WaitRule::Cell(CellWait {
            subject,
            while_value,
            update,
        }),
        AtomicWordUpdate::Periodic(update) => WaitRule::Periodic(CellWait {
            subject,
            while_value,
            update,
        }),
    };
    Some((read.site, rule))
}

/// A transparent unit wrapper lends its own arguments to one named machine and
/// returns. Its wait depends on the exact implementation selected for that call.
pub(super) fn forwarded_wait(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<ForwardedWait> {
    let (state, completion) = trace(module, machine, Attempt::Exchanged, false)?;
    if completion != Completion::Returns || state.read.is_some() {
        return None;
    }
    state.forwarded
}
