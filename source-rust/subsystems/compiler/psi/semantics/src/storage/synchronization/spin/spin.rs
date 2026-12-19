// Anchor for `storage::synchronization::spin`: derives the `SpinWait` rule
// under which a checked machine retries on atomic state, and classifies whether
// a non-terminating machine's atomic-dependent cycles observe only shared
// parameters or touch private/unresolved storage.
//
// How we derive a wait: `spin_observation` first gates on `may_spin` (a CFG
// cycle plus a reachable non-store atomic or callback). It then tries
// `single_cell_wait`, which symbolically traces the machine under `Exchanged`
// and `Mismatched` (plus `Uncommitted` for single-attempt compare-exchange) to
// extract one observed `Subject`, one `Comparison`, and one `AtomicWordUpdate`
// (either an idempotent `CellUpdate` or a periodic `Orbit`). When a read-only
// wait combines multiple observations along different paths, we fall back to
// `observations::derive`. Separately, `atomic_dependent_cycle_status` builds a
// flat `OpUseTable` and place-alias graph once per machine, runs a taint
// fixpoint from every atomic observation and observing call, and checks whether
// every cyclic branch tainted by an atomic originates purely from entry
// `SharedBorrow` parameters (or is deferred to a `PendingProvider` boundary).

// Scope boundary: we only summarize single-cell atomic waits, periodic RMW
// orbits, and read-only multi-observation predicates. Loops with arbitrary side
// effects, unresolved indirect callbacks, or cyclic branches that never
// re-observe the cell return `None` from `spin_observation` (or
// `AtomicCycleStatus::PrivateOrUnresolved`), keeping the synchronization
// checker fail-closed.

// Submodules: `condition.rs` (comparisons/operands), `orbit.rs` (closed-form
// periodic RMW decisions, tested in `orbit/tests.rs`), `returned.rs`
// (boundary classification, whole-module spin reachability, and scalar helper
// tracing, with unit tests inline), `subject.rs` (borrowed-parameter cell
// projections), `update.rs` (one-step cell transfers), `cases.rs` (structural
// case tracking), and `observations/` (multi-observation read-only predicates).

mod cases;
mod condition;
#[path = "observations/observations.rs"]
mod observations;
mod orbit;
mod returned;
pub(super) use orbit::{Orbit, Trip};
pub(super) use returned::{
    is_inert_compiler_boundary, pure_external_boundary_atomic_param_indices,
};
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
use super::selected::BoundaryResolver;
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
    Cell(CellWait), // Single cell with an idempotent transfer (load, swap, and, or, cmpxchg).
    Periodic(CellWait<Orbit<Operand>>), // Single cell updated by a periodic RMW (add, sub, xor) decided via Orbit::trip.
    Observations(observations::Predicate), // Read-only predicate combining one or more observations across paths.
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CellWait<U = CellUpdate<Operand>> {
    pub(super) subject: Subject, // Borrowed-parameter projection of the observed atomic cell.
    pub(super) while_value: SpinCondition, // Condition on the observed word that causes the loop to retry.
    pub(super) update: U,                  // Atomic update applied to the cell on each observation.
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
    borrowed: Vec<Subject>, // Caller-coordinate subject passed for each formal structural parameter.
    scalars: Vec<Option<Operand>>, // Caller-coordinate operand passed for each formal scalar parameter; None if non-substitutable.
}

impl SpinWait {
    pub(super) fn single_cell(&self) -> Option<&CellWait> {
        match &self.0 {
            WaitRule::Cell(cell) => Some(cell),
            _ => None,
        }
    }

    pub(super) fn all_subjects_shared(&self, is_shared: impl Fn(usize) -> bool) -> bool {
        match &self.0 {
            WaitRule::Cell(cell) => is_shared(cell.subject.parameter),
            WaitRule::Periodic(cell) => is_shared(cell.subject.parameter),
            WaitRule::Observations(predicate) => {
                let mut any = false;
                for subject in predicate.subject_refs() {
                    any = true;
                    if !is_shared(subject.parameter) {
                        return false;
                    }
                }
                any
            }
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
    site: OperationId,        // Defining operation of the single observed atomic read.
    cell: Subject,            // Observed cell in machine-entry parameter coordinates.
    update: AtomicWordUpdate, // One-step transfer performed by the observation.
    single_attempt: bool, // True for weak/single-attempt cmpxchg where Uncommitted is a distinct third outcome.
}

#[derive(Default)]
struct Trace {
    follow_scalar_observations: bool, // True when tracing a retry loop; false when checking a transparent unit wrapper.
    cases: Facts<PlaceId, CaseValue>, // Known sum/case values for owned local temporaries.
    vacant: Facts<PlaceId, ()>,       // Uninitialized local places awaiting a single vacant move.
    subjects: Subjects, // Active borrowed-parameter projections for places and live references.
    forwarded: Option<ForwardedWait>, // Single unit call seen in a transparent wrapper.
    values: Facts<ValueId, Word>, // Symbolic scalar values tracked along the current path.
    read: Option<Read>, // The unique atomic observation encountered on this trace.
    tested: Option<Comparison>, // The unique comparison tested against the observed word.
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

/// A processor pause and checked empty calls leave the observed cell unchanged.
fn inert_unit_operation(module: &TerminalModule, operation: &Operation) -> bool {
    if !matches!(operation.result, OperationResult::Unit) {
        return false;
    }
    if matches!(
        operation.kind,
        OperationKind::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::CpuPause,
            ..
        }
    ) {
        return true;
    }
    let Some(call) = operation.declared_invocation() else {
        return false;
    };
    if !call.claim_transfers.is_empty()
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
        if inert_unit_operation(module, operation) {
            return Some(false);
        }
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
            ..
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

fn terminator_target_at(terminator: &Terminator, idx: usize) -> Option<BlockId> {
    match terminator {
        Terminator::Jump { target, .. } => (idx == 0).then_some(*target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => match idx {
            0 => Some(when_true.target),
            1 => Some(when_false.target),
            _ => None,
        },
        Terminator::StructuralCase { cases, .. } => cases.get(idx).map(|case| case.target),
        _ => None,
    }
}

fn for_each_successor_target(terminator: &Terminator, mut f: impl FnMut(BlockId)) {
    match terminator {
        Terminator::Jump { target, .. } => f(*target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            f(when_true.target);
            f(when_false.target);
        }
        Terminator::StructuralCase { cases, .. } => {
            for case in cases {
                f(case.target);
            }
        }
        _ => {}
    }
}

/// Flat CSR index of scalar and structural uses per operation in a machine,
/// built once per analysis so fixpoint passes avoid cloning `OperationKind`.
struct OpUseTable {
    scalar_uses: Vec<ValueId>, // Concatenated scalar operand IDs across all operations.
    structural_uses: Vec<PlaceId>, // Concatenated structural place uses across all operations.
    scalar_ranges: Vec<std::ops::Range<usize>>, // Slice range into `scalar_uses` indexed by flat op ordinal.
    structural_ranges: Vec<std::ops::Range<usize>>, // Slice range into `structural_uses` indexed by flat op ordinal.
}

impl OpUseTable {
    fn build(machine: &TerminalMachine) -> Self {
        let total_ops: usize = machine.blocks.iter().map(|b| b.operations.len()).sum();
        let mut scalar_uses = Vec::with_capacity(total_ops * 2);
        let mut structural_uses = Vec::with_capacity(total_ops);
        let mut scalar_ranges = Vec::with_capacity(total_ops);
        let mut structural_ranges = Vec::with_capacity(total_ops);
        for block in &machine.blocks {
            for op in &block.operations {
                let mut kind = op.kind.clone();
                let s_start = scalar_uses.len();
                kind.map_scalar_uses(&mut |v| {
                    scalar_uses.push(v);
                    v
                });
                scalar_ranges.push(s_start..scalar_uses.len());
                let p_start = structural_uses.len();
                kind.map_structural_uses(&mut |p| {
                    structural_uses.push(p);
                    p
                });
                structural_ranges.push(p_start..structural_uses.len());
            }
        }
        Self {
            scalar_uses,
            structural_uses,
            scalar_ranges,
            structural_ranges,
        }
    }

    fn scalar(&self, op_idx: usize) -> &[ValueId] {
        &self.scalar_uses[self.scalar_ranges[op_idx].clone()]
    }

    fn structural(&self, op_idx: usize) -> &[PlaceId] {
        &self.structural_uses[self.structural_ranges[op_idx].clone()]
    }
}

/// Returns true iff `machine`'s control-flow graph contains a directed cycle.
/// Block IDs are not guaranteed to be topologically ordered, so a DAG edge
/// whose target has a lower ID than its source is not a cycle.
pub(super) fn has_control_cycle(machine: &TerminalMachine) -> bool {
    let count = machine.blocks.len();
    if count == 0 {
        return false;
    }
    let dense = machine
        .blocks
        .iter()
        .enumerate()
        .all(|(slot, block)| block.id.get() == (slot as u64) + 1);
    let by_id = if dense {
        None
    } else {
        let mut map = Facts::default();
        for (slot, block) in machine.blocks.iter().enumerate() {
            map.insert(block.id, slot);
        }
        Some(map)
    };
    let slot_of = |id: BlockId| -> Option<usize> {
        if let Some(map) = &by_id {
            map.get(&id).copied()
        } else {
            let idx = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (idx < count).then_some(idx)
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
            if let Some(target) =
                terminator_target_at(&machine.blocks[*node].terminator, *next_edge)
            {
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
    let mut visited = arena::IdSet::<BlockId>::new();
    let mut stack = vec![start];
    while let Some(current) = stack.pop() {
        if current == goal {
            return true;
        }
        if !visited.insert(current) {
            continue;
        }
        let Some(block) = machine.block(&current) else {
            continue;
        };
        for_each_successor_target(&block.terminator, |target| {
            if !visited.contains(target) {
                stack.push(target);
            }
        });
    }
    false
}

/// A local atomic retry both observes a cell and traverses a control cycle.
pub(super) fn may_any_machine_spin(
    module: &TerminalModule,
    boundary: BoundaryResolver<'_>,
) -> bool {
    returned::may_any_machine_spin(module, boundary)
}

pub(super) fn may_spin(module: &TerminalModule, machine: &TerminalMachine) -> bool {
    has_control_cycle(machine)
        && (machine.operations().any(|op| {
            matches!(op.kind, OperationKind::AtomicAccess { event, .. }
                if !matches!(event, AtomicAccessEvent::Store { .. }))
                || op
                    .declared_invocation()
                    .is_some_and(|call| returned::may_observe(module, call.callee))
                || op.kind.callable_invocation().is_some()
        }) || machine.blocks.iter().any(|block| {
            block.terminator.cleanup_rosters().any(|(_, roster)| {
                roster.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation)
                            if returned::may_observe(
                                module,
                                TargetMachineCallable::Machine(invocation.cleanup_machine),
                            )
                    )
                })
            })
        }))
}

/// Conservatively returns `true` if `callee`'s return value (or control flow)
/// may depend on its `param_idx`-th scalar parameter. Returns `false` only when
/// the scalar parameter provably cannot influence any branch, call with side
/// effects, or returned value.
fn callee_return_uses_scalar_param(
    module: &TerminalModule,
    callee: TargetMachineCallable,
    param_idx: usize,
    boundary: BoundaryResolver<'_>,
    visiting: &mut Vec<(semantic_vocabulary::MachineId, usize)>,
) -> bool {
    let id = match super::selected::SelectedCall::resolve(callee, boundary) {
        Some(super::selected::SelectedCall::Local(id)) => id,
        _ => return true,
    };
    if visiting.contains(&(id, param_idx)) {
        return true;
    }
    let Some(body) = module.machine(id) else {
        return true;
    };
    let Some(param) = body.parameters.get(param_idx) else {
        return false;
    };
    visiting.push((id, param_idx));
    let op_uses = OpUseTable::build(body);
    let parent_places = build_place_parents(body, &op_uses);
    let taint_place = |start: PlaceId, tainted: &mut arena::IdSet<PlaceId>| -> bool {
        let mut added = false;
        let mut stack = vec![start];
        while let Some(p) = stack.pop() {
            if tainted.insert(p) {
                added = true;
                if let Some(parents) = parent_places.get(&p) {
                    stack.extend(parents.iter().copied());
                }
            }
        }
        added
    };
    let mut tainted_values = arena::IdSet::<ValueId>::new();
    let mut tainted_places = arena::IdSet::<PlaceId>::new();
    tainted_values.insert(param.id);
    let mut changed = true;
    let mut result = false;
    'fixpoint: while changed {
        changed = false;
        let mut op_idx = 0usize;
        for block in &body.blocks {
            for op in &block.operations {
                let current_op_idx = op_idx;
                op_idx += 1;
                if op.kind.callable_invocation().is_some() {
                    result = true;
                    break 'fixpoint;
                }
                let uses_tainted_scalar = if let Some(call) = op.declared_invocation()
                    && call.structural_arguments.is_empty()
                {
                    let passes_tainted = call
                        .arguments
                        .iter()
                        .any(|arg| tainted_values.contains(*arg));
                    if passes_tainted {
                        let callee_may_not_terminate =
                            match super::selected::SelectedCall::resolve(call.callee, boundary) {
                                Some(super::selected::SelectedCall::Local(callee_id)) => {
                                    module.machine(callee_id).is_none_or(|m| {
                                        m.contract.termination
                                            != semantic_vocabulary::Termination::Terminates
                                    })
                                }
                                _ => match call.callee {
                                    TargetMachineCallable::Boundary(slot) => {
                                        !returned::is_inert_compiler_boundary(module, slot)
                                            && module
                                                .boundary_machine(slot)
                                                .is_none_or(|row| !row.unconditional_termination)
                                    }
                                    TargetMachineCallable::Machine(_) => true,
                                },
                            };
                        if callee_may_not_terminate {
                            result = true;
                            break 'fixpoint;
                        }
                    }
                    call.arguments.iter().enumerate().any(|(idx, arg)| {
                        tainted_values.contains(*arg)
                            && callee_return_uses_scalar_param(
                                module,
                                call.callee,
                                idx,
                                boundary,
                                visiting,
                            )
                    })
                } else {
                    op_uses
                        .scalar(current_op_idx)
                        .iter()
                        .any(|v| tainted_values.contains(*v))
                };
                let uses_tainted_place = op_uses
                    .structural(current_op_idx)
                    .iter()
                    .any(|p| tainted_places.contains(*p));
                if uses_tainted_scalar || uses_tainted_place {
                    if let Some(res) = op.result.scalar()
                        && tainted_values.insert(res.id)
                    {
                        changed = true;
                    }
                    if let Some(res) = op.result.as_structural()
                        && taint_place(res.place, &mut tainted_places)
                    {
                        changed = true;
                    }
                    if let OperationKind::StoreStructuralField { destination, .. } = &op.kind
                        && taint_place(*destination, &mut tainted_places)
                    {
                        changed = true;
                    }
                    for (use_kind, access) in op.kind.storage_uses() {
                        if access.is_some_and(|a| a.reads_and_writes().1) {
                            let dest = match use_kind {
                                terminal_psi::StructuralStorageUse::Place(p) => Some(p),
                                terminal_psi::StructuralStorageUse::Projection(proj) => {
                                    Some(proj.root)
                                }
                                terminal_psi::StructuralStorageUse::Element {
                                    descriptor, ..
                                } => Some(descriptor.root),
                                _ => None,
                            };
                            if let Some(dest) = dest
                                && taint_place(dest, &mut tainted_places)
                            {
                                changed = true;
                            }
                        }
                    }
                    if let Some(call) = op.declared_invocation() {
                        for arg in call.structural_arguments {
                            if taint_place(arg.place, &mut tainted_places) {
                                changed = true;
                            }
                        }
                    }
                }
            }
            for (_, roster) in block.terminator.cleanup_rosters() {
                for action in roster {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && tainted_places.contains(invocation.subject.place)
                    {
                        result = true;
                        break 'fixpoint;
                    }
                }
            }
            match &block.terminator {
                Terminator::Conditional { condition, .. }
                    if tainted_values.contains(*condition) =>
                {
                    result = true;
                    break 'fixpoint;
                }
                Terminator::StructuralCase { source, .. } if tainted_places.contains(*source) => {
                    result = true;
                    break 'fixpoint;
                }
                Terminator::Return { value, .. } if tainted_values.contains(*value) => {
                    result = true;
                    break 'fixpoint;
                }
                Terminator::ReturnStructural { source, .. } if tainted_places.contains(*source) => {
                    result = true;
                    break 'fixpoint;
                }
                Terminator::InvokeNoNormal {
                    callee: next,
                    arguments,
                    structural_arguments,
                    ..
                } if !structural_arguments.is_empty()
                    || arguments.iter().enumerate().any(|(idx, arg)| {
                        tainted_values.contains(*arg)
                            && callee_return_uses_scalar_param(
                                module,
                                TargetMachineCallable::Machine(*next),
                                idx,
                                boundary,
                                visiting,
                            )
                    }) =>
                {
                    result = true;
                    break 'fixpoint;
                }
                _ => {}
            }
            let mut propagate_edge =
                |target: &BlockId,
                 arguments: &[ValueId],
                 structural_arguments: &[StructuralArgument]| {
                    if let Some(dest) = body.block(target) {
                        for (formal, arg) in dest.parameters.iter().zip(arguments) {
                            if tainted_values.contains(*arg) && tainted_values.insert(formal.id) {
                                changed = true;
                            }
                        }
                        for (formal, arg) in
                            dest.structural_parameters.iter().zip(structural_arguments)
                        {
                            if tainted_places.contains(arg.place)
                                && taint_place(formal.place, &mut tainted_places)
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
                } => propagate_edge(target, arguments, structural_arguments),
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    propagate_edge(
                        &when_true.target,
                        &when_true.arguments,
                        &when_true.structural_arguments,
                    );
                    propagate_edge(
                        &when_false.target,
                        &when_false.arguments,
                        &when_false.structural_arguments,
                    );
                }
                Terminator::StructuralCase { cases, .. } => {
                    for case in cases {
                        propagate_edge(&case.target, &[], &case.structural_arguments);
                    }
                }
                _ => {}
            }
        }
    }
    visiting.pop();
    result
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) enum AtomicCycleStatus {
    None,
    /// Every atomic-dependent cycle in this machine observes only the named
    /// entry `SharedBorrow` structural parameter indices (and no private atomic).
    SharedParameters(Vec<usize>),
    /// At least one atomic-dependent cycle observes private or unresolvable state.
    PrivateOrUnresolved,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct AtomicOrigin {
    private: bool, // True if any contributing observation came from private, mutable, or unresolvable storage.
    params: Vec<usize>, // Entry SharedBorrow structural parameter indices that supplied observations.
    roots: Vec<PlaceId>, // Root places contributing to this taint; used to match PendingProvider arguments.
}

impl AtomicOrigin {
    fn private_only() -> Self {
        Self {
            private: true,
            params: Vec::new(),
            roots: Vec::new(),
        }
    }

    fn merge(&mut self, other: &Self) -> bool {
        let mut changed = false;
        if !self.private && other.private {
            self.private = true;
            changed = true;
        }
        for &p in &other.params {
            if !self.params.contains(&p) {
                self.params.push(p);
                changed = true;
            }
        }
        for &r in &other.roots {
            if !self.roots.contains(&r) {
                self.roots.push(r);
                changed = true;
            }
        }
        changed
    }

    fn shares_root_with(&self, other: &Self) -> bool {
        self.roots.iter().any(|r| other.roots.contains(r))
    }
}

fn build_place_parents(
    machine: &TerminalMachine,
    op_uses: &OpUseTable,
) -> Facts<PlaceId, Vec<PlaceId>> {
    let mut parent_places = Facts::<PlaceId, Vec<PlaceId>>::default();
    let mut add_parent = |child: PlaceId, parent: PlaceId| {
        if child != parent {
            let entry = parent_places.get_or_insert_with(child, Vec::new);
            if !entry.contains(&parent) {
                entry.push(parent);
            }
        }
    };
    let mut op_idx = 0usize;
    for block in &machine.blocks {
        for op in &block.operations {
            let current_op_idx = op_idx;
            op_idx += 1;
            if let Some(res) = op.result.as_structural() {
                for &p in op_uses.structural(current_op_idx) {
                    add_parent(res.place, p);
                }
            }
            if let OperationKind::StoreStructuralField {
                destination, value, ..
            } = &op.kind
            {
                add_parent(*destination, value.place);
            }
        }
        let mut record_edge_aliases =
            |target: &BlockId, structural_arguments: &[StructuralArgument]| {
                if let Some(dest) = machine.block(target) {
                    for (formal, arg) in dest.structural_parameters.iter().zip(structural_arguments)
                    {
                        add_parent(formal.place, arg.place);
                    }
                }
            };
        match &block.terminator {
            Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => record_edge_aliases(target, structural_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                record_edge_aliases(&when_true.target, &when_true.structural_arguments);
                record_edge_aliases(&when_false.target, &when_false.structural_arguments);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    record_edge_aliases(&edge.target, &edge.structural_arguments);
                }
            }
            _ => {}
        }
    }
    parent_places
}

fn build_place_children(
    parent_places: &Facts<PlaceId, Vec<PlaceId>>,
) -> Facts<PlaceId, Vec<PlaceId>> {
    let mut children = Facts::<PlaceId, Vec<PlaceId>>::default();
    for (child, parents) in parent_places.entries() {
        for &parent in parents {
            let entry = children.get_or_insert_with(parent, Vec::new);
            if !entry.contains(child) {
                entry.push(*child);
            }
        }
    }
    children
}

fn seed_place_roots(
    machine: &TerminalMachine,
    children: &Facts<PlaceId, Vec<PlaceId>>,
    op_uses: &OpUseTable,
) -> Facts<PlaceId, AtomicOrigin> {
    let mut roots = Facts::<PlaceId, AtomicOrigin>::default();
    let mut queue = Vec::new();
    for (idx, formal) in machine.structural_parameters.iter().enumerate() {
        let origin = if formal.access == terminal_psi::StructuralAccess::SharedBorrow {
            AtomicOrigin {
                private: false,
                params: vec![idx],
                roots: vec![formal.place],
            }
        } else {
            AtomicOrigin {
                private: true,
                params: Vec::new(),
                roots: vec![formal.place],
            }
        };
        roots.insert(formal.place, origin);
        queue.push(formal.place);
    }
    let mut op_idx = 0usize;
    for block in &machine.blocks {
        for op in &block.operations {
            let current_op_idx = op_idx;
            op_idx += 1;
            if let Some(res) = op.result.as_structural() {
                let has_parent = op_uses
                    .structural(current_op_idx)
                    .iter()
                    .any(|&p| p != res.place);
                if !has_parent {
                    roots.insert(
                        res.place,
                        AtomicOrigin {
                            private: true,
                            params: Vec::new(),
                            roots: vec![res.place],
                        },
                    );
                    queue.push(res.place);
                }
            }
        }
    }
    while let Some(place) = queue.pop() {
        let Some(origin) = roots.get(&place).cloned() else {
            continue;
        };
        if let Some(child_list) = children.get(&place) {
            for &child in child_list {
                let entry = roots.get_or_insert_with(child, AtomicOrigin::default);
                if entry.merge(&origin) {
                    queue.push(child);
                }
            }
        }
    }
    roots
}

/// Every path from `start` back to `goal` passes through a `PendingProvider`
/// boundary operation with external service reach receiving an argument sharing
/// a root with `branch_origin` (deferred until Stage 01 provider selection).
fn cycle_deferred_to_pending_provider(
    module: &TerminalModule,
    machine: &TerminalMachine,
    start: BlockId,
    goal: BlockId,
    branch_origin: &AtomicOrigin,
    place_roots: &Facts<PlaceId, AtomicOrigin>,
    boundary: BoundaryResolver<'_>,
) -> bool {
    if branch_origin.roots.is_empty() {
        return false;
    }
    let block_defers = |block: &terminal_psi::Block| -> bool {
        block.operations.iter().any(|operation| {
            let Some(call) = operation.declared_invocation() else {
                return false;
            };
            returned::only_observes_pending_service_providers(module, call.callee, boundary)
                && call.structural_arguments.iter().any(|argument| {
                    place_roots
                        .get(&argument.place)
                        .is_some_and(|origin| origin.shares_root_with(branch_origin))
                })
        })
    };
    let mut visited = arena::IdSet::<BlockId>::new();
    let mut stack = vec![start];
    let mut reached_goal_without_provider = false;
    while let Some(current) = stack.pop() {
        if current == goal {
            reached_goal_without_provider = true;
            break;
        }
        if !visited.insert(current) {
            continue;
        }
        let Some(block) = machine.block(&current) else {
            continue;
        };
        if block_defers(block) {
            continue;
        }
        for_each_successor_target(&block.terminator, |target| {
            if !visited.contains(target) {
                stack.push(target);
            }
        });
    }
    !reached_goal_without_provider
}

/// Classifies any atomic-dependent cycle in a non-`Terminates` machine.
pub(in crate::storage::synchronization) fn atomic_dependent_cycle_status(
    module: &TerminalModule,
    machine: &TerminalMachine,
    boundary: BoundaryResolver<'_>,
) -> AtomicCycleStatus {
    if machine.contract.termination == semantic_vocabulary::Termination::Terminates {
        return AtomicCycleStatus::None;
    }
    // 1. Build flat operation use table and reverse alias map once per machine
    //    so fixpoint iterations avoid cloning `OperationKind`.
    let op_uses = OpUseTable::build(machine);
    let parent_places = build_place_parents(machine, &op_uses);
    let children_places = build_place_children(&parent_places);
    let place_roots = seed_place_roots(machine, &children_places, &op_uses);
    let taint_place = |root: PlaceId,
                       origin: &AtomicOrigin,
                       tainted: &mut Facts<PlaceId, AtomicOrigin>|
     -> bool {
        let mut added = false;
        let mut stack = vec![root];
        let mut seen = arena::IdSet::<PlaceId>::new();
        while let Some(place) = stack.pop() {
            if !seen.insert(place) {
                continue;
            }
            let entry = tainted.get_or_insert_with(place, AtomicOrigin::default);
            if entry.merge(origin) {
                added = true;
            }
            if let Some(parents) = parent_places.get(&place) {
                stack.extend(parents.iter().copied());
            }
        }
        added
    };
    let taint_value =
        |id: ValueId, origin: &AtomicOrigin, tainted: &mut Facts<ValueId, AtomicOrigin>| -> bool {
            let entry = tainted.get_or_insert_with(id, AtomicOrigin::default);
            entry.merge(origin)
        };

    // 2. Collect scalar values and structural places tainted by an atomic
    //    observation (directly or through a helper / boundary / callback),
    //    tracking which root storage origins supplied each observation.
    let mut observed_callees = Facts::<semantic_vocabulary::MachineId, bool>::default();
    let mut callee_may_observe = |callee: TargetMachineCallable| -> bool {
        if let TargetMachineCallable::Boundary(b_slot) = callee
            && (returned::is_inert_compiler_boundary(module, b_slot)
                || returned::is_non_atomic_external_boundary(module, b_slot))
        {
            return false;
        }
        if returned::only_observes_pending_service_providers(module, callee, boundary) {
            return false;
        }
        match super::selected::SelectedCall::resolve(callee, boundary) {
            Some(super::selected::SelectedCall::Local(id)) => {
                if let Some(&known) = observed_callees.get(&id) {
                    return known;
                }
                let observed = returned::may_observe_with_boundary(
                    module,
                    TargetMachineCallable::Machine(id),
                    boundary,
                );
                observed_callees.insert(id, observed);
                observed
            }
            _ => true,
        }
    };
    let mut tainted_values = Facts::<ValueId, AtomicOrigin>::default();
    let mut tainted_places = Facts::<PlaceId, AtomicOrigin>::default();
    let mut changed = true;
    while changed {
        changed = false;
        let mut op_idx = 0usize;
        for block in &machine.blocks {
            for op in &block.operations {
                let current_op_idx = op_idx;
                op_idx += 1;
                let mut origin = AtomicOrigin::default();
                let mut is_source = false;
                match &op.kind {
                    OperationKind::AtomicAccess { place, event, .. }
                        if !matches!(event, AtomicAccessEvent::Store { .. }) =>
                    {
                        is_source = true;
                        if let Some(root) = place_roots.get(place) {
                            origin.merge(root);
                        } else {
                            origin.private = true;
                        }
                        if !origin.roots.contains(place) {
                            origin.roots.push(*place);
                        }
                    }
                    _ => {
                        if op.kind.callable_invocation().is_some() {
                            is_source = true;
                            origin.private = true;
                        } else if let Some(call) = op.declared_invocation()
                            && callee_may_observe(call.callee)
                        {
                            is_source = true;
                            if call.structural_arguments.is_empty() {
                                origin.private = true;
                            } else {
                                for arg in call.structural_arguments {
                                    if let Some(root) = place_roots.get(&arg.place) {
                                        origin.merge(root);
                                    } else {
                                        origin.private = true;
                                    }
                                }
                            }
                        }
                    }
                }
                let mut uses_tainted_scalar = false;
                if let Some(call) = op.declared_invocation()
                    && call.structural_arguments.is_empty()
                {
                    for (idx, arg) in call.arguments.iter().enumerate() {
                        if let Some(arg_origin) = tainted_values.get(arg)
                            && callee_return_uses_scalar_param(
                                module,
                                call.callee,
                                idx,
                                boundary,
                                &mut Vec::new(),
                            )
                        {
                            uses_tainted_scalar = true;
                            origin.merge(arg_origin);
                        }
                    }
                } else {
                    for v in op_uses.scalar(current_op_idx) {
                        if let Some(val_origin) = tainted_values.get(v) {
                            uses_tainted_scalar = true;
                            origin.merge(val_origin);
                        }
                    }
                }
                let mut uses_tainted_place = false;
                for p in op_uses.structural(current_op_idx) {
                    if let Some(place_origin) = tainted_places.get(p) {
                        uses_tainted_place = true;
                        origin.merge(place_origin);
                    }
                }
                let propagates = is_source || uses_tainted_scalar || uses_tainted_place;
                if propagates {
                    if let Some(res) = op.result.scalar()
                        && taint_value(res.id, &origin, &mut tainted_values)
                    {
                        changed = true;
                    }
                    if let Some(res) = op.result.as_structural()
                        && taint_place(res.place, &origin, &mut tainted_places)
                    {
                        changed = true;
                    }
                    for (use_kind, access) in op.kind.storage_uses() {
                        if access.is_some_and(|a| a.reads_and_writes().1) {
                            let dest = match use_kind {
                                terminal_psi::StructuralStorageUse::Place(p) => Some(p),
                                terminal_psi::StructuralStorageUse::Projection(proj) => {
                                    Some(proj.root)
                                }
                                terminal_psi::StructuralStorageUse::Element {
                                    descriptor, ..
                                } => Some(descriptor.root),
                                _ => None,
                            };
                            if let Some(dest) = dest
                                && taint_place(dest, &origin, &mut tainted_places)
                            {
                                changed = true;
                            }
                        }
                    }
                    if let Some(call) = op.declared_invocation() {
                        for (index, arg) in call.structural_arguments.iter().enumerate() {
                            if !returned::is_read_only_input(module, call.callee, index, arg)
                                && taint_place(arg.place, &origin, &mut tainted_places)
                            {
                                changed = true;
                            }
                        }
                    }
                    if let Some(call) = op.kind.callable_invocation() {
                        for arg in call.structural_arguments {
                            if taint_place(arg.place, &origin, &mut tainted_places) {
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
                            if let Some(arg_origin) = tainted_values.get(arg).cloned()
                                && taint_value(formal.id, &arg_origin, &mut tainted_values)
                            {
                                changed = true;
                            }
                        }
                        for (formal, arg) in
                            dest.structural_parameters.iter().zip(structural_arguments)
                        {
                            if let Some(arg_origin) = tainted_places.get(&arg.place).cloned()
                                && taint_place(formal.place, &arg_origin, &mut tainted_places)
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
                    condition,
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
                    if let Some(cond_origin) = tainted_values.get(condition).cloned() {
                        for target in [&when_true.target, &when_false.target] {
                            if let Some(dest) = machine.block(target) {
                                for formal in &dest.parameters {
                                    if taint_value(formal.id, &cond_origin, &mut tainted_values) {
                                        changed = true;
                                    }
                                }
                                for formal in &dest.structural_parameters {
                                    if taint_place(formal.place, &cond_origin, &mut tainted_places)
                                    {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
                Terminator::StructuralCase { source, cases, .. } => {
                    for edge in cases {
                        propagate_edge_args(&edge.target, &[], &edge.structural_arguments);
                    }
                    if let Some(source_origin) = tainted_places.get(source).cloned() {
                        for edge in cases {
                            if let Some(dest) = machine.block(&edge.target) {
                                for formal in &dest.parameters {
                                    if taint_value(formal.id, &source_origin, &mut tainted_values) {
                                        changed = true;
                                    }
                                }
                                for formal in &dest.structural_parameters {
                                    if taint_place(
                                        formal.place,
                                        &source_origin,
                                        &mut tainted_places,
                                    ) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && callee_may_observe(TargetMachineCallable::Machine(
                            invocation.cleanup_machine,
                        ))
                    {
                        let mut origin = place_roots
                            .get(&invocation.subject.place)
                            .cloned()
                            .unwrap_or_else(AtomicOrigin::private_only);
                        if !origin.roots.contains(&invocation.subject.place) {
                            origin.roots.push(invocation.subject.place);
                        }
                        if taint_place(invocation.subject.place, &origin, &mut tainted_places) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    // 3. Inspect every cyclic branch tainted by an atomic observation.
    let mut shared_params = Vec::new();
    for block in &machine.blocks {
        let tainted_branch = match &block.terminator {
            Terminator::Conditional { condition, .. } => tainted_values.get(condition),
            Terminator::StructuralCase { source, .. } => tainted_places.get(source),
            _ => None,
        };
        let Some(branch_origin) = tainted_branch else {
            continue;
        };
        let mut has_cyclic = false;
        let mut all_deferred = true;
        for_each_successor_target(&block.terminator, |target| {
            if block_reaches(machine, target, block.id) {
                has_cyclic = true;
                if all_deferred
                    && !cycle_deferred_to_pending_provider(
                        module,
                        machine,
                        target,
                        block.id,
                        branch_origin,
                        &place_roots,
                        boundary,
                    )
                {
                    all_deferred = false;
                }
            }
        });
        if !has_cyclic || all_deferred {
            continue;
        }
        if branch_origin.private || branch_origin.params.is_empty() {
            return AtomicCycleStatus::PrivateOrUnresolved;
        }
        for &p in &branch_origin.params {
            if !shared_params.contains(&p) {
                shared_params.push(p);
            }
        }
    }
    if shared_params.is_empty() {
        AtomicCycleStatus::None
    } else {
        AtomicCycleStatus::SharedParameters(shared_params)
    }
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
