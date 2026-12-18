// We define the synchronization progress verdict types (`ProgressScope`,
// `ProgressFailure`, `PrivateWaitFailure`), the symbolic scalar identity model
// (`ScalarFact`), and the entry-contract discharge logic (`SpinCondition::failure`).
//
// Ordinary scalar arguments preserve the supplying entry's `ValueDeclaration`
// identity across calls (`ScalarFact::EntryInput`), so entry `requires` clauses
// can discharge waits deep in the call stack; an unrelated machine's local value
// number is never treated as evidence. Runtime observations (`Observation` and
// `BoundedUnsigned`) carry unique `occurrence` IDs so two independent reads never
// spuriously equate, while `pending_provider` marks values awaiting target
// provider installation.
//
// We discharge scalar retry conditions using only entry-contract equalities,
// monotone bounds, and exact-pair comparisons (`comparison::decided`); we do not
// invoke a general arithmetic solver here.

pub(super) mod comparison;
pub(super) mod condition;

use super::spin::{CellUpdate, Operand, SpinCondition};
use crate::synchronization::Scalar;
use semantic_vocabulary::{
    IntegerValue, MachineId, OperationId, Proposition, ScalarTerm, ScalarType,
};
use terminal_psi::ValueDeclaration;

/// An independent export can leave facts about storage received from its
/// caller open. An executable must establish them before entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressScope {
    OpenInterface,
    Executable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressFailure {
    /// Every retry observes a value that keeps the wait blocked.
    Deadlock,
    /// A private cell has no other writer and its first observation could
    /// block. No available fact excludes the retry.
    Unproved,
    /// The activation borrows this resource and has no admitted enabler.
    UnprovedExternal,
    /// This receiving call did not establish the selected supplier's progress condition.
    UnprovedImport,
    /// The unfinished execution path lacks the facts needed to discharge a reachable wait.
    UnprovedContinuation,
    /// Strict lock acquisition constraints form a cycle across concurrent participants.
    LockOrderCycle,
    /// Cooperating participants have mutually dependent completion promises with no enabling start.
    CircularCompletion,
    /// Finite worker, queue, buffer, lease, or timeout capacity is exhausted by waiting participants.
    CapacityExhausted,
}

impl ProgressFailure {
    pub fn detail(self) -> &'static str {
        match self {
            Self::Deadlock => {
                "the wait keeps retrying on unchanged private atomic storage and no other participant can release it"
            }
            Self::Unproved => {
                "the observed values may keep the wait blocked and no other participant can change the deciding private storage"
            }
            Self::UnprovedContinuation => {
                "the state after the preceding operations does not establish what lets this wait finish"
            }
            Self::UnprovedImport => {
                "the receiving call has no checked discharge of the selected supplier's progress condition"
            }
            Self::UnprovedExternal => {
                "the wait depends on supplied storage and no checked or admitted action establishes progress"
            }
            Self::LockOrderCycle => {
                "lock acquisition order forms a cycle across concurrent participants"
            }
            Self::CircularCompletion => {
                "cooperating participants wait on mutually dependent completion obligations with no enabling action"
            }
            Self::CapacityExhausted => {
                "waiting participants exhaust the finite capacity needed by any enabling or timeout action"
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrivateWaitFailure {
    pub machine: MachineId, // Machine containing the failing wait or unproved continuation.
    pub operation: OperationId, // Operation where progress could not be proved.
    pub cause: ProgressFailure, // Specific reason the wait failed to discharge.
}

impl std::fmt::Display for PrivateWaitFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let header = match self.cause {
            ProgressFailure::Deadlock => "synchronization deadlock",
            ProgressFailure::Unproved
            | ProgressFailure::UnprovedExternal
            | ProgressFailure::UnprovedImport
            | ProgressFailure::UnprovedContinuation
            | ProgressFailure::LockOrderCycle
            | ProgressFailure::CircularCompletion
            | ProgressFailure::CapacityExhausted => "cannot prove synchronization progress",
        };
        write!(
            f,
            "{header} in machine {} at operation {}: {}",
            self.machine.get(),
            self.operation.get(),
            self.cause.detail()
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScalarFact {
    Literal(Scalar),
    EntryInput(ValueDeclaration),
    /// The actual value is fixed for this observation. Two independent
    /// observations with equal bounds can still produce different numbers.
    BoundedUnsigned {
        occurrence: usize, // Unique identity for this observation so distinct reads stay separate.
        scalar_type: ScalarType,
        min: u64, // Inclusive lower bound proved for this observation.
        max: u64, // Inclusive upper bound proved for this observation.
    },
    /// One value returned to this activation. Distinct calls may return different bits.
    Observation {
        occurrence: usize, // Unique identity for this read or opaque call result.
        scalar_type: ScalarType,
        pending_provider: bool, // True when the value comes from a not-yet-selected provider.
    },
}

impl ScalarFact {
    pub(super) fn awaits_provider(self) -> bool {
        matches!(
            self,
            Self::Observation {
                pending_provider: true,
                ..
            }
        )
    }

    pub(super) fn term(self) -> Option<ScalarTerm> {
        Some(match self {
            ScalarFact::EntryInput(input) => ScalarTerm::Value {
                id: input.id,
                scalar_type: input.scalar_type,
            },
            ScalarFact::Literal(Scalar::Boolean(bit)) => ScalarTerm::Boolean(bit),
            ScalarFact::Literal(Scalar::Integer { scalar_type, value }) => {
                ScalarTerm::Integer { scalar_type, value }
            }
            _ => return None,
        })
    }

    pub(super) fn literal(self) -> Option<Scalar> {
        match self {
            Self::Literal(value) => Some(value),
            Self::EntryInput(_) | Self::Observation { .. } | Self::BoundedUnsigned { .. } => None,
        }
    }

    pub fn ty(self) -> ScalarType {
        match self {
            Self::Literal(value) => value.scalar_type(),
            Self::EntryInput(input) => input.scalar_type,
            Self::Observation { scalar_type, .. } | Self::BoundedUnsigned { scalar_type, .. } => {
                scalar_type
            }
        }
    }

    pub fn from_integer(ty: ScalarType, value: IntegerValue) -> Option<Self> {
        Some(Self::Literal(match (ty, value) {
            (ScalarType::Boolean, IntegerValue::Unsigned(bit @ 0..=1)) => Scalar::Boolean(bit == 1),
            (ScalarType::Integer(scalar_type), value) => Scalar::Integer { scalar_type, value },
            _ => return None,
        }))
    }

    pub(super) fn index(self) -> Option<u64> {
        match self.literal()? {
            Scalar::Integer {
                value: IntegerValue::Unsigned(raw),
                ..
            } => u64::try_from(raw).ok(),
            Scalar::Integer {
                value: IntegerValue::Signed(raw),
                ..
            } => u64::try_from(raw).ok(),
            _ => None,
        }
    }

    fn unsigned_bounds(self) -> Option<(u128, u128)> {
        match self {
            Self::BoundedUnsigned { min, max, .. } => Some((min.into(), max.into())),
            Self::Literal(Scalar::Integer {
                value: IntegerValue::Unsigned(n),
                ..
            }) => Some((n, n)),
            _ => None,
        }
    }

    pub fn known_integer(self) -> Option<(ScalarType, IntegerValue)> {
        match self {
            Self::Literal(Scalar::Boolean(v)) => {
                Some((ScalarType::Boolean, IntegerValue::Unsigned(u128::from(v))))
            }
            Self::Literal(Scalar::Integer { scalar_type, value }) => {
                Some((ScalarType::Integer(scalar_type), value))
            }
            _ => None,
        }
    }
}

fn visit_scalar_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    visit: &mut impl FnMut(semantic_vocabulary::ValueId, ScalarFact),
) {
    for (subject, expression) in [(left, right), (right, left)] {
        let ScalarTerm::Value { id, scalar_type } = subject else {
            continue;
        };
        if let Some((ty, value)) =
            crate::inhabitation::known_scalar_value_with(expression, |_| None)
            && ty == *scalar_type
            && let Some(literal) = ScalarFact::from_integer(ty, value)
        {
            visit(*id, literal);
        }
    }
}

pub(super) fn scalar_equalities(
    requires: &[Proposition],
    mut visit: impl FnMut(semantic_vocabulary::ValueId, ScalarFact),
) {
    if requires.is_empty() {
        return;
    }
    let mut pending: Vec<&Proposition> = Vec::new();
    for clause in requires.iter().rev() {
        match clause {
            Proposition::Conjunction(clauses) => {
                pending.extend(clauses);
                while let Some(nested) = pending.pop() {
                    match nested {
                        Proposition::Conjunction(inner) => pending.extend(inner),
                        Proposition::Equal(left, right) => {
                            visit_scalar_equality(left, right, &mut visit);
                        }
                        _ => {}
                    }
                }
            }
            Proposition::Equal(left, right) => {
                visit_scalar_equality(left, right, &mut visit);
            }
            _ => {}
        }
    }
}

impl ScalarFact {
    pub(super) fn under(self, requires: &[Proposition]) -> Self {
        let Self::EntryInput(formal) = self else {
            return self;
        };
        if requires.is_empty() {
            return self;
        }
        let mut value = self;
        scalar_equalities(requires, |subject, literal| {
            if subject == formal.id && literal.ty() == formal.scalar_type {
                value = literal;
            }
        });
        value
    }
}

impl Operand {
    pub(super) fn binding(
        self,
        scalar: &impl Fn(usize) -> Option<ScalarFact>,
    ) -> Option<ScalarFact> {
        match self {
            Self::Literal(value) => Some(ScalarFact::Literal(value)),
            Self::Parameter {
                position,
                scalar_type,
            } => scalar(position).filter(|fact| fact.ty() == scalar_type),
        }
    }
}

impl SpinCondition {
    pub(super) fn with_actuals(
        mut self,
        resolve: impl Fn(Operand) -> Option<ScalarFact>,
    ) -> (Self, Option<ScalarFact>) {
        let mut input = None;
        if let Some(mask) = self.comparison.mask
            && let Some(ScalarFact::Literal(value)) = resolve(mask)
        {
            self.comparison.mask = Some(Operand::Literal(value));
        }
        match resolve(self.comparison.pivot) {
            Some(ScalarFact::Literal(value)) => self.comparison.pivot = Operand::Literal(value),
            Some(symbolic) => input = Some(symbolic),
            None => {}
        }
        (self, input)
    }

    /// Is the input known to avoid retry under the selected entry contract?
    /// Substituting the retry literal into an ordinary checked requirement
    /// discharges common bounds and inequalities without enumerating inputs.
    fn input_enabled(self, input: ValueDeclaration, requires: &[Proposition]) -> bool {
        if self.excluded_by(input, requires) {
            return true;
        }
        let Some(candidate) = self
            .sole_blocked_value()
            .and_then(|v| ScalarFact::Literal(v).known_integer())
        else {
            return false;
        };
        // When every value except the literal blocks, a checked equality to
        // that literal has already been substituted when binding the entry parameters.
        crate::inhabitation::predicates_are_false_with(requires, |id| {
            (id == input.id).then_some(candidate)
        })
    }

    pub(super) fn failure(
        mut self,
        initial: Option<ScalarFact>,
        pivot_input: Option<ScalarFact>,
        update: Option<CellUpdate<ScalarFact>>,
        evidence: &comparison::Evidence<'_>,
    ) -> Option<ProgressFailure> {
        let requires = &evidence.obligations;
        let pivot = pivot_input.map(|input| input.under(requires));
        if let Some(ScalarFact::Literal(literal)) = pivot {
            self.comparison.pivot = Operand::Literal(literal);
        }
        let initial = initial.map(|value| value.under(requires));
        // An observed scalar is equal to itself even when its bits are unknown.
        let resolved_pivot = self
            .comparison
            .pivot
            .literal()
            .map(ScalarFact::Literal)
            .or(pivot);
        let blocks = |value: ScalarFact| {
            if let ScalarFact::Literal(literal) = value
                && let Some(answer) = self.matches(literal)
            {
                return Some(answer);
            }
            if self.comparison.mask.is_some() {
                return None;
            }
            comparison::decided(
                value,
                resolved_pivot?,
                self.comparison.order,
                self.positive,
                evidence,
            )
        };
        if let Some(initial) = initial
            && let Some(first) = blocks(initial)
        {
            if !first {
                return None;
            }
            if let Some(retries) = update.and_then(|u| u.next(initial)).and_then(blocks) {
                return retries.then_some(ProgressFailure::Deadlock);
            }
        }
        // A unique blocked word allows the first retry to determine the next
        // observation even when the resident at entry is unknown.
        if self.excludes_every_word()
            || update.is_some_and(|u| {
                self.sole_blocked_value()
                    .map(ScalarFact::Literal)
                    .is_some_and(|prior| u.next(prior).and_then(blocks) == Some(false))
            })
            || matches!(update, Some(CellUpdate::Replace(value)) if blocks(value) == Some(false))
            || matches!(initial, Some(ScalarFact::EntryInput(input)) if self.input_enabled(input, requires))
        {
            return None;
        }
        Some(ProgressFailure::Unproved)
    }
}
