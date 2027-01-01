// We define compiler-owned atomic memory-order vocabulary, operation legality,
// and compare-exchange outcome schemas. These types are semantic commitments
// that survive carrier lowering so later phases do not have to rediscover
// atomic semantics from an expression shape. Compare-exchange outcomes sit on
// two orthogonal axes -- attempt (`Decisive` vs. `SingleAttempt`) and
// observation (`Observing` vs. `NonObserving`) -- which together determine the
// exact outcome type name, variant tags, and payload fields.

// Scope boundary: this module owns only the closed vocabulary, C11-style
// ordering legality predicates, and outcome schemas. Source admission enforces
// these rules on typed calls, and native lowering maps them to target
// instructions and barriers.

// Provenance: unit tests covering the legality matrix and two-axis outcome
// schema live in `tests.rs` beside this file.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum MemoryOrdering {
    NoOrdering,
    Receive,
    Publish,
    ReceivePublish,
    GlobalOrder,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FenceOrdering {
    Receive,
    Publish,
    ReceivePublish,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum AtomicOrderingPlan {
    Load(MemoryOrdering),
    Store(MemoryOrdering),
    ReadModifyWrite(MemoryOrdering),
    Swap(MemoryOrdering),
    CompareExchange {
        success: MemoryOrdering,
        failure: MemoryOrdering,
    },
    CompareExchangeOnce {
        success: MemoryOrdering,
        failure: MemoryOrdering,
    },
}

/// The primitive selected by a dot call on a bound atomic cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AtomicCellMember {
    Load,
    Store,
    FetchAdd,
    FetchSub,
    FetchXor,
    FetchOr,
    FetchAnd,
    Swap,
    Exchange(AtomicCompareExchangeOutcomeIdentity),
}

impl AtomicCellMember {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "load" => Self::Load,
            "store" => Self::Store,
            "fetch_add" => Self::FetchAdd,
            "fetch_sub" => Self::FetchSub,
            "fetch_xor" => Self::FetchXor,
            "fetch_or" => Self::FetchOr,
            "fetch_and" => Self::FetchAnd,
            "swap" => Self::Swap,
            name => Self::Exchange(AtomicCompareExchangeOutcomeIdentity::from_member(name)?),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicObservingCompareExchangeOperation {
    Decisive,
    SingleAttempt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicObservingCompareExchangeResultShape {
    ExchangedOrMismatchedObserved,
    ExchangedOrMismatchedOrUncommittedObserved,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum AtomicExpressionResultCustody {
    Scalar,
    // A decisive machine instruction writes the prior word directly to
    // a register. A single-attempt exchange cannot use this representation.
    ObservedWord,
    Exchange(AtomicCompareExchangeOutcomeIdentity),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub struct AtomicCompareExchangeOnceResultCustody {
    pub attempt: AtomicCompareExchangeAttemptAxis, // Always `SingleAttempt` in canonical instances.
    pub observation: AtomicCompareExchangeObservationAxis,
    pub outcome_identity: AtomicCompareExchangeOutcomeIdentity, // Must equal `from_axes(attempt, observation)`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicCompareExchangeAttemptAxis {
    Decisive,
    SingleAttempt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicCompareExchangeObservationAxis {
    Observing,
    NonObserving,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicCompareExchangeOutcomeCase {
    Mismatched,
    Exchanged,
    Uncommitted,
}

impl AtomicCompareExchangeOutcomeCase {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Mismatched => "Mismatched",
            Self::Exchanged => "Exchanged",
            Self::Uncommitted => "Uncommitted",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicCompareExchangeOutcomePayload {
    Observed,
    Proposed,
    Displaced,
}

impl AtomicCompareExchangeOutcomePayload {
    pub const fn field_name(self) -> &'static str {
        match self {
            Self::Observed => "observed",
            Self::Proposed => "proposed",
            Self::Displaced => "displaced",
        }
    }

    #[cfg(test)]
    pub const fn type_parameter_name(self) -> &'static str {
        "T"
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AtomicCompareExchangeOutcomeCaseSchema {
    pub case: AtomicCompareExchangeOutcomeCase,
    pub tag: u8, // Dense 0-based discriminant tag shared by lowering and layout.
    pub payload: Option<AtomicCompareExchangeOutcomePayload>, // `None` only for observing `Exchanged`.
}

macro_rules! exchange_case {
    ($case:ident => $tag:literal => $payload:expr) => {
        AtomicCompareExchangeOutcomeCaseSchema {
            case: AtomicCompareExchangeOutcomeCase::$case,
            tag: $tag,
            payload: $payload,
        }
    };
}

const OBSERVING_DECISIVE_CASES: [AtomicCompareExchangeOutcomeCaseSchema; 2] = [
    exchange_case!(Mismatched => 0 => Some(AtomicCompareExchangeOutcomePayload::Observed)),
    exchange_case!(Exchanged => 1 => None),
];

const OBSERVING_SINGLE_ATTEMPT_CASES: [AtomicCompareExchangeOutcomeCaseSchema; 3] = [
    exchange_case!(Mismatched => 0 => Some(AtomicCompareExchangeOutcomePayload::Observed)),
    exchange_case!(Exchanged => 1 => None),
    exchange_case!(Uncommitted => 2 => Some(AtomicCompareExchangeOutcomePayload::Observed)),
];

const NON_OBSERVING_DECISIVE_CASES: [AtomicCompareExchangeOutcomeCaseSchema; 2] = [
    exchange_case!(Mismatched => 0 => Some(AtomicCompareExchangeOutcomePayload::Proposed)),
    exchange_case!(Exchanged => 1 => Some(AtomicCompareExchangeOutcomePayload::Displaced)),
];

const NON_OBSERVING_SINGLE_ATTEMPT_CASES: [AtomicCompareExchangeOutcomeCaseSchema; 3] = [
    exchange_case!(Mismatched => 0 => Some(AtomicCompareExchangeOutcomePayload::Proposed)),
    exchange_case!(Exchanged => 1 => Some(AtomicCompareExchangeOutcomePayload::Displaced)),
    exchange_case!(Uncommitted => 2 => Some(AtomicCompareExchangeOutcomePayload::Proposed)),
];

const OUTCOME_TYPE_PARAMETERS: [&str; 1] = ["T"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicCompareExchangeOutcomeIdentity {
    AtomicCompareExchangeOutcome,
    AtomicCompareExchangeOnceOutcome,
    AtomicTryExchangeOutcome,
    AtomicTryExchangeOnceOutcome,
}

impl AtomicCompareExchangeOutcomeIdentity {
    pub fn from_member(name: &str) -> Option<Self> {
        match name {
            "compare_exchange" => Some(Self::AtomicCompareExchangeOutcome),
            "try_exchange" => Some(Self::AtomicTryExchangeOutcome),
            "compare_exchange_once" => Some(Self::AtomicCompareExchangeOnceOutcome),
            "try_exchange_once" => Some(Self::AtomicTryExchangeOnceOutcome),
            _ => None,
        }
    }

    pub const ALL: [Self; 4] = [
        Self::AtomicCompareExchangeOutcome,
        Self::AtomicCompareExchangeOnceOutcome,
        Self::AtomicTryExchangeOutcome,
        Self::AtomicTryExchangeOnceOutcome,
    ];

    pub const fn from_axes(
        attempt: AtomicCompareExchangeAttemptAxis,
        observation: AtomicCompareExchangeObservationAxis,
    ) -> Self {
        match (attempt, observation) {
            (
                AtomicCompareExchangeAttemptAxis::Decisive,
                AtomicCompareExchangeObservationAxis::Observing,
            ) => Self::AtomicCompareExchangeOutcome,
            (
                AtomicCompareExchangeAttemptAxis::SingleAttempt,
                AtomicCompareExchangeObservationAxis::Observing,
            ) => Self::AtomicCompareExchangeOnceOutcome,
            (
                AtomicCompareExchangeAttemptAxis::Decisive,
                AtomicCompareExchangeObservationAxis::NonObserving,
            ) => Self::AtomicTryExchangeOutcome,
            (
                AtomicCompareExchangeAttemptAxis::SingleAttempt,
                AtomicCompareExchangeObservationAxis::NonObserving,
            ) => Self::AtomicTryExchangeOnceOutcome,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::AtomicCompareExchangeOutcome => "AtomicCompareExchangeOutcome",
            Self::AtomicCompareExchangeOnceOutcome => "AtomicCompareExchangeOnceOutcome",
            Self::AtomicTryExchangeOutcome => "AtomicTryExchangeOutcome",
            Self::AtomicTryExchangeOnceOutcome => "AtomicTryExchangeOnceOutcome",
        }
    }

    pub const fn type_parameters(self) -> &'static [&'static str] {
        &OUTCOME_TYPE_PARAMETERS
    }

    pub const fn attempt(self) -> AtomicCompareExchangeAttemptAxis {
        match self {
            Self::AtomicCompareExchangeOutcome | Self::AtomicTryExchangeOutcome => {
                AtomicCompareExchangeAttemptAxis::Decisive
            }
            Self::AtomicCompareExchangeOnceOutcome | Self::AtomicTryExchangeOnceOutcome => {
                AtomicCompareExchangeAttemptAxis::SingleAttempt
            }
        }
    }

    pub const fn observation(self) -> AtomicCompareExchangeObservationAxis {
        match self {
            Self::AtomicCompareExchangeOutcome | Self::AtomicCompareExchangeOnceOutcome => {
                AtomicCompareExchangeObservationAxis::Observing
            }
            Self::AtomicTryExchangeOutcome | Self::AtomicTryExchangeOnceOutcome => {
                AtomicCompareExchangeObservationAxis::NonObserving
            }
        }
    }

    pub const fn cases(self) -> &'static [AtomicCompareExchangeOutcomeCaseSchema] {
        match self {
            Self::AtomicCompareExchangeOutcome => &OBSERVING_DECISIVE_CASES,
            Self::AtomicCompareExchangeOnceOutcome => &OBSERVING_SINGLE_ATTEMPT_CASES,
            Self::AtomicTryExchangeOutcome => &NON_OBSERVING_DECISIVE_CASES,
            Self::AtomicTryExchangeOnceOutcome => &NON_OBSERVING_SINGLE_ATTEMPT_CASES,
        }
    }
}

impl AtomicObservingCompareExchangeOperation {
    pub const fn result_shape(self) -> AtomicObservingCompareExchangeResultShape {
        match self {
            Self::Decisive => {
                AtomicObservingCompareExchangeResultShape::ExchangedOrMismatchedObserved
            }
            Self::SingleAttempt => AtomicObservingCompareExchangeResultShape::
                ExchangedOrMismatchedOrUncommittedObserved,
        }
    }

    pub const fn outcome_identity(self) -> AtomicCompareExchangeOutcomeIdentity {
        match self {
            Self::Decisive => AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOutcome,
            Self::SingleAttempt => {
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOnceOutcome
            }
        }
    }
}

impl AtomicObservingCompareExchangeResultShape {
    pub const fn outcome_identity(self) -> AtomicCompareExchangeOutcomeIdentity {
        match self {
            Self::ExchangedOrMismatchedObserved => {
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOutcome
            }
            Self::ExchangedOrMismatchedOrUncommittedObserved => {
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOnceOutcome
            }
        }
    }
}

impl AtomicCompareExchangeOnceResultCustody {
    pub const fn for_observation(observation: AtomicCompareExchangeObservationAxis) -> Self {
        let attempt = AtomicCompareExchangeAttemptAxis::SingleAttempt;
        Self {
            attempt,
            observation,
            outcome_identity: AtomicCompareExchangeOutcomeIdentity::from_axes(attempt, observation),
        }
    }

    pub const fn is_canonical(self) -> bool {
        matches!(
            (self.attempt, self.observation, self.outcome_identity),
            (
                AtomicCompareExchangeAttemptAxis::SingleAttempt,
                AtomicCompareExchangeObservationAxis::Observing,
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOnceOutcome,
            ) | (
                AtomicCompareExchangeAttemptAxis::SingleAttempt,
                AtomicCompareExchangeObservationAxis::NonObserving,
                AtomicCompareExchangeOutcomeIdentity::AtomicTryExchangeOnceOutcome,
            )
        )
    }
}

impl AtomicExpressionResultCustody {
    pub const fn is_valid_for(self, ordering: AtomicOrderingPlan) -> bool {
        match (self, ordering) {
            (Self::ObservedWord, plan) => {
                matches!(plan, AtomicOrderingPlan::CompareExchange { .. })
            }
            (
                Self::Scalar,
                AtomicOrderingPlan::CompareExchange { .. }
                | AtomicOrderingPlan::CompareExchangeOnce { .. },
            ) => false,
            (Self::Scalar, _) => true,
            (Self::Exchange(identity), AtomicOrderingPlan::CompareExchange { .. }) => matches!(
                identity.attempt(),
                AtomicCompareExchangeAttemptAxis::Decisive
            ),
            (Self::Exchange(identity), AtomicOrderingPlan::CompareExchangeOnce { .. }) => matches!(
                identity.attempt(),
                AtomicCompareExchangeAttemptAxis::SingleAttempt
            ),
            (Self::Exchange(_), _) => false,
        }
    }

    pub const fn has_structural_result(self) -> bool {
        matches!(self, Self::Exchange(_))
    }
}

impl AtomicOrderingPlan {
    pub const fn success(self) -> MemoryOrdering {
        match self {
            Self::Load(ordering)
            | Self::Store(ordering)
            | Self::ReadModifyWrite(ordering)
            | Self::Swap(ordering) => ordering,
            Self::CompareExchange { success, .. } | Self::CompareExchangeOnce { success, .. } => {
                success
            }
        }
    }

    pub const fn failure(self) -> Option<MemoryOrdering> {
        match self {
            Self::CompareExchange { failure, .. } | Self::CompareExchangeOnce { failure, .. } => {
                Some(failure)
            }
            Self::Load(_) | Self::Store(_) | Self::ReadModifyWrite(_) | Self::Swap(_) => None,
        }
    }
}

impl MemoryOrdering {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "NoOrdering" => Some(Self::NoOrdering),
            "Receive" => Some(Self::Receive),
            "Publish" => Some(Self::Publish),
            "ReceivePublish" => Some(Self::ReceivePublish),
            "GlobalOrder" => Some(Self::GlobalOrder),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::NoOrdering => "NoOrdering",
            Self::Receive => "Receive",
            Self::Publish => "Publish",
            Self::ReceivePublish => "ReceivePublish",
            Self::GlobalOrder => "GlobalOrder",
        }
    }

    pub const fn valid_for_load(self) -> bool {
        matches!(self, Self::NoOrdering | Self::Receive | Self::GlobalOrder)
    }

    pub const fn valid_for_store(self) -> bool {
        matches!(self, Self::NoOrdering | Self::Publish | Self::GlobalOrder)
    }

    // A failed compare-exchange performs a load only, so `Publish` and
    // `ReceivePublish` are never legal failure orderings, and the failure
    // ordering cannot be stronger than the success ordering.
    pub const fn valid_compare_exchange_failure(self, success: Self) -> bool {
        match success {
            Self::NoOrdering => matches!(self, Self::NoOrdering),
            Self::Receive => matches!(self, Self::NoOrdering | Self::Receive),
            Self::Publish => matches!(self, Self::NoOrdering),
            Self::ReceivePublish => matches!(self, Self::NoOrdering | Self::Receive),
            Self::GlobalOrder => {
                matches!(self, Self::NoOrdering | Self::Receive | Self::GlobalOrder)
            }
        }
    }

    /// True for orderings that head a publication sequence (`Publish`,
    /// `ReceivePublish`, `GlobalOrder`).
    pub const fn publishes(self) -> bool {
        matches!(
            self,
            Self::Publish | Self::ReceivePublish | Self::GlobalOrder
        )
    }

    /// True for orderings that receive a publication sequence (`Receive`,
    /// `ReceivePublish`, `GlobalOrder`).
    pub const fn receives(self) -> bool {
        matches!(
            self,
            Self::Receive | Self::ReceivePublish | Self::GlobalOrder
        )
    }
}

impl FenceOrdering {
    /// True for fence orderings that can head a publication sequence together
    /// with a following `NoOrdering` store (`Publish`, `ReceivePublish`).
    pub const fn publishes(self) -> bool {
        matches!(self, Self::Publish | Self::ReceivePublish)
    }

    /// True for fence orderings that can receive a publication sequence
    /// together with a preceding `NoOrdering` load (`Receive`, `ReceivePublish`).
    pub const fn receives(self) -> bool {
        matches!(self, Self::Receive | Self::ReceivePublish)
    }
}

pub const ATOMIC_FENCE_NAMESPACE: &str = "Atomic";
pub const ATOMIC_FENCE_NAME: &str = "fence";

#[cfg(test)]
mod tests;
