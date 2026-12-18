// We encode `AbstractAtomicEvent`, `AtomicResidencyEdge`, memory orderings,
// and atomic locations into `CanonicalBytes` for `operation_encoding`.

use crate::identity::carrier_encoding::{encode_abstract_result, encode_structural_path_segment};
use crate::identity::structural_encoding::encode_structural_operation_result;

use super::CanonicalBytes;
use abstract_operations::AbstractAtomicEvent;
use abstract_operations::atomic::AbstractAtomicLocation;
use abstract_operations::{
    AbstractAtomicFenceOrdering, AbstractAtomicReadModifyWrite, AtomicResidencyEdge,
    AtomicResidencySource,
};
use language_core::atomic::{
    AtomicCompareExchangeAttemptAxis, AtomicCompareExchangeObservationAxis,
    AtomicCompareExchangeOutcomeIdentity, MemoryOrdering,
};

pub(super) fn encode(bytes: &mut CanonicalBytes, event: &AbstractAtomicEvent) {
    use abstract_operations::AbstractAtomicEvent as E;
    match event {
        E::Load {
            location,
            ordering,
            result,
        } => {
            bytes.u8(1);
            encode_location(bytes, location);
            encode_memory_ordering(bytes, *ordering);
            encode_abstract_result(bytes, *result);
        }
        E::Store {
            location,
            ordering,
            value,
        } => {
            bytes.u8(2);
            encode_location(bytes, location);
            encode_memory_ordering(bytes, *ordering);
            bytes.id(*value);
        }
        E::ReadModifyWrite {
            location,
            operation,
            ordering,
            operand,
            prior,
        } => {
            bytes.u8(3);
            encode_location(bytes, location);
            bytes.u8(match operation {
                AbstractAtomicReadModifyWrite::FetchAdd => 1,
                AbstractAtomicReadModifyWrite::FetchSub => 2,
                AbstractAtomicReadModifyWrite::FetchXor => 3,
                AbstractAtomicReadModifyWrite::FetchOr => 4,
                AbstractAtomicReadModifyWrite::FetchAnd => 5,
            });
            encode_memory_ordering(bytes, *ordering);
            bytes.id(*operand);
            encode_abstract_result(bytes, *prior);
        }
        E::Swap {
            location,
            ordering,
            value,
            prior,
        } => {
            bytes.u8(4);
            encode_location(bytes, location);
            encode_memory_ordering(bytes, *ordering);
            bytes.id(*value);
            encode_abstract_result(bytes, *prior);
        }
        E::CompareExchange {
            location,
            success,
            failure,
            expected,
            replacement,
            observed,
        } => {
            bytes.u8(5);
            encode_location(bytes, location);
            encode_memory_ordering(bytes, *success);
            encode_memory_ordering(bytes, *failure);
            bytes.id(*expected);
            bytes.id(*replacement);
            encode_abstract_result(bytes, *observed);
        }
        E::CompareExchangeOnce {
            location,
            success,
            failure,
            expected,
            replacement,
            outcome,
            custody,
        } => {
            bytes.u8(6);
            encode_location(bytes, location);
            encode_memory_ordering(bytes, *success);
            encode_memory_ordering(bytes, *failure);
            bytes.id(*expected);
            bytes.id(*replacement);
            encode_structural_operation_result(bytes, outcome);
            bytes.u8(match custody.attempt {
                AtomicCompareExchangeAttemptAxis::Decisive => 1,
                AtomicCompareExchangeAttemptAxis::SingleAttempt => 2,
            });
            bytes.u8(match custody.observation {
                AtomicCompareExchangeObservationAxis::Observing => 1,
                AtomicCompareExchangeObservationAxis::NonObserving => 2,
            });
            bytes.u8(match custody.outcome_identity {
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOutcome => 1,
                AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOnceOutcome => 2,
                AtomicCompareExchangeOutcomeIdentity::AtomicTryExchangeOutcome => 3,
                AtomicCompareExchangeOutcomeIdentity::AtomicTryExchangeOnceOutcome => 4,
            });
        }
        E::Fence { ordering } => {
            bytes.u8(7);
            bytes.u8(match ordering {
                AbstractAtomicFenceOrdering::Receive => 1,
                AbstractAtomicFenceOrdering::Publish => 2,
                AbstractAtomicFenceOrdering::ReceivePublish => 3,
            });
        }
    }
}

pub(super) fn encode_residency_edge(
    bytes: &mut CanonicalBytes,
    edge: &Option<AtomicResidencyEdge>,
) {
    match edge {
        None => bytes.u8(1),
        Some(AtomicResidencyEdge::InitialResidency) => bytes.u8(2),
        Some(AtomicResidencyEdge::Write { operation }) => {
            bytes.u8(3);
            bytes.id(*operation);
        }
        Some(AtomicResidencyEdge::AfterEffect { operation }) => {
            bytes.u8(4);
            bytes.id(*operation);
        }
        Some(AtomicResidencyEdge::PathAlternatives { sources }) => {
            bytes.u8(5);
            bytes.len(sources.len());
            for source in sources {
                match source {
                    AtomicResidencySource::Initial => bytes.u8(1),
                    AtomicResidencySource::Write { operation } => {
                        bytes.u8(2);
                        bytes.id(*operation);
                    }
                    AtomicResidencySource::AfterEffect { operation } => {
                        bytes.u8(3);
                        bytes.id(*operation);
                    }
                }
            }
        }
    }
}

fn encode_memory_ordering(bytes: &mut CanonicalBytes, ordering: MemoryOrdering) {
    bytes.u8(match ordering {
        MemoryOrdering::NoOrdering => 1,
        MemoryOrdering::Receive => 2,
        MemoryOrdering::Publish => 3,
        MemoryOrdering::ReceivePublish => 4,
        MemoryOrdering::GlobalOrder => 5,
    });
}

fn encode_location(bytes: &mut CanonicalBytes, location: &AbstractAtomicLocation) {
    bytes.id(location.root);
    bytes.slice(&location.path, encode_structural_path_segment);
}
