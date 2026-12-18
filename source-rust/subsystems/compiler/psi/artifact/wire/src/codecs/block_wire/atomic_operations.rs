// Wire codec for atomic memory operations, memory/fence orderings, and
// compare-exchange result custody invariants.

use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{Field, Id, Path, wire_enum, wire_record};
use language_core::atomic::{
    AtomicCompareExchangeAttemptAxis, AtomicCompareExchangeObservationAxis,
    AtomicCompareExchangeOnceResultCustody, AtomicCompareExchangeOutcomeIdentity,
};
use terminal_psi::{
    AtomicAccessEvent, AtomicReadModifyWrite, FenceOrdering, MemoryOrdering, OperationKind,
};

wire_enum! {
    ReadModifyWrite: AtomicReadModifyWrite, "AtomicReadModifyWrite" {
        1 => FetchAdd, 2 => FetchSub, 3 => FetchAnd, 4 => FetchOr, 5 => FetchXor,
    }
    AttemptAxis: AtomicCompareExchangeAttemptAxis, "AtomicCompareExchangeAttemptAxis" {
        1 => Decisive, 2 => SingleAttempt,
    }
    ObservationAxis: AtomicCompareExchangeObservationAxis, "AtomicCompareExchangeObservationAxis" {
        1 => Observing, 2 => NonObserving,
    }
    OutcomeIdentity: AtomicCompareExchangeOutcomeIdentity, "AtomicCompareExchangeOutcomeIdentity" {
        1 => AtomicCompareExchangeOutcome,
        2 => AtomicCompareExchangeOnceOutcome,
        3 => AtomicTryExchangeOutcome,
        4 => AtomicTryExchangeOnceOutcome,
    }
    Ordering: MemoryOrdering, "MemoryOrdering" {
        1 => NoOrdering, 2 => Receive, 3 => Publish, 4 => ReceivePublish, 5 => GlobalOrder,
    }
    Fence: FenceOrdering, "FenceOrdering" {
        1 => Receive, 2 => Publish, 3 => ReceivePublish,
    }
    Event: AtomicAccessEvent, "AtomicAccessEvent" {
        1 => Load { ordering: Ordering },
        2 => Store { value: Id, ordering: Ordering },
        3 => ReadModifyWrite { operation: ReadModifyWrite, operand: Id, ordering: Ordering },
        4 => Swap { value: Id, ordering: Ordering },
        5 => CompareExchange { expected: Id, replacement: Id, success: Ordering, failure: Ordering },
        6 => CompareExchangeOnce {
            custody: OnceCustody,
            expected: Id,
            replacement: Id,
            success: Ordering,
            failure: Ordering,
        },
    }
}

wire_record! {
    RawOnceCustody: AtomicCompareExchangeOnceResultCustody {
        attempt: AttemptAxis,
        observation: ObservationAxis,
        outcome_identity: OutcomeIdentity,
    }
}

pub(crate) struct OnceCustody;
impl Field<AtomicCompareExchangeOnceResultCustody> for OnceCustody {
    fn write(
        writer: &mut Writer,
        custody: &AtomicCompareExchangeOnceResultCustody,
    ) -> Result<(), CodecError> {
        if !custody.is_canonical() {
            return crate::codec_error::malformed("atomic attempt has inconsistent result custody");
        }
        RawOnceCustody::write(writer, custody)
    }
    fn read(reader: &mut Reader<'_>) -> Result<AtomicCompareExchangeOnceResultCustody, CodecError> {
        let custody = RawOnceCustody::read(reader)?;
        if !custody.is_canonical() {
            return crate::codec_error::malformed("atomic attempt has inconsistent result custody");
        }
        Ok(custody)
    }
}

pub(crate) fn encode_atomic_access(
    writer: &mut Writer,
    place: semantic_vocabulary::PlaceId,
    path: &Vec<terminal_psi::StructuralPathSegment>,
    event: AtomicAccessEvent,
    resident_obligation: Option<semantic_vocabulary::ObligationId>,
) -> Result<(), CodecError> {
    // Reject non-canonical CompareExchangeOnce custody before emitting the
    // opcode, place, or path bytes.
    if let AtomicAccessEvent::CompareExchangeOnce { custody, .. } = event
        && !custody.is_canonical()
    {
        return crate::codec_error::malformed("atomic attempt has inconsistent result custody");
    }
    // Tag 131 carries a leading resident-obligation ID; tag 93 omits it.
    writer.u8(if resident_obligation.is_some() {
        131
    } else {
        93
    });
    if let Some(obligation) = resident_obligation {
        writer.id(obligation);
    }
    writer.id(place);
    <Path as Field<_>>::write(writer, path)?;
    Event::write(writer, &event)
}

pub(crate) fn decode_atomic_access(
    reader: &mut Reader<'_>,
    restricted: bool,
) -> Result<OperationKind, CodecError> {
    Ok(OperationKind::AtomicAccess {
        resident_obligation: restricted.then(|| reader.id("ObligationId")).transpose()?,
        place: reader.id("PlaceId")?,
        path: <Path as Field<_>>::read(reader)?,
        event: Event::read(reader)?,
    })
}
