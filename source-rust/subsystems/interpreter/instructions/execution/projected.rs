// Verifies that projecting runtime index segments on an operation preserves its identity, call target, and atomic event.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use terminal_psi::{Operation, OperationKind};

// Resolving a runtime index may change operand paths. It cannot change
// which call, boundary or atomic operation executes at this position.
#[inline]
pub(super) fn validate(
    original: &Operation,
    selected: &Operation,
) -> Result<(), TerminalInterpretError> {
    if std::ptr::eq(original, selected) {
        return Ok(());
    }
    let target = |operation: &Operation| operation.declared_invocation().map(|call| call.callee);
    let indirect = |kind: &OperationKind| {
        kind.callable_invocation()
            .map(|call| (call.callee, call.contract))
    };
    let atomic = |kind: &OperationKind| match *kind {
        OperationKind::AtomicAccess {
            place,
            event,
            resident_obligation,
            ..
        } => Some((place, event, resident_obligation)),
        _ => None,
    };
    if original.id != selected.id
        || original.static_reach_binding != selected.static_reach_binding
        || original.required_contract != selected.required_contract
        || original.suspension_crossing != selected.suspension_crossing
        || original.result != selected.result
        || std::mem::discriminant(&original.kind) != std::mem::discriminant(&selected.kind)
        || target(original) != target(selected)
        || indirect(&original.kind) != indirect(&selected.kind)
        || atomic(&original.kind) != atomic(&selected.kind)
    {
        return Err(malformed());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BoundaryMachineId, MachineId, ObligationId, OperationId, PlaceId, SuspensionCrossingId,
        ValueId,
    };
    use terminal_psi::{AtomicAccessEvent, MemoryOrdering, OperationResult, StructuralPathSegment};

    fn operation(kind: OperationKind) -> Operation {
        Operation::unsuspended(OperationId::new(1).unwrap(), OperationResult::Unit, kind)
    }

    #[test]
    fn projection_preserves_the_call_site_and_both_target_namespaces() {
        let direct = |id| {
            operation(OperationKind::CallUnit {
                callee: MachineId::new(id).unwrap(),
                arguments: vec![],
                erased_arguments: vec![],
                erased_proof_arguments: vec![],
                structural_arguments: vec![],
                claim_transfers: vec![],
                requirement_obligations: vec![],
                crash_continuations: vec![],
            })
        };
        let boundary = |id| {
            operation(OperationKind::BoundaryCall {
                boundary: BoundaryMachineId::new(id).unwrap(),
                arguments: vec![],
                structural_arguments: vec![],
                completion_receipts: vec![],
                requirement_obligations: vec![],
            })
        };
        let original = direct(1);
        validate(&original, &original).unwrap();
        assert!(validate(&original, &direct(2)).is_err());
        assert!(validate(&original, &boundary(1)).is_err());
        assert!(validate(&boundary(1), &boundary(2)).is_err());
        let mut changed = original.clone();
        changed.id = OperationId::new(2).unwrap();
        assert!(validate(&original, &changed).is_err());
        changed = original.clone();
        changed.suspension_crossing = Some(SuspensionCrossingId::new(1).unwrap());
        assert!(validate(&original, &changed).is_err());
    }

    #[test]
    fn resolving_an_index_cannot_change_the_atomic_event() {
        let access = |segment, event| {
            operation(OperationKind::AtomicAccess {
                place: PlaceId::new(1).unwrap(),
                path: vec![segment],
                event,
                resident_obligation: None,
            })
        };
        let index = StructuralPathSegment::RuntimeIndex {
            index: ValueId::new(1).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        };
        let store = |ordering| AtomicAccessEvent::Store {
            value: ValueId::new(2).unwrap(),
            ordering,
        };
        let original = access(index, store(MemoryOrdering::Publish));
        let fixed = |event| access(StructuralPathSegment::FixedIndex(3), event);
        validate(&original, &fixed(store(MemoryOrdering::Publish))).unwrap();
        assert!(validate(&original, &fixed(store(MemoryOrdering::GlobalOrder))).is_err());
        let load = AtomicAccessEvent::Load {
            ordering: MemoryOrdering::Receive,
        };
        assert!(validate(&original, &fixed(load)).is_err());
    }
}
