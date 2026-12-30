// Support for `retained::borrows`: proves that a shared leaf copy stays valid
// until its use within the same block by restricting intervening operations to
// a closed set of storage-preserving ops and pure scalar leaf calls.
use terminal_psi::{Operation, OperationKind, TerminalMachine, TerminalModule, Terminator};

pub(in crate::aegraph::byte_site_replay) fn check(
    module: &TerminalModule,
    machine: &TerminalMachine,
    before_use: &[Operation],
    copy: &Operation,
) -> usize {
    let between = after_copy(before_use, copy);
    let result = copy
        .result
        .as_structural()
        .expect("missing structural copy result");
    assert!(
        result.is_unrestricted_plain()
            && result.additional_input_qualifications.is_empty()
            && result.qualification_establishments.is_empty(),
        "qualified or affine copy"
    );
    for operation in between {
        assert!(
            preserves(
                operation,
                |callee| module.machine(callee).is_some_and(scalar_leaf),
                |place| {
                    machine
                        .producing_operation(place)
                        .is_some_and(|(producer, kind)| {
                            std::ptr::eq(producer, operation)
                                && operation
                                    .result
                                    .as_structural()
                                    .is_some_and(|output| output.structural_type == kind)
                        })
                }
            ),
            "unproved storage effect after shared copy {:?} at {:?}",
            copy.id,
            operation.id
        );
    }
    between.len()
}

// Compare the exact operation in the decoded machine. Numerical ordering
// of IDs alone cannot exclude a branch entering after the producer.
fn after_copy<'body>(before_use: &'body [Operation], copy: &Operation) -> &'body [Operation] {
    assert!(copy.suspension_crossing.is_none(), "suspended copy");
    let position = before_use
        .iter()
        .position(|operation| std::ptr::eq(operation, copy))
        .expect("shared copy must precede use in the same block");
    &before_use[position + 1..]
}

fn preserves(
    operation: &Operation,
    pure_call: impl FnOnce(semantic_vocabulary::MachineId) -> bool,
    fresh: impl FnOnce(semantic_vocabulary::PlaceId) -> bool,
) -> bool {
    if operation.suspension_crossing.is_some()
        || operation.required_contract.is_some()
        || operation.static_reach_binding.is_some()
    {
        return false;
    }
    use OperationKind::*;
    if matches!(
        &operation.kind,
        BooleanNot { .. }
            | ExactIntegerAdd { .. }
            | ExactIntegerSubtract { .. }
            | ExactIntegerMultiply { .. }
            | IntegerConstant { .. }
            | BooleanConstant { .. }
            | IntegerEqual { .. }
            | IntegerLessThan { .. }
            | IntegerLessOrEqual { .. }
            | IntegerBitwiseNot { .. }
            | IntegerBitwiseAnd { .. }
            | IntegerBitwiseOr { .. }
            | IntegerBitwiseXor { .. }
            | IntegerWiden { .. }
            | WrappingIntegerAdd { .. }
            | WrappingIntegerSubtract { .. }
            | WrappingIntegerMultiply { .. }
            | WrappingIntegerShiftLeft { .. }
            | WrappingIntegerShiftRight { .. }
            | PrimitiveScalarRead { .. }
    ) {
        return operation.result.as_scalar().is_some();
    }
    if let Call {
        callee,
        crash_continuations,
        ..
    } = &operation.kind
    {
        return crash_continuations.is_empty()
            && operation.result.as_scalar().is_some()
            && pure_call(*callee);
    }
    matches!(operation.kind, EstablishScalarArray { .. })
        && operation
            .result
            .as_structural()
            .is_some_and(|output| fresh(output.place))
}

// A direct call can only be transparent here if its entire body is
// storage-free. Disallow nested calls even when the signature is scalar.
fn scalar_leaf(machine: &TerminalMachine) -> bool {
    machine.structural_parameters.is_empty()
        && machine.structural_places.is_empty()
        && machine.block(&machine.entry).is_some()
        && machine.blocks.iter().all(|body| {
            body.assembly_exit.is_none()
                && body.structural_parameters.is_empty()
                && matches!(
                    body.terminator,
                    Terminator::Jump { .. }
                        | Terminator::Conditional { .. }
                        | Terminator::Return { .. }
                )
                && body
                    .terminator
                    .cleanup_rosters()
                    .all(|(_, actions)| actions.is_empty())
                && body
                    .terminator
                    .successor_storage_transfers()
                    .all(|(_, arguments)| arguments.is_empty())
                && body.operations.iter().all(|step| {
                    !matches!(step.kind, OperationKind::PrimitiveScalarRead { .. })
                        && preserves(step, |_| false, |_| false)
                })
        })
}

// Retiring the transferred plain temporary ends its binding. It must
// neither retire the source nor invoke a cleanup with unknown effects.
pub(super) fn safe_cleanup(
    actions: &[terminal_psi::TerminalAffineCleanupAction],
    temporary: semantic_vocabulary::PlaceId,
) -> bool {
    use terminal_psi::TerminalAffineCleanupAction::RetireHome;
    actions.is_empty() || matches!(actions,[RetireHome(place)] if *place==temporary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        MachineId, OperationId, PlaceId, ScalarQualificationSetId, ScalarType,
        SuspensionCrossingId, ValueId,
    };
    use terminal_psi::{OperationResult, ValueDeclaration};

    fn scalar() -> Operation {
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: ScalarQualificationSetId::ZERO,
            }),
            OperationKind::BooleanConstant { value: true },
        )
    }

    #[test]
    fn interval_uses_the_exact_producer_before_the_use() {
        let steps = [scalar(), scalar(), scalar()];
        assert_eq!(after_copy(&steps, &steps[0]).len(), 2);
        assert!(after_copy(&steps[..1], &steps[0]).is_empty());
        for other in [&steps[2], &scalar()] {
            assert!(std::panic::catch_unwind(|| after_copy(&steps[..2], other)).is_err());
        }
    }

    #[test]
    fn writes_and_unresolved_calls_break_the_copy_proof() {
        let inspect = |operation: &Operation| preserves(operation, |_| false, |_| false);
        let mut step = scalar();
        assert!(inspect(&step));
        step.suspension_crossing = SuspensionCrossingId::new(1);
        assert!(!inspect(&step));
        step.suspension_crossing = None;
        let callee = MachineId::new(1).unwrap();
        step.kind = OperationKind::Call {
            callee,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        };
        assert!(!inspect(&step));
        assert!(preserves(&step, |target| target == callee, |_| false));
        step.result = OperationResult::Unit;
        step.kind = OperationKind::WriteOnlyPrimitiveStore {
            destination: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            value: ValueId::new(1).unwrap(),
            range_obligation: None,
        };
        assert!(!preserves(&step, |_| true, |_| true));
    }

    #[test]
    fn retirement_must_belong_only_to_the_transferred_temporary() {
        use terminal_psi::TerminalAffineCleanupAction::{DiscardRoot, RetireHome};
        let owned = PlaceId::new(2).unwrap();
        let source = PlaceId::new(1).unwrap();
        assert!(safe_cleanup(&[], owned));
        assert!(safe_cleanup(&[RetireHome(owned)], owned));
        assert!(!safe_cleanup(&[RetireHome(source)], owned));
        assert!(!safe_cleanup(
            &[RetireHome(owned), RetireHome(owned)],
            owned
        ));
        assert!(!safe_cleanup(&[DiscardRoot(owned)], owned));
    }
}
