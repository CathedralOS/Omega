// Support for `origins::bodies`: verifies that every unselected Psi operation
// in an omitted body (`ByteSequenceLength`, `StructuralLeafCopy`,
// `ReleaseReference`) is bound to a single valid typed consumer.
use super::super::super::retained::{check_copy_interval, whole_place};
use super::{Function, Unselected};
use semantic_vocabulary::{IntegerSign, PlaceId, ScalarQualificationSetId, ScalarType, ValueId};
use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralTypeShape, TerminalMachine, TerminalModule,
};

fn plain(row: &Operation) {
    assert!(
        row.suspension_crossing.is_none()
            && row.static_reach_binding.is_none()
            && row.required_contract.is_none(),
        "unsupported structural operation context"
    );
}

fn parameter(
    module: &TerminalModule,
    machine: &TerminalMachine,
    place: PlaceId,
) -> (PlaceId, StructuralAccess) {
    let root = whole_place(module, machine, place);
    let formal = machine
        .signature_structural_parameter(root)
        .expect("missing view parameter");
    assert_eq!(
        machine.structural_place_type(place),
        Some(formal.structural_type)
    );
    let kind = &module
        .structural_type(formal.structural_type)
        .unwrap()
        .shape;
    assert!(
        matches!(
            kind,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        ),
        "expected a borrowed byte view"
    );
    (root, formal.access)
}

enum LengthUse {
    Read,
    Write,
    Scalar,
}

fn length_use(
    consumer: &OperationKind,
    place: PlaceId,
    value: ValueId,
    access: StructuralAccess,
) -> LengthUse {
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    if let OperationKind::ByteSequenceRead {
        source,
        index,
        length,
        ..
    } = consumer
    {
        assert!(
            source.path.is_empty()
                && source.place == place
                && source.access == SharedBorrow
                && *index != value
                && *length == value,
            "wrong read length source"
        );
        LengthUse::Read
    } else if let OperationKind::ByteSequenceWrite {
        destination,
        index,
        value: byte,
        length,
        ..
    } = consumer
    {
        assert!(
            destination.path.is_empty()
                && destination.place == place
                && destination.access == MutableBorrow
                && access == MutableBorrow
                && *index != value
                && *byte != value
                && *length == value,
            "wrong write length source"
        );
        LengthUse::Write
    } else {
        assert!(
            matches!(
                consumer,
                OperationKind::IntegerLessThan { left, right }
                    | OperationKind::IntegerLessOrEqual { left, right }
                    | OperationKind::ExactIntegerSubtract { left, right, .. }
                    if (*left == value) ^ (*right == value)
            ),
            "unaccounted length consumer"
        );
        LengthUse::Scalar
    }
}

fn release_of(row: &Operation, place: PlaceId) -> bool {
    matches!(&row.kind, OperationKind::ReleaseReference { source, path } if *source == place && path.is_empty())
        && matches!(row.result, OperationResult::Unit)
}

pub(super) fn check(
    gaps: &mut Unselected,
    module: &TerminalModule,
    machine: &TerminalMachine,
    function: &Function,
) {
    let selected = |row: &Operation| function.operations.binary_search(&row.id.get()).is_ok();
    let mut lengths = Vec::new();
    let mut paired = Vec::new();
    let mut releases = Vec::new();
    for block in &machine.blocks {
        let rows = &block.operations;
        for (position, row) in rows.iter().enumerate() {
            if selected(row) {
                continue;
            }
            plain(row);
            gaps.record(machine.id.get(), row.id.get(), &row.kind);
            let rest = &rows[position + 1..];
            if let OperationKind::ByteSequenceLength { source } = &row.kind {
                assert!(source.path.is_empty() && source.access == StructuralAccess::SharedBorrow);
                let (_, access) = parameter(module, machine, source.place);
                assert!(matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ));
                let result = row.result.as_scalar().unwrap();
                lengths.push(result.id);
                assert_eq!(result.qualifications, ScalarQualificationSetId::ZERO);
                assert!(
                    matches!(result.scalar_type, ScalarType::Integer(kind) if kind.sign() == IntegerSign::Unsigned && kind.bits() == Some(64))
                );
                let mut following = rest.iter();
                let mut consumer = following.next().expect("missing length consumer");
                if matches!(&consumer.kind, OperationKind::IntegerConstant { .. }) {
                    plain(consumer);
                    consumer = following
                        .next()
                        .expect("missing length consumer after literal");
                }
                plain(consumer);
                assert!(
                    selected(consumer),
                    "length consumer missing from selected inventory"
                );
                match length_use(&consumer.kind, source.place, result.id, access) {
                    LengthUse::Read => gaps.reads += 1,
                    LengthUse::Write => gaps.writes += 1,
                    LengthUse::Scalar => gaps.scalars += 1,
                }
            } else if let OperationKind::StructuralLeafCopy { source, path } = &row.kind {
                let (root, access) = parameter(module, machine, *source);
                assert!(path.is_empty() && access == StructuralAccess::SharedBorrow);
                let copy = row.result.as_structural().unwrap();
                assert_eq!(
                    machine.structural_place_type(*source),
                    Some(copy.structural_type)
                );
                assert_ne!(copy.place, *source);
                assert!(std::ptr::eq(
                    machine.producing_operation(copy.place).unwrap().0,
                    row
                ));
                let shared = |argument: &terminal_psi::StructuralArgument| {
                    assert!(
                        argument.access == StructuralAccess::SharedBorrow
                            && argument.path.is_empty(),
                        "wrong shared copy argument"
                    );
                };
                let mut uses = 0;
                for (offset, consumer) in rest.iter().enumerate() {
                    for (slot, argument) in consumer
                        .kind
                        .structural_arguments()
                        .iter()
                        .enumerate()
                        .filter(|(_, argument)| argument.place == copy.place)
                    {
                        shared(argument);
                        uses += 1;
                        plain(consumer);
                        assert!(selected(consumer), "missing selected shared call");
                        let call = consumer.module_invocation().expect("missing direct call");
                        assert!(
                            call.claim_transfers.is_empty() && call.crash_continuations.is_empty()
                        );
                        let formal =
                            &module.machine(call.callee).unwrap().structural_parameters[slot];
                        assert_eq!(formal.structural_type, copy.structural_type);
                        assert_eq!(formal.access, argument.access);
                        check_copy_interval(module, machine, &rows[..position + 1 + offset], row);
                        let release = rest.get(offset + 1).expect("missing release after call");
                        assert!(release_of(release, copy.place), "wrong release after call");
                        paired.push(release.id.get());
                    }
                }
                for (_, target, arguments) in block.terminator.successor_edge_transfers() {
                    for (slot, argument) in arguments
                        .iter()
                        .enumerate()
                        .filter(|(_, argument)| argument.place == copy.place)
                    {
                        shared(argument);
                        uses += 1;
                        let destination =
                            &machine.block(&target).unwrap().structural_parameters[slot];
                        // Resolving the destination checks each predecessor's
                        // interval, type, cleanup roster and common initializer.
                        assert_eq!(whole_place(module, machine, destination.place), root);
                        gaps.transfers += 1;
                    }
                }
                assert_eq!(uses, 1, "expected one local shared copy consumer");
            } else if let OperationKind::ReleaseReference { source, .. } = &row.kind {
                assert!(release_of(row, *source));
                releases.push(row.id.get());
            }
        }
    }
    check_length_uses(machine, &mut lengths);
    assert_eq!(paired, releases, "unpaired reference release");
    gaps.pairs += paired.len();
}

// The local check found one use. Count the complete runtime scalar
// operand stream once to exclude another use outside that block.
fn check_length_uses(machine: &TerminalMachine, lengths: &mut [ValueId]) {
    if lengths.is_empty() {
        return;
    }
    lengths.sort_unstable_by_key(|value| value.get());
    assert!(
        lengths.windows(2).all(|pair| pair[0] != pair[1]),
        "duplicate length definition"
    );
    let mut counts = vec![0usize; lengths.len()];
    let mut record = |value: ValueId| {
        if let Ok(index) = lengths.binary_search_by_key(&value.get(), |item| item.get()) {
            counts[index] += 1;
        }
    };
    for block in &machine.blocks {
        for operation in &block.operations {
            operation.kind.clone().map_scalar_uses(&mut |value| {
                record(value);
                value
            });
        }
        block.terminator.visit_scalar_uses(&mut record);
    }
    assert!(
        counts.iter().all(|count| *count == 1),
        "ambiguous unselected length use"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    use semantic_vocabulary::{ObligationId, OperationId};
    use terminal_psi::StructuralArgument;

    #[test]
    fn byte_writes_require_the_same_place_length_and_mutable_access() {
        let place = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();
        let length = ValueId::new(7).unwrap();
        let index = ValueId::new(8).unwrap();
        let byte = ValueId::new(9).unwrap();
        let write = OperationKind::ByteSequenceWrite {
            destination: StructuralArgument {
                place,
                path: Vec::new().into(),
                access: MutableBorrow,
            },
            index,
            value: byte,
            length,
            obligation: ObligationId::new(1).unwrap(),
        };
        assert!(matches!(
            length_use(&write, place, length, MutableBorrow),
            LengthUse::Write
        ));
        for (root, value, access) in [
            (other, length, MutableBorrow),
            (place, index, MutableBorrow),
            (place, byte, MutableBorrow),
            (place, length, SharedBorrow),
        ] {
            assert!(std::panic::catch_unwind(|| length_use(&write, root, value, access)).is_err());
        }
    }

    #[test]
    fn a_comparison_must_read_the_original_length() {
        let place = PlaceId::new(1).unwrap();
        let left = ValueId::new(3).unwrap();
        let right = ValueId::new(4).unwrap();
        let test = OperationKind::IntegerLessThan { left, right };
        assert!(matches!(
            length_use(&test, place, right, SharedBorrow),
            LengthUse::Scalar
        ));
        let unrelated = ValueId::new(5).unwrap();
        assert!(
            std::panic::catch_unwind(|| length_use(&test, place, unrelated, SharedBorrow)).is_err()
        );
    }

    #[test]
    fn release_must_consume_the_actual_temporary() {
        let source = PlaceId::new(3).unwrap();
        let row = Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source,
                path: Vec::new(),
            },
        );
        assert!(release_of(&row, source));
        assert!(!release_of(&row, PlaceId::new(2).unwrap()));
    }
}
