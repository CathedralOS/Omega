// Unit tests verifying `AtomicForm` width admission, dense ordinals, tag round-trips, and ordering legality.

use super::*;
use semantic_vocabulary::{IntegerSign, ValueId};
use terminal_psi::MemoryOrdering;

#[test]
fn atomic_forms_require_a_supported_concrete_fixed_width() {
    use semantic_vocabulary::{MachineId, WidthParameter};
    let event = AtomicAccessEvent::Load {
        ordering: MemoryOrdering::NoOrdering,
    };
    for bits in [8, 16, 32, 64] {
        let integer = IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
        assert_eq!(
            u16::from(
                AtomicForm::from_access(integer, event)
                    .unwrap()
                    .width
                    .bytes()
            ) * 8,
            bits
        );
    }
    let symbolic = IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    for integer in [
        symbolic,
        IntegerType::new(IntegerSign::Unsigned, 13).unwrap(),
        IntegerType::address(64).unwrap(),
    ] {
        assert_eq!(AtomicForm::from_access(integer, event), None);
    }
}

#[test]
fn atomic_forms_have_unique_dense_identities_and_exact_operand_roles() {
    for (ordinal, form) in AtomicForm::ALL.into_iter().enumerate() {
        assert_eq!(usize::from(form.ordinal()), ordinal);
        assert_eq!(AtomicForm::from_ordinal(form.ordinal()), Some(form));
        if let Some(payload) = form.machine_payload() {
            assert_eq!(AtomicForm::from_once_payload(payload), Some(form));
        } else {
            assert_eq!(AtomicForm::from_machine_tag(form.machine_tag()), Some(form));
        }
        assert_eq!(
            form.operand_count(),
            match form.operation {
                AtomicOperation::Load | AtomicOperation::Store => 2,
                AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => 7,
                AtomicOperation::CompareExchange => 4,
                AtomicOperation::CompareExchangeOnce => 5,
                AtomicOperation::FetchAdd
                | AtomicOperation::FetchSub
                | AtomicOperation::FetchAnd
                | AtomicOperation::FetchOr
                | AtomicOperation::FetchXor
                | AtomicOperation::Swap => 3,
            }
        );
        assert_eq!(
            form.observed_operand().is_some(),
            form.operation != AtomicOperation::Store
        );
    }
    assert_eq!(AtomicForm::from_ordinal(AtomicForm::COUNT as u8), None);
}

#[test]
fn stronger_native_ordering_does_not_admit_illegal_source_ordering() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let value = ValueId::new(1).unwrap();
    for event in [
        AtomicAccessEvent::Load {
            ordering: MemoryOrdering::Publish,
        },
        AtomicAccessEvent::Store {
            value,
            ordering: MemoryOrdering::Receive,
        },
        AtomicAccessEvent::CompareExchange {
            expected: value,
            replacement: value,
            success: MemoryOrdering::NoOrdering,
            failure: MemoryOrdering::Receive,
        },
    ] {
        assert_eq!(AtomicForm::from_access(integer, event), None);
    }
    for ordering in [
        MemoryOrdering::NoOrdering,
        MemoryOrdering::Receive,
        MemoryOrdering::Publish,
        MemoryOrdering::ReceivePublish,
        MemoryOrdering::GlobalOrder,
    ] {
        let form = AtomicForm::from_access(
            integer,
            AtomicAccessEvent::ReadModifyWrite {
                operation: AtomicReadModifyWrite::FetchAdd,
                operand: value,
                ordering,
            },
        )
        .unwrap();
        assert_eq!(form.operation, AtomicOperation::FetchAdd);
        assert_eq!(form.width, AtomicWidth::Bits32);
    }
}
