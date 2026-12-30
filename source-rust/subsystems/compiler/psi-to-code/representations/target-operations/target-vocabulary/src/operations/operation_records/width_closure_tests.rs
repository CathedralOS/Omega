// Tests verifying that atomic storage integer resolution requires closed widths, legal memory orderings, and excludes address integers and boolean RMW.

use super::*;
use semantic_vocabulary::{ClosedIntegerType, WidthParameter};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
};
use terminal_psi::AtomicAccessEvent;
use terminal_psi::MemoryOrdering;

#[test]
fn atomic_metadata_requires_closed_widths_and_keeps_ordering_and_kind() {
    let load = AtomicAccessEvent::Load {
        ordering: MemoryOrdering::Receive,
    };
    let parameter = WidthParameter {
        owner: MachineId::new(1).unwrap(),
        value: ValueId::new(2).unwrap(),
    };
    let symbolic =
        ScalarType::Integer(IntegerType::parameterized(IntegerSign::Unsigned, parameter));
    assert_eq!(atomic_storage_integer_type(load, symbolic), None);
    for bits in [1, 8, 13, 16, 32, 64, 128] {
        let integer = ClosedIntegerType::new(IntegerSign::Signed, bits).unwrap();
        let expected = matches!(bits, 8 | 16 | 32 | 64).then_some(integer);
        assert_eq!(
            atomic_storage_integer_type_closed(load, ClosedScalarType::Integer(integer)),
            expected
        );
        assert_eq!(
            atomic_storage_integer_type(load, ScalarType::Integer(integer.as_checking())),
            expected.map(ClosedIntegerType::as_checking)
        );
    }
    assert_eq!(
        atomic_storage_integer_type_closed(
            load,
            ClosedScalarType::Integer(ClosedIntegerType::address(64).unwrap())
        ),
        None
    );
    assert!(
        atomic_storage_integer_type(
            load,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        )
        .is_some()
    );
    assert_eq!(
        atomic_storage_integer_type(
            AtomicAccessEvent::Load {
                ordering: MemoryOrdering::Publish
            },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        ),
        None
    );
    assert!(
        atomic_storage_integer_type(
            AtomicAccessEvent::Swap {
                ordering: MemoryOrdering::NoOrdering,
                value: ValueId::FIRST
            },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        )
        .is_some()
    );
    assert_eq!(
        atomic_storage_integer_type(
            AtomicAccessEvent::ReadModifyWrite {
                operation: terminal_psi::AtomicReadModifyWrite::FetchAdd,
                ordering: MemoryOrdering::NoOrdering,
                operand: ValueId::FIRST,
            },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        ),
        None
    );
}
