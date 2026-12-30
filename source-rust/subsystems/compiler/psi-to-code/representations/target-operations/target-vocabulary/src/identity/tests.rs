// Tests verifying canonical integer-width identity bytes, width-parameter scoping, and numeric work-settlement wire encoding.

#[test]
fn boolean_identities_always_include_the_storage_width() {
    for bits in [1u16, 8, 9, 256, 4096] {
        let mut bytes = Vec::new();
        let scalar =
            semantic_vocabulary::ScalarType::boolean_storage_type(u64::from(bits)).unwrap();
        super::encode_scalar_type(&mut bytes, scalar);
        let [low, high] = bits.to_le_bytes();
        assert_eq!(bytes, [4, low, high]);
    }
}

#[test]
fn raw_width_identity_keeps_fixed_bytes_and_scopes_parameters() {
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};
    let encode = |integer| {
        let mut bytes = Vec::new();
        super::encode_integer_type(&mut bytes, integer);
        bytes
    };
    let fixed = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    assert_eq!(encode(fixed), [0, 1, 64, 0]);
    assert_eq!(encode(IntegerType::address(64).unwrap()), [1, 1, 64, 0]);
    let parameter = |owner, value| {
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(owner).unwrap(),
                value: ValueId::new(value).unwrap(),
            },
        )
    };
    for other in [fixed, parameter(2, 1), parameter(1, 2)] {
        assert_ne!(encode(parameter(1, 1)), encode(other));
    }
}

#[test]
fn work_settlements_preserve_numeric_wire_encoding() {
    use super::{PsiProvenance, WorkSettlement, encode_work};
    use semantic_vocabulary::{EdgeId, OperationId};
    let mut bytes = Vec::new();
    encode_work(
        &mut bytes,
        &[
            WorkSettlement {
                site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
                units: 3,
            },
            WorkSettlement {
                site: PsiProvenance::Edge(EdgeId::new(9).unwrap()),
                units: 5,
            },
        ],
    );
    assert_eq!(
        bytes,
        [
            2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 0,
            0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0,
        ]
    );
}
