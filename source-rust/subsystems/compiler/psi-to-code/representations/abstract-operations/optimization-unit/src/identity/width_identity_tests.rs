// We verify that integer-width identity encoding preserves fixed-width bytes
// and distinguishes parameterized width owners and address carriers.

use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};

fn identity(integer: IntegerType) -> Vec<u8> {
    let mut bytes = super::unit_encoding::CanonicalBytes::collect();
    super::carrier_encoding::encode_integer_type(&mut bytes, integer);
    bytes.finish()
}

fn range_identity(integer: IntegerType) -> Vec<u8> {
    let mut bytes = Vec::new();
    semantic_vocabulary::identity_encoding::encode_integer_type(&mut bytes, integer);
    bytes
}

#[test]
fn width_identities_keep_fixed_bytes_and_distinguish_rigid_parameter_owners() {
    let fixed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    assert_eq!(identity(fixed), [2, 32, 0]);
    assert_ne!(
        identity(IntegerType::address(64).unwrap()),
        identity(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    );
    assert_eq!(range_identity(fixed), [1, 1, 32, 0]);
    let parameter = |owner, value| {
        IntegerType::parameterized(
            IntegerSign::Signed,
            WidthParameter {
                owner: MachineId::new(owner).unwrap(),
                value: ValueId::new(value).unwrap(),
            },
        )
    };
    let first = parameter(1, 1);
    for other in [fixed, parameter(2, 1), parameter(1, 2)] {
        assert_ne!(identity(first), identity(other));
        assert_ne!(range_identity(first), range_identity(other));
    }
    assert!(semantic_vocabulary::ClosedIntegerType::try_from(first).is_err());
}
