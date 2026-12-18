// Unit tests verifying that primitive access carrier names preserve exact
// closed integer bit widths and address kinds.

use super::*;
use semantic_vocabulary::ClosedIntegerType;

#[test]
fn primitive_schema_names_preserve_exact_closed_width_and_address_kind() {
    for (integer, expected) in [
        (
            ClosedIntegerType::new(IntegerSign::Signed, 24).unwrap(),
            "named(name(i24))",
        ),
        (
            ClosedIntegerType::new(IntegerSign::Unsigned, 13).unwrap(),
            "named(name(u13))",
        ),
        (
            ClosedIntegerType::address(48).unwrap(),
            "named(name(address))",
        ),
    ] {
        assert_eq!(
            primitive_access_carrier(ClosedScalarType::Integer(integer))
                .unwrap()
                .0,
            expected
        );
    }
}
