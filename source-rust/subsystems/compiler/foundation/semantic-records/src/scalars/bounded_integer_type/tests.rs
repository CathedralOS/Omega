// Unit tests verifying that `BoundedIntegerType::new` rejects inverted,
// out-of-range, wrong-sign, and address-carrier ranges while admitting valid
// singleton intervals.

use super::{BoundedIntegerType, IntegerType, IntegerValue};
use crate::IntegerSign;

#[test]
fn bounded_integer_type_rejects_invalid_endpoints_and_address_carriers() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    for (minimum, maximum) in [
        (IntegerValue::Signed(1), IntegerValue::Signed(0)),
        (IntegerValue::Signed(-129), IntegerValue::Signed(0)),
        (IntegerValue::Signed(0), IntegerValue::Signed(128)),
        (IntegerValue::Unsigned(0), IntegerValue::Unsigned(1)),
    ] {
        assert!(BoundedIntegerType::new(integer, minimum, maximum).is_err());
    }
    assert!(
        BoundedIntegerType::new(
            IntegerType::address(64).unwrap(),
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(1)
        )
        .is_err()
    );
    let singleton = BoundedIntegerType::new(
        integer,
        IntegerValue::Signed(-128),
        IntegerValue::Signed(-128),
    )
    .unwrap();
    assert!(singleton.contains(IntegerValue::Signed(-128)));
    assert!(!singleton.contains(IntegerValue::Signed(-127)));
}
