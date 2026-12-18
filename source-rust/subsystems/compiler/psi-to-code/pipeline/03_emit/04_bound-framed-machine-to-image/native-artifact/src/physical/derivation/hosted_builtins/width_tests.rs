// Unit tests verifying that `signed_immediate_fits_declared` requires a concrete integer width and rejects out-of-range or parameterized-width immediates.

use super::*;
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};

#[test]
fn hosted_immediate_requires_a_known_width_and_original_value_fit() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
    assert!(signed_immediate_fits_declared(
        IntegerValue::Signed(127),
        scalar
    ));
    assert!(!signed_immediate_fits_declared(
        IntegerValue::Signed(128),
        scalar
    ));
    let parameter = ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Signed,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    ));
    assert!(!signed_immediate_fits_declared(
        IntegerValue::Signed(0),
        parameter
    ));
}
