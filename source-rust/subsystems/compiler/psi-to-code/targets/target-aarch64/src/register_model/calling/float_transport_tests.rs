// Verifies that AArch64 catalog validation rejects forged float-transport operand classes and dropped mixed-call clobbers.

use super::{
    AARCH64_FLOAT32_TO_BITS, aarch64_aapcs64_mixed_unit_call_keys,
    aarch64_register_constraint_catalog, validate_aarch64_register_constraint_catalog,
};
use crate::register_model::physical_model::GPR64;
#[test]
fn transport_and_mixed_call_constraints_reject_forged_classes_and_clobbers() {
    let physical = crate::validated_aarch64_physical_register_model();
    let catalog = aarch64_register_constraint_catalog(physical);
    let mut wrong_transport = catalog.clone();
    let transport = register_model::find_register_constraint_mut(
        &mut wrong_transport.constraints,
        AARCH64_FLOAT32_TO_BITS,
    )
    .unwrap();
    transport.operands[0].class = GPR64;
    assert!(validate_aarch64_register_constraint_catalog(wrong_transport, physical).is_err());
    let mut wrong_call = catalog;
    let call_key = aarch64_aapcs64_mixed_unit_call_keys()[0];
    let call = register_model::find_register_constraint_mut(&mut wrong_call.constraints, call_key)
        .unwrap();
    assert!(call.clobbers.pop().is_some());
    assert!(validate_aarch64_register_constraint_catalog(wrong_call, physical).is_err());
}
