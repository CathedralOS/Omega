// Verifies AArch64 floating-point return encoding and scalar-float call roster completeness.

use super::super::{
    aarch64_register_constraint_catalog, validate_aarch64_register_constraint_catalog,
};

#[test]
fn floating_return_uses_ordinary_return_bytes_and_exact_home() {
    let physical = crate::validated_aarch64_physical_register_model();
    let home = physical.model().view_named("d0").unwrap().id;
    let wrong = physical.model().view_named("d1").unwrap().id;
    let kind = selected_instructions::SelectedInstructionKind::ReturnScalar;
    let alternative = selected_instructions::MachineAlternativeKey {
        family: selected_instructions::MachineAlternativeFamily::ReturnScalar,
        variant: 0,
    };
    let encoded = isa_aarch64::encode_aarch64_selected_form(physical, kind, alternative, &[home])
        .expect("floating return");
    isa_aarch64::validate_aarch64_selected_form_encoding(
        physical,
        kind,
        alternative,
        &[home],
        encoded.bytes(),
    )
    .unwrap();
    assert!(
        isa_aarch64::validate_aarch64_selected_form_encoding(
            physical,
            kind,
            alternative,
            &[wrong],
            encoded.bytes()
        )
        .is_err()
    );
}

#[test]
fn scalar_float_roster_is_complete_and_binds_result_home_and_clobbers() {
    let physical = crate::validated_aarch64_physical_register_model();
    register_model::test_support::assert_float_scalar_call_rows(
        physical,
        &aarch64_register_constraint_catalog(physical),
        &super::rosters(),
        ["d0", "d1"],
        |catalog, model| validate_aarch64_register_constraint_catalog(catalog, model).is_ok(),
    );
}
