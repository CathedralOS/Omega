// Unit tests for x86-64 floating-scalar return encoding (`xmm0`) and call-roster completeness.

use super::super::{
    validate_x86_64_register_constraint_catalog, x86_64_register_constraint_catalog,
};

#[test]
fn floating_return_uses_ordinary_return_bytes_and_exact_home() {
    let physical = crate::validated_x86_64_physical_register_model();
    let home = physical.model().view_named("xmm0").unwrap().id;
    let wrong = physical.model().view_named("xmm1").unwrap().id;
    let kind = selected_instructions::SelectedInstructionKind::ReturnScalar;
    let alternative = selected_instructions::MachineAlternativeKey {
        family: selected_instructions::MachineAlternativeFamily::ReturnScalar,
        variant: 0,
    };
    let encoded = isa_x86_64::encode_x86_64_selected_form(physical, kind, alternative, &[home])
        .expect("floating return");
    isa_x86_64::validate_x86_64_selected_form_encoding(
        physical,
        kind,
        alternative,
        &[home],
        encoded.bytes(),
    )
    .unwrap();
    assert!(
        isa_x86_64::validate_x86_64_selected_form_encoding(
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
    let physical = crate::validated_x86_64_physical_register_model();
    register_model::test_support::assert_float_scalar_call_rows(
        physical,
        &x86_64_register_constraint_catalog(physical),
        &super::rosters(),
        ["xmm0", "xmm1"],
        |catalog, model| validate_x86_64_register_constraint_catalog(catalog, model).is_ok(),
    );
}
