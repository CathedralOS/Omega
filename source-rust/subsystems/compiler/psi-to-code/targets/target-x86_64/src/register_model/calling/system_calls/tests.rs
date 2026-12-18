// Unit tests verifying Linux x86-64 system-call constraint rows against the canonical register model.

#[test]
fn system_call_rows_retain_exact_arguments_results_and_clobbers() {
    let physical = crate::validated_x86_64_physical_register_model();
    register_model::test_support::assert_system_call_rows(
        physical,
        &crate::x86_64_register_constraint_catalog(physical),
        &super::roster(),
        "rcx",
        |catalog, model| crate::validate_x86_64_register_constraint_catalog(catalog, model).is_ok(),
    );
}
