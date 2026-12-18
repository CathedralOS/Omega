// Verifies that AArch64 Linux system-call constraint rows keep exact argument,
// result, and clobber contracts and reject class-compatible corruption.

#[test]
fn system_call_rows_retain_exact_arguments_results_and_clobbers() {
    let physical = crate::validated_aarch64_physical_register_model();
    register_model::test_support::assert_system_call_rows(
        physical,
        &crate::aarch64_register_constraint_catalog(physical),
        &super::roster(),
        "x4",
        |catalog, model| {
            crate::validate_aarch64_register_constraint_catalog(catalog, model).is_ok()
        },
    );
}
