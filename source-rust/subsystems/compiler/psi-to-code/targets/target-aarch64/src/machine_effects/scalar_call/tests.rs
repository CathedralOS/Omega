// Verifies AArch64 Linux system-call effect conformance against the shared ISA conformance suite.

use target::NativeTarget;

#[test]
fn system_call_effects_reject_user_space_call_state_and_missing_clobbers() {
    let physical = crate::validated_aarch64_physical_register_model();
    let constraints = crate::validate_aarch64_register_constraint_catalog(
        crate::aarch64_register_constraint_catalog(physical),
        physical,
    )
    .unwrap();
    let target = NativeTarget::linux_arm64();
    let catalog = crate::aarch64_machine_effect_catalog(target, &constraints).unwrap();
    crate::validate_aarch64_machine_effect_catalog(target, &constraints, catalog.clone())
        .expect("kernel entry effects");
    let other =
        crate::aarch64_machine_effect_catalog(NativeTarget::macos_arm64(), &constraints).unwrap();
    isa_conformance::system_call::effects_conformance(
        &constraints,
        &catalog,
        &crate::aarch64_linux_system_call_keys(),
        physical.model().view_named("sp").unwrap().id,
        &other,
    );
}
