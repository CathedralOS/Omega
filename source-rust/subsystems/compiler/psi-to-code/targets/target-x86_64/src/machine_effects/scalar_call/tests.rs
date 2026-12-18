// Conformance test verifying Linux x86-64 syscall effects against user-space call state and clobbers.

use target::NativeTarget;

#[test]
fn system_call_effects_reject_user_space_call_state_and_missing_clobbers() {
    let physical = crate::validated_x86_64_physical_register_model();
    let constraints = crate::validate_x86_64_register_constraint_catalog(
        crate::x86_64_register_constraint_catalog(physical),
        physical,
    )
    .unwrap();
    let target = NativeTarget::linux_x64();
    let catalog = crate::x86_64_machine_effect_catalog(target, &constraints).unwrap();
    crate::validate_x86_64_machine_effect_catalog(target, &constraints, catalog.clone())
        .expect("kernel entry effects");
    let other =
        crate::x86_64_machine_effect_catalog(NativeTarget::macos_x64(), &constraints).unwrap();
    isa_conformance::system_call::effects_conformance(
        &constraints,
        &catalog,
        &crate::x86_64_linux_system_call_keys(),
        physical.model().view_named("rsp").unwrap().id,
        &other,
    );
}
