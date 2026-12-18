// Unit tests verifying canonical catalog reuse, foreign-catalog rejection, and architecture-mismatch propagation.

use super::{MachineEffectStageError, prepared_machine_effect_catalog};
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    MachineSemanticKind, MachineSizeKnowledge, canonical_machine_effect_catalog,
    machine_effect_catalog_identity,
};
use target::{Architecture, NativeTarget};

fn hosted_targets() -> [NativeTarget; 5] {
    [
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ]
}

#[test]
fn catalog_handoff_reuses_the_producers_catalog_and_identity() {
    for target in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        // Default preparation must populate the canonical owner, not wrap a
        // separately reconstructed/validated copy in another cache.
        let canonical =
            canonical_machine_effect_catalog::<&str>(target, environment.constraints(), |_, _| {
                Err("the prepared catalog must already be retained")
            })
            .unwrap();
        assert!(std::sync::Arc::ptr_eq(&prepared, &canonical));
        assert_eq!(
            prepared.identity(),
            machine_effect_catalog_identity(prepared.catalog())
        );
    }
}

#[test]
fn catalog_handoff_keeps_supplied_catalogs_on_the_validation_path() {
    for target in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let mut changed = prepared.catalog().clone();
        changed
            .declaration_by_semantic_mut(MachineSemanticKind::MaterializeI64)
            .unwrap()
            .edit_alternatives(|alts| {
                alts[0].size = MachineSizeKnowledge::ExactBytes(1);
            });
        match target.architecture {
            Architecture::X86_64 => assert!(matches!(
                target_x86_64::validate_x86_64_machine_effect_catalog(target, environment.constraints(), changed),
                Err(target_x86_64::X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)
            )),
            Architecture::Aarch64 => assert!(matches!(
                target_aarch64::validate_aarch64_machine_effect_catalog(target, environment.constraints(), changed),
                Err(target_aarch64::Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)
            )),
            Architecture::Riscv64 | Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => {
                unreachable!("hosted_targets() only contains native x86_64/aarch64 targets")
            }
        }
    }
}

#[test]
fn catalog_handoff_propagates_an_architecture_mismatch() {
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let target = NativeTarget::windows_arm64();
    assert!(matches!(
        prepared_machine_effect_catalog(target, environment.constraints()),
        Err(MachineEffectStageError::Aarch64Catalog(
            target_aarch64::Aarch64MachineEffectCatalogValidationError::TargetArchitectureMismatch
        ))
    ));
}
