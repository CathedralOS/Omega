// Qualification test for `selected_input::native`: verifies that a checked private entry RAM recipe rejects mutated access-view rows and cannot be rebound to another target profile or layout geometry.

use super::*;

#[test]
#[ignore = "explicit qualification consumes OMEGA_ENTRY_RAM_CANONICAL_ARTIFACT"]
fn checked_private_entry_recipe_cannot_rebind_target() {
    let path = std::env::var_os("OMEGA_ENTRY_RAM_CANONICAL_ARTIFACT")
        .expect("qualification must supply the actual canonical artifact");
    let bytes = std::fs::read(path).expect("read actual retained canonical bytes");
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("independent canonical admission");
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) =
        artifact.semantic_module().entry
    else {
        panic!("fixture must select an ordinary machine")
    };
    let row = artifact
        .semantic_module()
        .access
        .access_view_inputs
        .iter()
        .find(|row| row.machine == entry)
        .expect("actual direct placed row")
        .clone();
    let selections = psi_target_layouts::terminal_target_context(artifact.view(), "linux_x86_64");
    let layouts = psi_target_layouts::admit_target_layouts(
        artifact.view(),
        &selections,
        &target::TargetProfile::LinuxX64
            .layout_target_facts()
            .expect("Linux catalog geometry"),
    )
    .expect("actual Linux selected geometry");
    let mut wrong_schema = row.clone();
    assert_ne!(wrong_schema.schema_identity, wrong_schema.policy_identity);
    wrong_schema.schema_identity = wrong_schema.policy_identity;
    let mut wrong_seal = row.clone();
    wrong_seal.placement_commitment[0] ^= 1;
    let mut wrong_source_position = row.clone();
    wrong_source_position.position += 1;
    let mut wrong_runtime_position = row.clone();
    wrong_runtime_position.runtime_position += 1;
    let mut wrong_access = row.clone();
    wrong_access.access = terminal_psi::StructuralAccess::Owned;
    let mut wrong_binding = row.clone();
    wrong_binding.binding_is_mutable = !wrong_binding.binding_is_mutable;
    let mut stale_machine = row.clone();
    stale_machine.machine = semantic_vocabulary::MachineId::new(u64::MAX).unwrap();
    for input in [
        wrong_schema,
        wrong_seal,
        wrong_source_position,
        wrong_runtime_position,
        wrong_access,
        wrong_binding,
        stale_machine,
    ] {
        let failure = psi_entry_memory::admit_private_entry_ram(
            artifact.view(),
            &layouts,
            entry,
            &psi_entry_memory::PrivateEntryRamRecipe {
                input,
                contents: vec![41, 0, 0, 0, 3, 0, 0, 0],
            },
        )
        .expect_err("changed row must not lend private RAM");
        assert!(failure.contains("exact borrowed entry row"), "{failure}");
    }
    let recipe = psi_entry_memory::admit_private_entry_ram(
        artifact.view(),
        &layouts,
        entry,
        &psi_entry_memory::PrivateEntryRamRecipe {
            input: row,
            contents: vec![41, 0, 0, 0, 3, 0, 0, 0],
        },
    )
    .expect("complete real checked typed initializer");
    assert_eq!(recipe.layouts(), &layouts);
    assert_eq!(recipe.target(), "linux_x86_64");
    {
        let profile = target::TargetProfile::MacosArm64;
        let other_selections =
            psi_target_layouts::terminal_target_context(artifact.view(), profile.target_name());
        let other = psi_target_layouts::admit_target_layouts(
            artifact.view(),
            &other_selections,
            &profile
                .layout_target_facts()
                .expect("other catalog geometry"),
        )
        .expect("other target has independently admitted geometry");
        assert_ne!(recipe.layouts(), &other);
        let failure = VerifiedNativeArtifactInput::prepare_with_private_entry_ram(
            &authorize_test_artifact(&artifact),
            profile,
            terminal_psi::TargetMachineCallable::Machine(entry),
            std::slice::from_ref(&recipe),
            &NativeExecutionSelection {
                x86_features: target::X86FeatureSet::EMPTY,
                x86_disabled_features: target::X86FeatureSet::EMPTY,
                aarch64_features: target::Aarch64FeatureSet::EMPTY,
                aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
                fuse_loops: false,
                hoist_loop_lengths: false,
                scope: None,
                scalar_applications: None,
                providers: &[],
                plans: &build_providers::selections::SelectedProviderPlanFacts::default(),
                callbacks: &[],
            },
        )
        .expect_err("same checked receipt cannot be rebound to another target");
        assert!(
            format!("{failure:?}").contains("another target or selected geometry"),
            "{failure:?}"
        );
    }
}
