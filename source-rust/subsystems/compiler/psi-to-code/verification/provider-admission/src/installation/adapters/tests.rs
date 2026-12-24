// Unit tests for `adapters` verifying that `AdmittedProgramProviderContext` and
// `retain_selected_provider_adapters` distinguish different selecting
// declarations even when they resolve to the same realizing machine.

use super::*;
use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow, ServiceMethod};

fn plan() -> ProviderPlan {
    let mut plan = ProviderPlan {
        name: "selected".into(),
        provider_type: "Provider".into(),
        provider_declaration: Some("FirstMap".into()),
        row_numeric_realizations: vec![None],
        target: "windows_x86_64".into(),
        ..Default::default()
    };
    let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    declaration.trait_name = declaration.identities.intern("Boundary");
    declaration.methods.push(ServiceMethod {
        name: "read".into(),
        requirement_owner: "Boundary".into(),
        requirement_identity: declaration.identities.intern("Boundary::read"),
        ..Default::default()
    });
    let requirement = plan.identities.intern("Boundary::read");
    plan.rows.push(ProviderPlanRow {
        method: "read".into(),
        requirement_identity: requirement,
        declared_requirement_identity: requirement,
        calling_signature: None,
        requirement_lifetime_partition: Vec::new(),
        admitted_same_stack_bytes: 0,
        binding: ProviderBinding::CheckedAdapter {
            machine_identity: plan.identities.intern("Shared::read"),
            machine_package_identity: None,
        },
    });
    plan
}

#[test]
fn program_context_rejects_another_selector_of_the_same_implementation() {
    let first_plan = plan();
    let mut other_plan = first_plan.clone();
    other_plan.provider_declaration = Some("SecondMap".into());
    assert_eq!(first_plan.identity_digest(), other_plan.identity_digest());
    let facts = |plan| {
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan])
            .unwrap()
    };
    let first = facts(first_plan);
    let other = facts(other_plan);
    let adapters =
        target_bound_program::SelectedProviderAdapters::from_selected_plans(&first).unwrap();
    adapters.require_selection(&first).unwrap();
    assert_eq!(
        adapters.require_selection(&other).unwrap_err(),
        "physical adapter rows belong to another provider selection",
    );
    for (selected, owner) in [(&first, "FirstMap"), (&other, "SecondMap")] {
        let adapters = retain_selected_provider_adapters(selected).unwrap();
        assert_eq!(adapters.len(), 1);
        assert_eq!(adapters[0].provider_declaration.as_ref(), owner);
        assert_eq!(adapters[0].machine_identity.as_ref(), "Shared::read");
    }
    let psi = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
    };
    let profile = target::TargetProfile::WindowsX64;
    let context = AdmittedProgramProviderContext::new(psi, profile, &first, None);
    assert!(context.require(psi, profile, &first).is_ok());
    assert_eq!(
        context.require(psi, profile, &other).unwrap_err(),
        "program provider context names another selected-plan closure"
    );
    let mut missing = plan();
    missing.provider_declaration = None;
    assert_eq!(
        retain_selected_provider_adapters(&facts(missing)).unwrap_err(),
        "native checked provider plan has no exact selecting declaration"
    );
}
