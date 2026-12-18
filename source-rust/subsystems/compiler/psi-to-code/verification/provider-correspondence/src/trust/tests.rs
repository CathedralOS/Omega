// Unit tests for root-grant correspondence across direct-scan and indexed plan lookups.

use symbols::root_grants::{AuthoredRootGrant, RootGrantSubject};

fn review_grants<'a>(
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    grants: &'a [AuthoredRootGrant],
) -> Result<Vec<(usize, Option<&'a str>)>, diagnostics::Diagnostic> {
    let module = terminal_psi::TerminalModule::declarations();
    super::selected_provider_grants(
        selected,
        grants,
        target::TargetProfile::LinuxX64,
        &module,
        || Ok(Vec::new()),
    )
}

#[test]
fn a_native_grant_needs_the_selected_requirement() {
    let mut grant = claim(2, "allocate");
    grant.subject = RootGrantSubject::BoundaryRequirement {
        declaration: "Buffer::allocate".into(),
        callable: "allocate(u64)".into(),
    };
    let error = review_grants(&Default::default(), &[grant]).unwrap_err();
    assert!(error.message.contains("no unique native binding"));
}

fn claim(index: u32, declaration: &str) -> AuthoredRootGrant {
    AuthoredRootGrant {
        selector: declaration.to_owned(),
        subject: RootGrantSubject::AcceptedMachine {
            declaration: declaration.to_owned(),
            machine: symbols::SymbolHandle::from_arena_index(index),
        },
        subject_package: None,
        selecting_machine: symbols::SymbolHandle::from_arena_index(9),
        source_span: Default::default(),
        selected_targets: Vec::new(),
    }
}

#[test]
fn locked_provider_grants_require_the_selected_application() {
    let selected = build_providers::selections::SelectedProviderPlanFacts::default();
    let mut grant = claim(2, "DisplayName");
    grant.subject = RootGrantSubject::Provider {
        declaration: "Package::Hosted".into(),
        application: Some("Hosted<8>".into()),
    };
    let error = review_grants(&selected, &[grant]).unwrap_err();
    assert!(
        error
            .message
            .contains("0 selected plans for its exact provider declaration and application")
    );
}

#[test]
fn an_accepted_machine_needs_its_own_grant_review() {
    let selected = build_providers::selections::SelectedProviderPlanFacts::default();
    let error = review_grants(&selected, &[claim(2, "Claim")]).unwrap_err();
    assert!(error.message.contains("requires its own admission check"));
}

#[test]
fn reviewed_provider_grants_require_the_selected_application_and_physical_owner() {
    use build_providers::plans::{ProviderPlan, ServiceReceiverApplication};
    use build_providers::selections::SelectedProviderPlanFacts;
    use semantic_vocabulary::PackageKeyIdentity;
    let owner = PackageKeyIdentity::from_digest([17; 32]).unwrap();
    let mut plan = ProviderPlan {
        name: "MetricReader".into(),
        provider_type: "Reader".into(),
        target: "linux_x86_64".into(),
        provider_type_package_identity: Some(owner),
        ..Default::default()
    };
    plan.provider_application = plan.identities.intern("Reader<17>");
    let service = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    service.trait_name = service.identities.intern("Metric");
    service
        .receiver_applications
        .push(ServiceReceiverApplication {
            application: service.trait_name,
            trait_name: service.trait_name,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: Vec::new(),
        });
    let selected = SelectedProviderPlanFacts::from_selected_plans(vec![plan]).unwrap();
    let mut grant = claim(1, "same text for every candidate");
    grant.subject_package = Some(owner);
    grant.subject = RootGrantSubject::Provider {
        declaration: "Reader".into(),
        application: Some("Reader<17>".into()),
    };
    assert_eq!(
        review_grants(&selected, std::slice::from_ref(&grant)).unwrap(),
        [(0, Some("Reader<17>"))],
    );
    let refusal = |grant: &AuthoredRootGrant| {
        review_grants(&selected, std::slice::from_ref(grant))
            .unwrap_err()
            .message
    };
    grant.subject_package = PackageKeyIdentity::from_digest([29; 32]);
    assert!(refusal(&grant).contains("package identity"));
    grant.subject_package = Some(owner);
    grant.subject = RootGrantSubject::Provider {
        declaration: "Reader".into(),
        application: Some("Reader<29>".into()),
    };
    assert!(refusal(&grant).contains("0 selected plans"));

    // A Build row selects `Arm` only for linux_arm64: on this target its
    // grant names no plan and grants nothing. A grant for a provider the
    // Build selects here, or names for no target, still needs its plan.
    let mut arm = claim(2, "Arm");
    arm.subject = RootGrantSubject::Provider {
        declaration: "Arm".into(),
        application: None,
    };
    arm.selected_targets = vec!["linux_arm64".into()];
    assert_eq!(
        review_grants(&selected, std::slice::from_ref(&arm)).unwrap(),
        [],
    );
    arm.selected_targets = vec!["linux_arm64".into(), "linux_x86_64".into()];
    assert!(refusal(&arm).contains("0 selected plans"));
    arm.selected_targets.clear();
    assert!(refusal(&arm).contains("0 selected plans"));
}

#[test]
fn direct_scan_and_indexed_provider_grants_agree_with_fallback_and_many_plans() {
    use build_providers::plans::{ProviderPlan, ServiceReceiverApplication};
    use build_providers::selections::SelectedProviderPlanFacts;
    use semantic_vocabulary::PackageKeyIdentity;
    let owner = PackageKeyIdentity::from_digest([42; 32]).unwrap();
    let mut plans = Vec::new();
    // 12 unsorted plans (> 8 threshold) to exercise both direct-scan (1 grant) and indexed (>1 grants).
    for idx in (0u32..12).rev() {
        let mut plan = ProviderPlan {
            name: format!("Plan{idx}"),
            provider_type: if idx == 7 {
                format!("App{idx}")
            } else {
                format!("Decl{idx}")
            },
            target: "linux_x86_64".into(),
            provider_type_package_identity: Some(owner),
            ..Default::default()
        };
        plan.provider_application = plan.identities.intern(&format!("App{idx}"));
        let service = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        service.trait_name = service.identities.intern(&format!("Trait{idx}"));
        service
            .receiver_applications
            .push(ServiceReceiverApplication {
                application: service.trait_name,
                trait_name: service.trait_name,
                trait_package_identity: None,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: Vec::new(),
            });
        plans.push(plan);
    }
    let selected = SelectedProviderPlanFacts::from_selected_plans(plans).unwrap();
    let mut g_primary = claim(1, "g_primary");
    g_primary.subject_package = Some(owner);
    g_primary.subject = RootGrantSubject::Provider {
        declaration: "Decl3".into(),
        application: Some("App3".into()),
    };
    let mut g_fallback = claim(2, "g_fallback");
    g_fallback.subject_package = Some(owner);
    g_fallback.subject = RootGrantSubject::Provider {
        declaration: "DifferentDecl".into(),
        application: Some("App7".into()),
    };
    let grants = [g_primary, g_fallback];
    // Direct-scan fast path (1 grant, 12 plans)
    let r_primary = review_grants(&selected, &grants[0..1]).unwrap();
    let r_fallback = review_grants(&selected, &grants[1..2]).unwrap();
    // Indexed path (2 grants, 12 plans)
    let r_both = review_grants(&selected, &grants).unwrap();
    assert_eq!(r_both, vec![r_primary[0], r_fallback[0]]);
    assert_eq!(r_both[0].1, Some("App3"));
    assert_eq!(selected.plans()[r_both[0].0].name, "Plan3");
    assert_eq!(r_both[1].1, Some("App7"));
    assert_eq!(selected.plans()[r_both[1].0].name, "Plan7");
}
