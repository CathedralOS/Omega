//! Check the grant and callback contract a Build selects for a private service.
use super::{fixture_repository, reviewed_policy, run_project_build};
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicySelectedProviders, PackageReviewProviderGrantSelectorKind,
};
use target::TargetProfile;

fn check_selected_plan_target(mut policy: PackagePolicyBaseline, index: usize) {
    assert_eq!(
        policy.selected_providers.plans[index].target,
        policy.target.target_name()
    );
    for target in [TargetProfile::WindowsX64.target_name(), ""] {
        target.clone_into(&mut policy.selected_providers.plans[index].target);
        let component = policy.selected_providers.canonical_bytes().unwrap();
        assert!(
            PackagePolicySelectedProviders::recover_canonical(&component, Default::default())
                .is_err(),
            "recovered selected provider with target {target:?}"
        );
        let baseline = policy.canonical_bytes().unwrap();
        assert!(
            PackagePolicyBaseline::recover_canonical(&baseline, Default::default()).is_err(),
            "recovered package baseline with selected provider target {target:?}"
        );
    }
}

#[test]
fn package_review_retains_the_build_grant_for_a_private_provider() {
    let temporary =
        platform_custody::temporary_directory::TemporaryDirectory::create("private-service", false)
            .unwrap();
    let root = temporary.path();
    let fixture =
        fixture_repository::root().join("samples/spec/language/dynamic_trait_dispatch/target_body");
    for name in ["build.omg", "main.omg"] {
        std::fs::copy(fixture.join(name), root.join(name)).unwrap();
    }
    let target = TargetProfile::LinuxX64;
    let reviewed = reviewed_policy(&root.join("build.omg"), target);
    assert!(reviewed.policy.public_api.traits.is_empty());
    assert!(reviewed.policy.public_api.data.is_empty());
    let plans = &reviewed.policy.selected_providers.plans;
    let index = plans
        .iter()
        .position(|plan| plan.schema_declaration.path == "main.omg::SelectedCombine")
        .expect("the Build selected a provider for the private service");
    let plan = &plans[index];
    assert_eq!(
        plan.provider_type_declaration.as_ref().unwrap().path,
        "main.omg::HostedCombine"
    );
    assert_eq!(
        plan.grants,
        [PackageReviewProviderGrantSelectorKind::ProviderApplication(
            None
        )]
    );
    let [method] = plan.methods.as_slice() else {
        panic!("the service has one callback");
    };
    assert_eq!(
        method.authority.synchronous_invocations,
        [review_evidence::record::PackageReviewSynchronousInvocation::Parameter(0)]
    );
    let policy = reviewed.policy;
    let binary = policy.canonical_bytes().unwrap();
    check_selected_plan_target(policy, index);
    let mut recovered =
        PackagePolicyBaseline::recover_canonical(&binary, Default::default()).unwrap();
    assert_eq!(recovered.canonical_bytes().unwrap(), binary);
    let package = recovered.package;
    recovered
        .validate_package_membership(|key| key == package, Default::default())
        .unwrap();
    let callback = recovered
        .callables
        .callables
        .iter_mut()
        .find(|callable| callable.identity.path == "main.omg::SelectedCombine::probe")
        .unwrap();
    assert_eq!(callback.lifetime_parameter_count, 1);
    callback.lifetime_parameter_count = 0;
    let error = recovered
        .validate_package_membership(|key| key == package, Default::default())
        .unwrap_err();
    assert_eq!(
        error.error(),
        review_evidence::encoding::PackagePolicyMembershipError::MalformedIdentity
    );

    // Every grant shape uses the same schema, including applied providers.
    let mut providers = recovered.selected_providers;
    for grant in [
        PackageReviewProviderGrantSelectorKind::ProviderSlot,
        PackageReviewProviderGrantSelectorKind::PlanName,
        PackageReviewProviderGrantSelectorKind::ProviderApplication(Some("Selected<u64>".into())),
    ] {
        providers.plans[index].grants = vec![grant];
        let mut bytes = providers.canonical_bytes().unwrap();
        assert_eq!(
            PackagePolicySelectedProviders::recover_canonical(&bytes, Default::default()).unwrap(),
            providers
        );
        let header = b"OMEGA-SELECTED-PROVIDER-POLICY\0".len();
        assert_eq!(
            &bytes[header..header + 2],
            &review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION.to_le_bytes()
        );
        bytes[header..header + 2].copy_from_slice(&36u16.to_le_bytes());
        assert!(
            PackagePolicySelectedProviders::recover_canonical(&bytes, Default::default()).is_err()
        );
    }
}

#[test]
fn package_review_recovers_a_native_bindings_caller_chosen_result() {
    use review_evidence::record::{PackagePolicyBaseline, PackageReviewForeignLocator};

    let temporary =
        platform_custody::temporary_directory::TemporaryDirectory::create("native-errno", false)
            .unwrap();
    let root = temporary.path();
    let fixture = fixture_repository::root()
        .join("source-rust/application/tests/fixtures/providers/run/provider_errno_realpath");
    let build_path = root.join("build.omg");
    let build = std::fs::read_to_string(fixture.join("build.omg")).unwrap();
    let grant = "Build::accept_boundary::<|app|::HostErrno::slot>(builder);";
    let build = build.replace(
        "    builder.product",
        &format!("    {grant}\n    builder.product"),
    );
    std::fs::write(&build_path, &build).unwrap();
    let mut main = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    // The private import and this public signature must retain the same checked result.
    main.push_str("\npublic boundary trait PublicErrno { machine slot() -> @i32 reaches none; }\n");
    std::fs::write(root.join("main.omg"), main).unwrap();

    let target = TargetProfile::LinuxX64;
    let reviewed = reviewed_policy(&root.join("build.omg"), target);
    let bytes = reviewed.policy.canonical_bytes().unwrap();
    let policy = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    policy
        .validate_package_membership(|key| key == policy.package, Default::default())
        .unwrap();

    let public = policy
        .public_api
        .traits
        .iter()
        .find(|row| row.identity.path == "main.omg::PublicErrno")
        .unwrap();
    let [slot] = public.requirements.as_slice() else {
        panic!("expected PublicErrno::slot")
    };
    assert_eq!(slot.lifetime_parameter_count, 1);
    assert!(slot.parameters.is_empty());
    assert!(slot.returned_borrow_origins.is_empty());
    let result = slot.return_type.as_ref().unwrap();
    assert_eq!(
        result.canonical,
        r"ref(named(name(compiler-type\(atom\(i32\)\))),region(owner(schema),ordinal(0)))"
    );

    let binding = policy
        .native_bindings
        .iter()
        .find(|row| row.method.requirement.path == "main.omg::HostErrno::slot")
        .unwrap();
    assert!(
        matches!(binding.locator(), Some(PackageReviewForeignLocator::ElfVersioned { object, symbol, version })
        if object == b"libc.so.6" && symbol == b"__errno_location" && version == b"GLIBC_2.2.5")
    );
    let signature = &binding.method.signature;
    assert_eq!(signature.requirement_lifetime_parameter_count, 1);
    assert!(signature.parameters.is_empty());
    assert_eq!(signature.result.as_ref(), Some(result));
    let [calling] = binding.method.calling.as_slice() else {
        panic!("expected one Linux calling application")
    };
    assert_eq!(calling.requirement_lifetime_parameter_count, 1);
    assert_eq!(calling.semantic_result.as_ref(), Some(result));

    let callable = policy
        .callables
        .callables
        .iter()
        .find(|row| row.identity == binding.method.requirement)
        .unwrap();
    assert_eq!(callable.lifetime_parameter_count, 1);
    assert!(callable.parameters.is_empty());
    assert_eq!(callable.return_type.as_ref(), Some(result));

    // PublicErrno declares the same signature but has no binding on this target.
    std::fs::write(
        &build_path,
        build.replace(grant, &grant.replace("HostErrno", "PublicErrno")),
    )
    .unwrap();
    let failure = super::try_reviewed_policy(&build_path, target)
        .err()
        .expect("the unbound requirement must refuse");
    assert!(failure.into_diagnostics().iter().any(|error| {
        error
            .message
            .contains("no unique native binding for its exact declaration and callable")
    }));
}

#[test]
fn selected_provider_preserves_the_domains_of_each_record_field() {
    use review_evidence::record::PackageReviewDataMember;
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "provider-field-domains",
        false,
    )
    .unwrap();
    let root = temporary.path();
    std::fs::write(
        root.join("build.omg"),
        r#"use main.omg as app;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "reading" };
            Build::select_provider::<|app|::Reading, |app|::Provider>(builder, linux_x86_64);
        }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
        public data Ticket [copy] { number: u32; }
        public domain Ticket::Stamped;
        public domain Ticket::Other;
        public data Envelope [copy] { left: Ticket in Stamped; right: Ticket in Other; }
        public data Swapped [copy] { left: Ticket in Other; right: Ticket in Stamped; }
        public boundary trait Reading {
            machine read(first: Envelope, second: Swapped) -> Envelope reaches none;
        }
        public machine run(first: Envelope, second: Swapped) -> Envelope reaches Reading {
            Reading::read(first, second)
        }
        Provider satisfies Reading {
            machine read(first: Envelope, second: Swapped) -> Envelope { first }
        }
    "#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&root.join("build.omg"), &[target]);
    let product = returned
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let policy = product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
        .unwrap()
        .policy;
    let recovered = PackagePolicyBaseline::recover_canonical(
        &policy.canonical_bytes().unwrap(),
        Default::default(),
    )
    .unwrap();
    let method = &recovered.selected_providers.plans[0].methods[0];
    let returned_record = method.signature.result.as_ref().unwrap();
    assert_eq!(
        returned_record,
        &method.signature.parameters[0].type_identity
    );
    assert!(
        method.signature.parameters[0]
            .type_identity
            .canonical
            .contains("Envelope")
    );
    assert!(
        method.signature.parameters[1]
            .type_identity
            .canonical
            .contains("Swapped")
    );
    for (name, left, right) in [
        ("Envelope", "Stamped", "Other"),
        ("Swapped", "Other", "Stamped"),
    ] {
        let record = recovered
            .public_api
            .data
            .iter()
            .find(|row| row.identity.path.ends_with(&format!("::{name}")))
            .unwrap();
        let [
            PackageReviewDataMember::Field(a),
            PackageReviewDataMember::Field(b),
        ] = record.members.as_slice()
        else {
            panic!("expected both fields of {name}");
        };
        assert_eq!(a.name, "left");
        assert_eq!(b.name, "right");
        assert!(a.type_identity.canonical.contains(left), "{a:?}");
        assert!(b.type_identity.canonical.contains(right), "{b:?}");
    }
}
