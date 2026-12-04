//! Compare direct and inherited public evidence in an ordinary package review.
use super::reviewed_policy;
use review_evidence::record::PackagePolicyBaseline;
use target::TargetProfile;

#[test]
fn inherited_conformance_retains_its_applied_parent() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-inherited-conformance",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "inherited" }; }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public data Wrapped<T> { value: T; }
public trait Parent<T, U> { machine get(value: T) -> u32 reaches none; }
public trait Middle<X, Y> : Parent<Y, X> {}
public trait Child<A, B> : Middle<A, B> {}
public Reader satisfies Child<Wrapped<u32>, u16> { machine get(value: u16) -> u32 { 17u32 } }
public Direct satisfies Parent<u16, Wrapped<u32>> { machine get(value: u16) -> u32 { 17u32 } }
"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let review = reviewed_policy(&root.join("build.omg"), target);
    let bytes = review.policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let conformance = |name: &str| {
        &saved
            .public_api
            .conformances
            .iter()
            .find(|c| c.identity.path == format!("main.omg::{name}"))
            .unwrap()
            .interface
    };
    let inherited = conformance("Reader");
    let direct = conformance("Direct");
    assert_eq!(inherited.arguments.len(), 2);
    assert_ne!(inherited.arguments[0], inherited.arguments[1]);
    assert_eq!(
        direct.arguments,
        [
            inherited.arguments[1].clone(),
            inherited.arguments[0].clone()
        ]
    );
    let [parent] = direct.requirements.as_slice() else {
        panic!("expected the one checked Parent::get requirement");
    };
    assert_eq!(parent.declaring_trait, direct.trait_identity);
    assert_eq!(parent.declaring_trait_arguments, direct.arguments);
    assert_eq!(inherited.requirements, direct.requirements);
}

#[test]
fn public_trait_requirements_retain_their_declared_operator_spellings() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-trait-operator-spelling",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "arithmetic" };
    Build::select_provider::<|app|::Ops, |app|::Choice>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public data Meter [copy] { raw: u32; }
public boundary trait Ops {
    machine + sum(left: Meter, right: Meter) -> u32 reaches none;
    machine scale(value: Meter) -> u32 reaches none;
}
public trait Compare {
    machine == same(left: Meter, right: Meter) -> bool reaches none;
    machine measure(value: Meter) -> u32 reaches none;
}
machine add(left: Meter, right: Meter) -> u32 satisfies Ops::sum { left.raw +% right.raw }
machine double(value: Meter) -> u32 satisfies Ops::scale { value.raw +% value.raw }
Choice satisfies Ops {
    Ops::sum = add;
    Ops::scale = double;
}
public machine combine(left: Meter, right: Meter) -> u32 reaches Ops {
    Ops::sum(left, right) +% Ops::scale(left)
}
"#,
    )
    .unwrap();
    let policy = reviewed_policy(&build, TargetProfile::LinuxX64).policy;
    let bytes = policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let [plan] = saved.selected_providers.plans.as_slice() else {
        panic!("expected one selected provider plan")
    };
    let requirement_named = |path: &str| {
        saved
            .public_api
            .traits
            .iter()
            .flat_map(|row| &row.requirements)
            .find(|row| row.identity.path == path)
            .unwrap()
    };
    let check_boundary = |path: &str, expected: Option<language_core::OperatorSpelling>| {
        let requirement = requirement_named(path);
        let method = plan
            .methods
            .iter()
            .find(|row| row.requirement == requirement.identity)
            .unwrap();
        let callable = saved
            .callables
            .callables
            .iter()
            .find(|row| row.identity == requirement.identity)
            .unwrap();
        assert_eq!(requirement.spelling, expected);
        assert_eq!(callable.spelling, expected);
        assert_eq!(callable.parameters, requirement.parameters);
        assert_eq!(method.signature.parameters, requirement.parameters);
    };
    check_boundary(
        "main.omg::Ops::sum",
        Some(language_core::OperatorSpelling::Add),
    );
    check_boundary("main.omg::Ops::scale", None);
    assert_eq!(
        requirement_named("main.omg::Compare::same").spelling,
        Some(language_core::OperatorSpelling::Equal)
    );
    assert_eq!(
        requirement_named("main.omg::Compare::measure").spelling,
        None
    );
}

#[test]
fn generic_boundary_requirement_retains_method_lifetimes_in_review() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-generic-boundary-method-lifetimes",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "generic_boundary_lifetimes" };
    Build::select_provider::<|main|::Probe<u64>, |main|::Reader>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public data Cell { value: u64; }
public boundary trait Probe<Role> {
    machine value<'call>(cell: @'call Cell) -> u64 reaches none;
    machine read<'call>(cell: @'call Cell) -> @'call u64 reaches none;
}
public Reader satisfies Probe<u64> {
    machine value<'call>(cell: @'call Cell) -> u64 { cell.value }
    machine read<'call>(cell: @'call Cell) -> @'call u64 { @cell.value }
}
public machine observe(cell: @Cell) -> u64 reaches Probe<u64> {
    let direct: u64 = Probe::<u64>::value(cell);
    let borrowed: @u64 = Probe::<u64>::read(cell);
    direct +% $borrowed
}
"#,
    )
    .unwrap();
    let policy = reviewed_policy(&build, TargetProfile::LinuxX64).policy;
    let bytes = policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let [plan] = saved.selected_providers.plans.as_slice() else {
        panic!("expected one selected provider plan")
    };
    assert_eq!(plan.methods.len(), 2);
    for name in ["value", "read"] {
        let method = plan
            .methods
            .iter()
            .find(|row| row.requirement.path == format!("main.omg::Probe::{name}"))
            .unwrap();
        assert_eq!(method.signature.requirement_lifetime_parameter_count, 1);
    }
}

#[test]
fn boundary_reference_outputs_through_public_data_pass_review() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-boundary-reference-outputs-public",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "ref_output_public" };
    Build::select_provider::<|main|::LoadedImageAccess, |main|::FirmwareAdapter>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public data Table { tag: u64; }
public data LoadedImage { base: u64; }
public data LoadedImageOutput<'firmware> {
    image: @'firmware LoadedImage;
}
public boundary trait LoadedImageAccess {
    machine discover<'firmware>(
        services: @'firmware Table,
        output: @mutable LoadedImageOutput<'firmware>
    ) -> u64 reaches none;
}
public FirmwareAdapter satisfies LoadedImageAccess {
    machine discover<'firmware>(
        services: @'firmware Table,
        output: @mutable LoadedImageOutput<'firmware>
    ) -> u64 {
        services.tag
    }
}
"#,
    )
    .unwrap();
    let policy = reviewed_policy(&build, TargetProfile::LinuxX64).policy;
    let bytes = policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let [plan] = saved.selected_providers.plans.as_slice() else {
        panic!("expected one selected provider plan")
    };
    let [method] = plan.methods.as_slice() else {
        panic!("expected one reviewed discover method")
    };
    assert_eq!(
        method.requirement.path,
        "main.omg::LoadedImageAccess::discover"
    );
    assert!(method.signature.requirement_lifetime_parameter_count >= 1);
    assert!(
        saved
            .public_api
            .data
            .iter()
            .any(|row| row.identity.path == "main.omg::LoadedImageOutput"
                && row.lifetime_parameter_count == 1)
    );
}

#[test]
fn boundary_reference_outputs_through_private_data_fail_review() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-boundary-reference-outputs-private",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "ref_output_private" };
    Build::select_provider::<|main|::LoadedImageAccess, |main|::FirmwareAdapter>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public data Table { tag: u64; }
public data LoadedImage { base: u64; }
data PrivateOutput<'firmware> {
    image: @'firmware LoadedImage;
}
public boundary trait LoadedImageAccess {
    machine discover<'firmware>(
        services: @'firmware Table,
        output: @mutable PrivateOutput<'firmware>
    ) -> u64 reaches none;
}
public FirmwareAdapter satisfies LoadedImageAccess {
    machine discover<'firmware>(
        services: @'firmware Table,
        output: @mutable PrivateOutput<'firmware>
    ) -> u64 {
        services.tag
    }
}
"#,
    )
    .unwrap();
    let failure = super::try_reviewed_policy(&build, TargetProfile::LinuxX64)
        .err()
        .expect("private output carrier in public boundary must not pass review");
    let rendered = format!("{failure:?}");
    assert!(
        rendered.contains("boundary.reference_outputs") || rendered.contains("private"),
        "expected refusal naming unretained reference output or private exposure, got: {rendered}"
    );
}

#[test]
fn trait_requirement_contract_binders_recover_in_the_declared_static_telescope() {
    use review_evidence::record::{
        PackagePolicyTypeParameterKind, PackageReviewContractExpression, PackageReviewContractFact,
    };
    let fixture = super::fixture_repository::root().join(
        "source-rust/subsystems/compiler/tests/fixtures/facts/pass/static_callback_reach_boundary_schema/build.omg",
    );
    let policy = reviewed_policy(&fixture, TargetProfile::LinuxX64).policy;
    let bytes = policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let contract = saved
        .public_api
        .traits
        .iter()
        .find(|shape| shape.identity.path == "main.omg::StepContract")
        .expect("public StepContract");
    assert!(contract.type_parameters.is_empty());
    let [step] = contract.requirements.as_slice() else {
        panic!("one StepContract requirement");
    };
    assert_eq!(step.type_parameters.len(), 1);
    assert!(
        matches!(
            &step.type_parameters[0].kind,
            PackagePolicyTypeParameterKind::Const(ty) if *ty == step.parameters[0].type_identity
        ),
        "expected const Count: u64 matching parameter carrier {:?}, got {:?}",
        step.parameters[0].type_identity,
        step.type_parameters[0].kind
    );
    assert!(!step.contracts.is_empty());
    fn mentions_generic_binder(expr: &PackageReviewContractExpression, ordinal: u32) -> bool {
        match expr {
            PackageReviewContractExpression::GenericBinder(found) => *found == ordinal,
            PackageReviewContractExpression::Binary { left, right, .. } => {
                mentions_generic_binder(left, ordinal) || mentions_generic_binder(right, ordinal)
            }
            PackageReviewContractExpression::Unary { operand, .. } => {
                mentions_generic_binder(operand, ordinal)
            }
            PackageReviewContractExpression::Cast { value, .. } => {
                mentions_generic_binder(value, ordinal)
            }
            _ => false,
        }
    }
    assert!(
        step.contracts.iter().any(|clause| match &clause.fact {
            PackageReviewContractFact::Expression(expr) => mentions_generic_binder(expr, 0),
            _ => false,
        }),
        "expected StepContract::step contract to recover authored Count binder (GenericBinder(0)), got: {:?}",
        step.contracts
    );
}

#[test]
fn static_callback_const_binder_rejects_wrong_carrier_and_reach_violation() {
    let fixture_dir = super::fixture_repository::root().join(
        "source-rust/subsystems/compiler/tests/fixtures/facts/pass/static_callback_reach_boundary_schema",
    );
    let base_main = std::fs::read_to_string(fixture_dir.join("main.omg")).unwrap();
    let base_build = std::fs::read_to_string(fixture_dir.join("build.omg")).unwrap();

    // Negative twin 1: wrong const parameter carrier (u32 instead of u64) on a
    // nominal callback must reject.
    let wrong_carrier = base_main.replace(
        "machine quiet<const Count: u64>(value: u64) -> u64",
        "machine quiet<const Count: u32>(value: u64) -> u64",
    );
    assert_ne!(wrong_carrier, base_main);
    let temp1 = platform_custody::temporary_directory::TemporaryDirectory::create(
        "static-callback-wrong-carrier",
        false,
    )
    .unwrap();
    std::fs::write(temp1.path().join("main.omg"), &wrong_carrier).unwrap();
    std::fs::write(temp1.path().join("build.omg"), &base_build).unwrap();
    assert!(
        super::try_reviewed_policy(&temp1.path().join("build.omg"), TargetProfile::LinuxX64)
            .is_err(),
        "callback with mismatched const parameter carrier must be rejected"
    );

    // Negative twin 2: calling the Console-reaching callback inside `pure_observer`
    // (`reaches none`) must reject.
    let reach_violation = base_main.replace(
        "{ ordinary::<quiet, unused>(37) }",
        "{ ordinary::<boundary_step, unused>(37) }",
    );
    assert_ne!(reach_violation, base_main);
    let temp2 = platform_custody::temporary_directory::TemporaryDirectory::create(
        "static-callback-reach-violation",
        false,
    )
    .unwrap();
    std::fs::write(temp2.path().join("main.omg"), &reach_violation).unwrap();
    std::fs::write(temp2.path().join("build.omg"), &base_build).unwrap();
    assert!(
        super::try_reviewed_policy(&temp2.path().join("build.omg"), TargetProfile::LinuxX64)
            .is_err(),
        "calling Console-reaching callback from `reaches none` observer must be rejected"
    );
}

#[test]
fn boundary_result_lifetimes_through_retained_borrow_carrying_record_review() {
    let make_case = |label: &str, holder_visibility: &str, trait_visibility: &str| {
        let temporary =
            platform_custody::temporary_directory::TemporaryDirectory::create(label, false)
                .unwrap();
        let root = temporary.path();
        let build = root.join("build.omg");
        std::fs::write(
            &build,
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    Build::select_provider::<|app|::SelectedApply, |app|::LinuxX8664Apply>(builder, linux_x86_64);
    builder.product = BuildProduct::Application { name: "invocation_lifetime_review" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
        )
        .unwrap();
        std::fs::write(
            root.join("main.omg"),
            format!(
                r#"
{holder_visibility}data Holder<'held> [copy] {{ reference: @'held u64; }}
machine pick<'call, Context [copy]>(context: Context, item: @'call u64) -> @'call u64 {{ item }}
{trait_visibility}data ContextItemApply<Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'fresh u64 reaches none;
{trait_visibility}boundary trait SelectedApply {{
    machine apply<'item, Context [copy], const Selected: ContextItemApply<Context>>(context: Context, item: @'item u64) -> @'item u64
        reaches none;
}}
{trait_visibility}LinuxX8664Apply satisfies SelectedApply {{
    machine apply<'borrow, Environment [copy], const Callback: ContextItemApply<Environment>>(environment: Environment, value: @'borrow u64) -> @'borrow u64
        reaches none
    {{ Callback(environment, value) }}
}}
machine relay<'call>(context: Holder<'call>, item: @'call u64) -> @'call u64 {{
    SelectedApply::apply::<Holder<'call>, pick<Holder<'call>>>(context, item)
}}
machine main() {{
    let left: u64 = 17;
    let right: u64 = 42;
    let context: Holder = Holder {{ reference: @left }};
    let _result: @u64 = relay(context, @right);
}}
"#
            ),
        )
        .unwrap();
        (temporary, build)
    };

    // Positive: private boundary with same-package borrow-carrying record passes review
    // and encodes into a canonical package policy lock without leaking caller lifetimes.
    let (_temp_private, build_private) = make_case("review-result-lifetimes-private-ok", "", "");
    let reviewed = super::try_reviewed_policy(&build_private, TargetProfile::LinuxX64)
        .expect("same-package borrow-carrying record on closed private boundary requirement should pass review");
    let encoded = reviewed
        .policy
        .canonical_bytes()
        .expect("private closed boundary policy should encode cleanly");
    let recovered = review_evidence::record::PackagePolicyBaseline::recover_canonical(
        &encoded,
        review_evidence::encoding::PackagePolicyRecoveryLimits::default(),
    )
    .expect("private closed boundary policy should decode cleanly");
    assert_eq!(
        recovered
            .canonical_bytes()
            .expect("recovered private policy should re-encode cleanly"),
        encoded
    );

    // Positive: public boundary with public borrow-carrying record passes review
    // and encodes into a canonical package policy lock.
    let (_temp_public, build_public) =
        make_case("review-result-lifetimes-public-ok", "public ", "public ");
    let reviewed = super::try_reviewed_policy(&build_public, TargetProfile::LinuxX64)
        .expect("public borrow-carrying record on public boundary requirement should pass review");
    let encoded = reviewed
        .policy
        .canonical_bytes()
        .expect("public closed boundary policy should encode cleanly");
    let recovered = review_evidence::record::PackagePolicyBaseline::recover_canonical(
        &encoded,
        review_evidence::encoding::PackagePolicyRecoveryLimits::default(),
    )
    .expect("public closed boundary policy should decode cleanly");
    assert_eq!(
        recovered
            .canonical_bytes()
            .expect("recovered public policy should re-encode cleanly"),
        encoded
    );

    // Negative: private borrow-carrying record on public boundary must be refused.
    let (_temp_leak, build_leak) = make_case("review-result-lifetimes-private-leak", "", "public ");
    assert!(
        super::try_reviewed_policy(&build_leak, TargetProfile::LinuxX64).is_err(),
        "private borrow-carrying record in public boundary requirement must not pass review"
    );
}

#[test]
fn public_trait_review_keeps_default_and_template_result_requirements() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-default-requirement",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "defaults" }; }"#,
    )
    .unwrap();
    // `Forward::forward` has a default body; `Read::read` returns its trait's
    // type parameter, so its lifetime frontier is template-dependent. Neither
    // has a place parameter for a returned borrow to name.
    std::fs::write(
        root.join("main.omg"),
        r#"
public trait Forward<Value> {
    machine forward(value: Value) -> Value { value }
}
public trait Read<Value> {
    machine read(value: Value) -> Value;
}
public Selected satisfies Forward<u64> {}
public Reader satisfies Read<u32> { machine read(value: u32) -> u32 { value } }
"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let review = reviewed_policy(&root.join("build.omg"), target);
    let bytes = review.policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let requirement = |path: &str| {
        saved
            .public_api
            .traits
            .iter()
            .flat_map(|row| &row.requirements)
            .find(|row| row.identity.path == format!("main.omg::{path}"))
            .unwrap()
    };
    let forward = requirement("Forward::forward");
    assert!(forward.has_default_realization);
    assert!(forward.returned_borrow_origins.is_empty());
    let read = requirement("Read::read");
    assert!(!read.has_default_realization);
    assert!(read.returned_borrow_origins.is_empty());
}

#[test]
fn public_trait_review_keeps_a_type_parameter_result_beside_a_place_parameter() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-type-parameter-result",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "lasts" }; }"#,
    )
    .unwrap();
    // `last` reads through a borrowed place but returns its own type
    // parameter. The place's region is elided, so no type argument can name
    // it and the result borrows nothing from `bytes`.
    std::fs::write(
        root.join("main.omg"),
        r#"
public trait Last {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0;
}
public Selected satisfies Last {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0 { bytes[Count - 1] }
}
"#,
    )
    .unwrap();
    let review = reviewed_policy(&root.join("build.omg"), TargetProfile::LinuxX64);
    let bytes = review.policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let last = saved
        .public_api
        .traits
        .iter()
        .flat_map(|row| &row.requirements)
        .find(|row| row.identity.path == "main.omg::Last::last")
        .unwrap();
    assert!(last.returned_borrow_origins.is_empty());
}

#[test]
fn boundary_review_reads_references_stored_in_a_borrowed_array() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-array-of-references",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "picks" }; }"#,
    )
    .unwrap();
    // `last` closes at `T = @'a Ticket`, so its formal is a borrowed array
    // whose every element stores a reference. The review walks the element
    // family to the lifetime the result returns.
    std::fs::write(
        root.join("main.omg"),
        r#"
boundary trait Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T reaches none requires Count > 0;
}
SelectedBytes satisfies Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0 { bytes[Count - 1] }
}
public data Ticket [copy] { number: u64; }
public machine pick<'a>(first: @'a Ticket, second: @'a Ticket) -> @'a Ticket {
    let values: [@'a Ticket; 2] = [first, second];
    let selected: @'a Ticket = Bytes::last::<2u64, @'a Ticket>(@values);
    selected
}
"#,
    )
    .unwrap();
    let review = reviewed_policy(&root.join("build.omg"), TargetProfile::LinuxX64);
    assert!(review.policy.canonical_bytes().is_ok());
}

/// A result reference carries its own access, and the reviewed referent
/// declaration carries the domain of its storage field.
#[test]
fn public_boundary_reference_results_keep_their_access_and_projected_field_domain() {
    use review_evidence::record::PackageReviewDataMember;

    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "returned-cell-domain-review",
        false,
    )
    .unwrap();
    let root = project.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "cells" };
        Build::select_provider::<|app|::Probe, |app|::Selected>(builder, linux_x86_64);
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }"#,
    )
    .unwrap();
    let source = r#"
use {omega}/language/core/byte_observation/byte_observation.omg;
public domain [u8; 4]::Clean requires |byte_observation|::ascii_only(@self[..]);
public data Cell [copy] { storage: [u8; 4] in Clean; }
public boundary trait Probe {
    machine get(cell: @mutable Cell) -> @mutable Cell reaches none;
    machine read(cell: @Cell) -> @Cell reaches none;
}
public Selected satisfies Probe {
    machine get(cell: @mutable Cell) -> @mutable Cell reaches none { cell }
    machine read(cell: @Cell) -> @Cell reaches none { cell }
}
machine main() {
    let mutable cell: Cell = Cell { storage: [0u8, 0u8, 0u8, 0u8] as +Clean };
    let chosen: @mutable Cell = Probe::get(@mutable cell);
    let observed: @Cell = Probe::read(chosen);
}
"#;
    let read = |source: &str| {
        std::fs::write(root.join("main.omg"), source).unwrap();
        let current = reviewed_policy(&build, TargetProfile::LinuxX64);
        PackagePolicyBaseline::recover_canonical(
            &current.policy.canonical_bytes().unwrap(),
            Default::default(),
        )
        .unwrap()
    };
    let qualified = read(source);
    let method = |name: &str| {
        qualified
            .public_api
            .traits
            .iter()
            .flat_map(|row| &row.requirements)
            .find(|row| row.identity.path == format!("main.omg::Probe::{name}"))
            .unwrap()
            .return_type
            .as_ref()
            .unwrap()
    };
    assert_ne!(method("get"), method("read"));
    let field_type = |policy: &PackagePolicyBaseline| {
        let cell = policy
            .public_api
            .data
            .iter()
            .find(|row| row.identity.path == "main.omg::Cell")
            .unwrap();
        let [PackageReviewDataMember::Field(field)] = cell.members.as_slice() else {
            panic!("expected Cell.storage")
        };
        assert_eq!(field.name, "storage");
        field.type_identity.clone()
    };
    let unqualified = read(
        &source
            .replace("[u8; 4] in Clean", "[u8; 4]")
            .replace(" as +Clean", ""),
    );
    assert_ne!(field_type(&qualified), field_type(&unqualified));
}
