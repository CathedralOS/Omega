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
public trait Parent<T, U> { machine get(value: T) -> u32 reaches none crashes none; }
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
    machine + sum(left: Meter, right: Meter) -> u32 reaches none terminates crashes none;
    machine scale(value: Meter) -> u32 reaches none terminates crashes none;
}
public trait Compare {
    machine == same(left: Meter, right: Meter) -> bool reaches none terminates crashes none;
    machine measure(value: Meter) -> u32 reaches none terminates crashes none;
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
    machine value<'call>(cell: @'call Cell) -> u64 reaches none crashes none;
    machine read<'call>(cell: @'call Cell) -> @'call u64 reaches none crashes none;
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
    ) -> u64 reaches none crashes none;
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
    ) -> u64 reaches none crashes none;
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
