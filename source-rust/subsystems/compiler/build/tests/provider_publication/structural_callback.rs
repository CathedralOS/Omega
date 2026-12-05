use super::reviewed_policy;
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicyMachineParameterContract, PackagePolicyTypeParameterKind,
    PackageReviewSynchronousInvocation,
};
use target::TargetProfile;

#[test]
fn callback_reach_includes_applied_parents_and_invocation_keeps_only_the_entry() {
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/structural_callback/pass/applied_service/build.omg");
    let reviewed = reviewed_policy(&fixture, TargetProfile::LinuxX64);
    let bytes = reviewed.policy.canonical_bytes().unwrap();
    let saved = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    let callable = |path| {
        saved
            .callables
            .callables
            .iter()
            .find(|callable| callable.identity.path == path)
            .unwrap()
    };
    let [step] = callable("main.omg::apply").type_parameters.as_slice() else {
        panic!("apply has one static callback");
    };
    let PackagePolicyTypeParameterKind::Machine(PackagePolicyMachineParameterContract::Structural(
        signature,
    )) = &step.kind
    else {
        panic!("Step has a structural machine signature");
    };

    let reach = signature
        .service_reach
        .as_deref()
        .expect("explicit service ceiling");
    let child = callable("main.omg::child")
        .declared_service_reach
        .as_deref()
        .unwrap();
    let [parent] = callable("main.omg::parent")
        .declared_service_reach
        .as_deref()
        .unwrap()
    else {
        panic!("parent reaches only Parent<0u64>");
    };
    assert_eq!(reach, child);
    assert_eq!(reach.len(), 2);
    assert!(reach.contains(parent));
    let entry = reach
        .iter()
        .find(|service| service.path() == "main.omg::Child")
        .unwrap();
    assert!(entry.application.is_some());
    assert!(parent.application.is_some());
    assert_eq!(
        signature.synchronous_invocations,
        [PackageReviewSynchronousInvocation::Service(entry.clone())]
    );
}
