// Exercise the same Omega provider across independent and fused package boundaries.
use super::project;

const BUILD: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/build.omg");
const MAIN: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");
const PACKAGE: &str = include_str!(
    "../../../../../tests/fixtures/synchronization/run/independent_wait/supplier/build.omg"
);

pub(super) fn verify(
    requirement: &str,
    provider: &str,
    implementation: &str,
    body: &str,
    refusal: Option<&str>,
) {
    verify_mode(
        requirement,
        provider,
        implementation,
        body,
        refusal,
        "Independent",
    );
}

pub(super) fn verify_fused(requirement: &str, provider: &str, implementation: &str, body: &str) {
    verify_mode(requirement, provider, implementation, body, None, "Fused");
}

fn verify_mode(
    requirement: &str,
    provider: &str,
    implementation: &str,
    body: &str,
    refusal: Option<&str>,
    mode: &str,
) {
    let build = format!("use {{omega}}/build/dependency.omg;\nuse {{omega}}/language/core/concurrency/wait_wake.omg;\nuse {{signals}}/main.omg as signals;\n{BUILD}").replace(
        "    Build::bind(",
        &format!(r#"    let package: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../supplier" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|wait_wake|::WaitWake>(builder)];
    _ = |dependency|::add(builder, package, @allowed[..]);
    Build::select_provider::<|signals|::{requirement}, |signals|::{provider}>(builder, CompositionMode::{mode});
    Build::bind("#),
    );
    let supplier = format!(
        "use {{omega}}/language/core/concurrency/synchronization.omg;\nuse {{omega}}/language/core/concurrency/wait_wake.omg;\n{implementation}"
    );
    let (signature, rest) = MAIN.split_once("    let outer:").unwrap();
    let (_, entry) = rest.split_once("public machine main()").unwrap();
    let caller = format!(
        "use {{signals}}/main.omg as signals;\n{signature}{body}\n}}\npublic machine main(){entry}"
    )
    .replacen(
        "reaches |wait_wake|::WaitWake",
        &format!("reaches |wait_wake|::WaitWake + |signals|::{requirement}"),
        2,
    );
    let scratch = project::stage(
        "linear-component",
        &[
            ("supplier/build.omg", PACKAGE),
            ("supplier/main.omg", &supplier),
            ("application/build.omg", &build),
            ("application/main.omg", &caller),
        ],
    );
    let root = scratch.path().join("application");
    for arguments in [
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ][..],
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--psi-work-budget",
            "100000",
            "build.omg",
        ][..],
    ] {
        let (ok, report) = project::status(&project::omega(&root, arguments));
        if let Some(reason) = refusal {
            assert!(
                !ok && !report.contains("internal compiler error") && report.contains(reason),
                "{provider} {arguments:?}: {report}"
            );
        } else {
            assert!(ok, "{provider} {arguments:?}: {report}");
        }
    }
    if refusal.is_none() {
        if mode == "Independent" {
            let manifest = std::fs::read_to_string(root.join("out/omega-components.tsv")).unwrap();
            assert!(manifest.contains(".so"), "{manifest}");
        }
        project::assert_native_returns(&root.join("out/omega-program"), provider);
    }
}
