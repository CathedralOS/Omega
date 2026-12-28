// Exercise the same Omega provider across independent and fused package boundaries.
use super::project;

const BUILD: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/build.omg");
const MAIN: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");
const PACKAGE: &str = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "signals" };
    Build::accept_boundary::<|supplier|::UncontendedWaitWake>(builder);
    Build::select_provider::<|synchronization|::AtomicParking, |supplier|::UncontendedWaitWake>(builder, linux_x86_64);
}
"#;

pub(super) fn verify(
    mode: &str,
    requirement: &str,
    provider: &str,
    implementation: &str,
    body: &str,
    refusal: Option<&str>,
) {
    let build = format!("use {{omega}}/build/dependency.omg;\nuse {{omega}}/language/core/concurrency/wait_wake.omg;\nuse {{signals}}/main.omg as signals;\n{BUILD}").replace(
        "    Build::bind(",
        &format!(r#"    let package: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../supplier" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|wait_wake|::WaitWake>(builder)];
    _ = |dependency|::add(builder, package, @allowed[..]);
    Build::select_provider::<|signals|::{requirement}, |signals|::{provider}>(builder, CompositionMode::{mode});
    Build::bind("#),
    );
    let template = MAIN
        .replacen(
            "reaches |wait_wake|::WaitWake",
            &format!("reaches |wait_wake|::WaitWake + |signals|::{requirement}"),
            2,
        )
        .replacen(
            "    blocks? {",
            "    blocks?\n    crashes? Trap\n    crashes? Abort {",
            2,
        );
    let (signature, rest) = template.split_once("    let outer:").unwrap();
    let (_, entry) = rest.split_once("public machine main()").unwrap();
    let caller = format!(
        "use {{signals}}/main.omg as signals;\n{signature}{body}\n}}\npublic machine main(){entry}"
    );
    // Each independently compiled closure must install its own parking
    // provider. Use the same trapping implementation in both products.
    let (caller, parking) = caller.split_once("public UncontendedWaitWake").unwrap();
    let implementation = format!(
        r#"use {{omega}}/language/core/concurrency/synchronization.omg;
use {{omega}}/language/core/concurrency/wait_wake.omg;

{implementation}
public UncontendedWaitWake{parking}"#
    );
    let build = build.replace(
        "|application|::UncontendedWaitWake",
        "|signals|::UncontendedWaitWake",
    );
    let scratch = project::stage(
        "linear-component",
        &[
            ("supplier/build.omg", PACKAGE),
            ("supplier/main.omg", &implementation),
            ("application/build.omg", &build),
            ("application/main.omg", caller),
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
        let (command_succeeded, report) = project::status(&project::omega(&root, arguments));
        if let Some(reason) = refusal {
            assert!(
                !command_succeeded
                    && !report.contains("internal compiler error")
                    && report.contains(reason),
                "{provider} {arguments:?} expected {reason:?}, accepted={command_succeeded}: {report}"
            );
        } else {
            assert!(command_succeeded, "{provider} {arguments:?}: {report}");
            if arguments[0] == "build" {
                if mode == "Independent" {
                    let manifest =
                        std::fs::read_to_string(root.join("out/omega-components.tsv")).unwrap();
                    assert!(manifest.contains(".so"), "{manifest}");
                }
                project::assert_native_returns(&root.join("out/linear_waits"), provider);
            }
        }
    }
}
