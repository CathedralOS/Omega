// Standalone integration test verifying that a provider-returned reference-carrying
// value with a destructor preserves its shared permission and input loan through
// automatic cleanup.

#[path = "../../../support/project.rs"]
mod project;

const SOURCE: &str = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
public data Cell { word: u32; }
public data View<'a> access |layout|::DroppedBy<|reflect|::callable(end)> { cell: @'a Cell; }
machine end<'a>(view: View<'a>) { let { cell } = move view; }

public boundary trait Loan {
    machine lend<'a>(cell: @'a Cell) -> View<'a> reaches none;
}

machine work(first: @Cell, second: @Cell) reaches Loan {
    let outer: View = Loan::lend(first);
    let inner: View = Loan::lend(second);
    let kept: View = move outer;
}"#;

#[test]
fn automatic_cleanup_observes_its_provider_permission_and_retains_its_input_loan() {
    let build = r#"machine build(build: @mutable BuildPlan) {
        build.product = BuildProduct::Package { name: "cells" };
    }"#;
    let scratch = project::stage(
        "provider-result-cleanup",
        &[("main.omg", SOURCE), ("build.omg", build)],
    );
    let (command_succeeded, report) = project::status(&project::omega(
        scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "work",
            "--output",
            "result.psi",
            "build.omg",
        ],
    ));
    assert!(command_succeeded, "{report}");
    let bytes = std::fs::read(scratch.path().join("result.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = artifact.semantic_module();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("missing checked entry");
    };
    let body = module.machine(entry).unwrap();
    assert_eq!(body.boundary_invocations().count(), 2);
    let cleanups = body
        .module_invocations()
        .filter(|call| {
            matches!(
                call.site,
                semantic_vocabulary::InvocationSite::Cleanup { .. }
            )
        })
        .count();
    assert_eq!(cleanups, 2);

    let invalid_source = SOURCE
        .replace("first: @Cell", "first: @mutable Cell")
        .replace("let inner: View = Loan::lend(second);", "first.word = 7;");
    // Named locals with nominal cleanup (`dropped by end`) stay live until scope
    // exit (#23845), so mutating `first` is refused until `outer` is explicitly moved/ended.
    let explicitly_ended = invalid_source.replace(
        "first.word = 7;\n    let kept: View = move outer;",
        "end(move outer);\n    first.word = 7;",
    );
    for (program, expected) in [
        (invalid_source.clone(), false),
        (
            invalid_source.replace("let kept: View = move outer;", ""),
            false,
        ),
        (explicitly_ended, true),
    ] {
        let (command_succeeded, report) = project::check(
            "provider-cleanup-input-debt",
            &[("main.omg", &program), ("build.omg", build)],
            &["--check", "main.omg"],
        );
        assert_eq!(command_succeeded, expected, "{report}");
        if !expected {
            assert!(
                report.contains("storage is changed while a conflicting reference remains live"),
                "{report}"
            );
        }
    }
}
