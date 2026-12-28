// We verify that a returned borrow of atomic storage preserves its input
// lifetime, atomic storage identity, and destructor body across independent
// package boundaries.

use super::project;

use terminal_psi::{BoundaryLifetimeDependency, StructuralAccess, StructuralPathSegment};

const BUILD: &str = r#"machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "cells" };
}"#;

const SOURCE: &str = r#"public data Cell { word: AtomicU32; }
public data BorrowedCell<'storage> { cell: @'storage Cell; }

public boundary trait Loan {
    machine lend<'storage>(cell: @'storage Cell) -> BorrowedCell<'storage> reaches none;
}

public CellLoans satisfies Loan {
    machine lend<'storage>(cell: @'storage Cell) -> BorrowedCell<'storage> {
        BorrowedCell { cell: cell }
    }
}"#;

#[test]
fn returned_borrow_keeps_its_input_lifetime_across_atomic_storage() {
    let scratch = project::stage(
        "borrow-of-atomic-storage",
        &[("build.omg", BUILD), ("main.omg", SOURCE)],
    );
    let publish = ["--emit-psi", "cells.psi", "build.omg"];
    let (built, report) = project::status(&project::omega(scratch.path(), &publish));
    assert!(built, "{report}");
    let bytes = std::fs::read(scratch.path().join("cells.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = artifact.semantic_module();
    let [requirement] = module.interfaces.boundary_machines.as_slice() else {
        panic!("one published loan requirement");
    };
    let [group] = requirement.result_lifetimes.as_deref().unwrap() else {
        panic!("the returned field has one declared lifetime");
    };
    assert_eq!(
        group.inputs,
        [BoundaryLifetimeDependency::Referent {
            argument_index: 0,
            access: StructuralAccess::SharedBorrow,
        }]
    );
    let [path] = group.results.as_slice() else {
        panic!("one borrowed result field");
    };
    assert!(matches!(path.as_slice(), [StructuralPathSegment::Field(_)]));

    let [provider] = module.interfaces.provider_candidates.as_slice() else {
        panic!("one independently published loan provider");
    };
    let body = module.machine(provider.candidate).unwrap();
    let [field] = body
        .result
        .structural()
        .unwrap()
        .reference_sources
        .as_slice()
    else {
        panic!("one reference field in the checked result");
    };
    assert_eq!(&field.path, path);
    let [origin] = field.sources.as_slice() else {
        panic!("the returned field has one source");
    };
    let input = origin.parameter().unwrap();
    assert_eq!(input.place, body.structural_parameters[0].place);
    assert_eq!(input.access, StructuralAccess::SharedBorrow);
    assert_eq!(
        input.extent,
        semantic_vocabulary::ReferenceOriginExtent::Projected
    );

    let invalid_case = SOURCE.replace(
        "BorrowedCell { cell: cell }",
        "mutable local: Cell; BorrowedCell { cell: @local }",
    );
    let (built, report) = project::check(
        "invocation-local-atomic-storage",
        &[("build.omg", BUILD), ("main.omg", &invalid_case)],
        &publish,
    );
    assert!(
        !built && report.contains("local storage cannot establish that promise"),
        "{report}"
    );
}

const ATOMIC_USER: &str = r#"use {cells}/main.omg as cells;
machine observe(cell: @|cells|::Cell) -> u32 {
    cell.word.swap(1, ReceivePublish)
}
machine main() reaches |cells|::Loan crashes? Trap {
    mutable first: |cells|::Cell;
    let borrowed: |cells|::BorrowedCell = |cells|::Loan::lend(@first);
    let initial: u32 = observe(borrowed.cell);
    first.word.store(0, Publish);
    let next: u32 = observe(@first);
    transition initial == 0u32 && next == 0u32 { true -> {}, false -> { crash Trap; } }
}
"#;

fn with_cell_provider(
    provider: &str,
    consumer: &str,
    target: &str,
    check: impl FnOnce(&std::path::Path),
) {
    let build =
        std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../tests/fixtures/synchronization/run/independent_wait/application/build.omg",
        ))
        .unwrap()
        .replace("{signals}", "{cells}")
        .replace("::Wait,", "::Loan,")
        .replace("::ObservedWait>", "::CellLoans>")
        .replace("linux_x86_64", target);
    let scratch = project::stage(
        "independent-returned-cell",
        &[
            ("supplier/build.omg", BUILD),
            ("supplier/main.omg", provider),
            ("application/build.omg", &build),
            ("application/main.omg", consumer),
        ],
    );
    let application_directory = scratch.path().join("application");
    check(&application_directory);
}

fn forwarding_cell_provider() -> String {
    SOURCE.replace("BorrowedCell { cell: cell }", "view(cell)")
        + "\nmachine view<'s>(cell: @'s Cell) -> BorrowedCell<'s> { BorrowedCell { cell: cell } }"
}

#[test]
fn returned_cell_and_its_input_share_the_same_atomic_storage() {
    let target = target::TargetProfile::host().target_name();
    let forwarded = forwarding_cell_provider();
    let retake_returned = ATOMIC_USER.replace("observe(@first)", "observe(borrowed.cell)");
    let release_returned = ATOMIC_USER
        .replace("observe(borrowed.cell)", "observe(@first)")
        .replace("first.word.store", "borrowed.cell.word.store");
    let missing_release = ATOMIC_USER.replace("first.word.store(0, Publish);", "");
    let already_held = SOURCE.replace(
        "BorrowedCell { cell: cell }",
        "cell.word.store(1, Publish); BorrowedCell { cell: cell }",
    );
    let choose_input = SOURCE.replace(
        "lend<'storage>(cell: @'storage Cell)",
        "lend<'storage>(cell: @'storage Cell, sibling: @'storage Cell)",
    );
    let choose_sibling = choose_input.replace(
        "BorrowedCell { cell: cell }",
        "BorrowedCell { cell: sibling }",
    );
    let two_inputs = retake_returned
        .replace(
            "    let borrowed:",
            "    mutable sibling: |cells|::Cell;\n    let borrowed:",
        )
        .replace("lend(@first)", "lend(@first, @sibling)");
    let distinct_fields = choose_input
        .replace(
            "cell: @'storage Cell; }",
            "cell: @'storage Cell; other: @'storage Cell; }",
        )
        .replace(
            "BorrowedCell { cell: cell }",
            "BorrowedCell { cell: cell, other: sibling }",
        );
    let shared_fields = distinct_fields.replace("other: sibling", "other: cell");
    let release_first_field = two_inputs
        .replace("observe(borrowed.cell)", "observe(borrowed.other)")
        .replace("first.word.store", "borrowed.cell.word.store");
    let release_sibling =
        release_first_field.replace("borrowed.cell.word.store", "sibling.word.store");
    for (name, provider, consumer, expected) in [
        ("release through input", SOURCE, ATOMIC_USER, None),
        (
            "reacquire through returned field",
            SOURCE,
            retake_returned.as_str(),
            None,
        ),
        (
            "release through returned field",
            SOURCE,
            release_returned.as_str(),
            None,
        ),
        ("forwarded return", forwarded.as_str(), ATOMIC_USER, None),
        (
            "provider returns released input",
            choose_input.as_str(),
            two_inputs.as_str(),
            None,
        ),
        (
            "provider returns held sibling",
            choose_sibling.as_str(),
            two_inputs.as_str(),
            Some("next"),
        ),
        (
            "returned fields name the same lock",
            shared_fields.as_str(),
            release_first_field.as_str(),
            None,
        ),
        (
            "release through a different returned lock",
            distinct_fields.as_str(),
            release_first_field.as_str(),
            Some("next"),
        ),
        (
            "second returned field selects the sibling",
            distinct_fields.as_str(),
            release_sibling.as_str(),
            None,
        ),
        (
            "missing release",
            SOURCE,
            missing_release.as_str(),
            Some("next"),
        ),
        (
            "provider sets held",
            already_held.as_str(),
            ATOMIC_USER,
            Some("initial"),
        ),
    ] {
        // A single exchange distinguishes the selected cell without spinning.
        // Keep the rejection of an unranked wait as a separate obligation.
        let program = if let Some(observation) = expected {
            consumer.replace(
                &format!("{observation} == 0u32"),
                &format!("{observation} == 1u32"),
            )
        } else {
            consumer.to_owned()
        };
        with_cell_provider(provider, &program, target, |application_directory| {
            let (built, report) = project::status(&project::omega(
                application_directory,
                &[
                    "build",
                    "--target",
                    target,
                    "--build-dir",
                    "out",
                    "build.omg",
                ],
            ));
            assert!(built, "{name}: {report}");
            let executable = format!("viewer{}", std::env::consts::EXE_SUFFIX);
            project::assert_native_returns(
                &application_directory.join("out").join(executable),
                name,
            );
            let (ran, report) = project::status(&project::omega(
                application_directory,
                &[
                    "run",
                    "--target",
                    target,
                    "--psi-work-budget",
                    "10000",
                    "build.omg",
                ],
            ));
            assert!(ran, "{name}: {report}");
            if expected.is_some() {
                let retry = consumer.replace(
                    "    cell.word.swap(1, ReceivePublish)",
                    r#"    let previous: u32 = cell.word.swap(1, ReceivePublish);
    transition previous == 1 { true -> observe(cell), false -> done(previous) }
    machine done(value: u32) -> u32 { value }"#,
                );
                project::write(application_directory, &[("main.omg", &retry)]);
                let (built, report) = project::status(&project::omega(
                    application_directory,
                    &["--check", "--target", target, "build.omg"],
                ));
                assert!(
                    !built && report.contains("termination proof"),
                    "{name}: {report}"
                );
            }
        });
    }
}

#[test]
fn psi_runs_the_worker_using_the_returned_cell() {
    for provider in [SOURCE, forwarding_cell_provider().as_str()] {
        with_cell_provider(
            provider,
            ATOMIC_USER,
            "linux_x86_64",
            |application_directory| {
                let (ran, report) = project::status(&project::omega(
                    application_directory,
                    &[
                        "run",
                        "--target",
                        "linux_x86_64",
                        "--psi-work-budget",
                        "10000",
                        "build.omg",
                    ],
                ));
                assert!(ran, "{report}");
            },
        );
    }
}

#[test]
fn returned_guards_publish_their_destructor_and_its_called_body() {
    let source = format!(
        "use {{omega}}/language/core/memory/layout.omg;\nuse {{omega}}/language/core/types/reflect.omg;\n{}",
        SOURCE.replace(
            "BorrowedCell<'storage> { cell:",
            "BorrowedCell<'storage> access |layout|::DroppedBy<|reflect|::callable(unlock)> { cell:",
        )
    );
    let source = format!(
        "{source}\nmachine unlock<'storage>(guard: BorrowedCell<'storage>) {{
            let {{ cell }} = move guard;
            release(cell);
        }}
        machine release(cell: @Cell) {{ cell.word.store(0, Publish); }}"
    );
    let scratch = project::stage(
        "guard-returning-provider",
        &[("build.omg", BUILD), ("main.omg", &source)],
    );
    let (built, report) = project::status(&project::omega(
        scratch.path(),
        &["--emit-psi", "provider.psi", "build.omg"],
    ));
    assert!(built, "{report}");
    let bytes = std::fs::read(scratch.path().join("provider.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = artifact.semantic_module();
    let destructor = module
        .types
        .structural_types
        .iter()
        .find_map(|structural_type| structural_type.nominal_cleanup.as_ref())
        .unwrap();
    let unlock = module.machine(destructor.cleanup_machine.unwrap()).unwrap();
    assert!(unlock.module_invocations().any(|call| {
        module
            .machine(call.inputs.callee)
            .is_some_and(|cleanup_helper| {
                cleanup_helper.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::AtomicAccess {
                            event: terminal_psi::AtomicAccessEvent::Store { .. },
                            ..
                        }
                    )
                })
            })
    }));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn an_independent_native_call_accepts_its_declared_borrow_lifetime() {
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_wait");
    let build = std::fs::read_to_string(fixtures.join("application/build.omg"))
        .unwrap()
        .replace("::Wait,", "::Loan,")
        .replace("::ObservedWait>", "::CellLoans>");
    let package = std::fs::read_to_string(fixtures.join("supplier/build.omg")).unwrap();
    let supplier = r#"public data Cell { word: u32; }
public boundary trait Loan {
    machine read<'storage>(cell: @'storage Cell) -> u32 reaches none;
}
public CellLoans satisfies Loan {
    machine read<'storage>(cell: @'storage Cell) -> u32 { cell.word }
}"#;
    let main_source = r#"use {signals}/main.omg as cells;
machine main() reaches |cells|::Loan {
    let cell: |cells|::Cell = |cells|::Cell { word: 31 };
    let value: u32 = |cells|::Loan::read(@cell);
}"#;
    let scratch = project::stage(
        "named-independent-abi",
        &[
            ("supplier/build.omg", &package),
            ("supplier/main.omg", supplier),
            ("application/build.omg", &build),
            ("application/main.omg", main_source),
        ],
    );
    let root = scratch.path().join("application");
    let (built, report) = project::status(&project::omega(
        &root,
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    ));
    assert!(built, "{report}");
    let components = std::fs::read_to_string(root.join("out/omega-components.tsv")).unwrap();
    assert!(components.contains(".so"), "{components}");
    let ran = std::process::Command::new(root.join("out/viewer"))
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(ran.status.success(), "{ran:?}");
}
