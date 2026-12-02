//! A provider's resident extent retains both the bits and the linear claims of
//! its field through a fresh view, a machine call and extraction of the Word.
use super::domain_access_field_observations::{assert_resident_lifecycle, resident_project};
use super::program;
use platform_custody::temporary_directory::TemporaryDirectory;
use terminal_psi::{OperationKind, TerminalAccessorKind};

const TRANSFER: &str = include_str!("../fixtures/layout/run/provider_resident_transfer/main.omg");

#[test]
fn provider_resident_preserves_displaced_and_installed_linear_tokens() {
    assert_resident_lifecycle(TRANSFER);
}

#[test]
fn provider_resident_rejects_a_second_take_before_refill() {
    let first = "let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.value);";
    assert_eq!(TRANSFER.matches(first).count(), 1);
    let duplicate = first.replace("let original:", "let duplicate:");
    let source = TRANSFER.replace(
        first,
        &format!("{first}\n        {duplicate}\n        retire_token(duplicate);"),
    );
    let scratch = resident_project(&source);
    let (output, report) = program::observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("owned storage is used after its value was transferred or consumed")
            && !report.contains("defect of the checker"),
        "{report}"
    );
}

#[test]
fn saved_provider_resident_returns_the_claim_written_before_reborrowing() {
    let consumer = TemporaryDirectory::create("provider-resident-reader", false).unwrap();
    let artifact = consumer.path().join("resident.psi");
    let (output, report) = program::observations::run(
        &resident_project(TRANSFER),
        &["--emit-psi", artifact.to_str().unwrap()],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
    let manifest = report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap();
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(&artifact).unwrap())
            .expect("saved resident program can be received");
    assert_eq!(saved.manifest().identity().to_string(), manifest);
    assert_transferred_claim(saved.semantic_module());

    // The source project and its producer have both gone away.
    let replay = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(consumer.path())
        .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent"))
        .args([
            "run",
            "--trusted-artifact",
            manifest,
            "--outputs",
            "observed",
            "resident.psi",
        ])
        .output()
        .unwrap();
    assert!(replay.status.success(), "{replay:?}");
    let observed = consumer.path().join("observed");
    assert_eq!(
        std::fs::read(observed.join("termination.tsv")).unwrap(),
        b"psi\texit\t0\n"
    );
    for stream in ["stdout", "stderr"] {
        assert!(std::fs::read(observed.join(stream)).unwrap().is_empty());
    }
}

fn assert_transferred_claim(module: &terminal_psi::TerminalModule) {
    use TerminalAccessorKind::{Take, Write};

    let field_operations: std::collections::BTreeMap<_, _> = module
        .access
        .access_view_plans
        .iter()
        .flat_map(|plan| &plan.fields)
        .flat_map(|field| &field.operations)
        .map(|operation| (operation.boundary, operation.kind))
        .collect();
    // Match the actual static transfers within a single activation. Claim
    // numbers in a different machine belong to that machine's own catalogue.
    let extract = module
        .machines
        .iter()
        .find_map(|machine| {
            let calls: Vec<_> = machine
                .operations()
                .filter_map(|operation| {
                    let OperationKind::BoundaryCall {
                        boundary,
                        completion_receipts,
                        ..
                    } = &operation.kind
                    else {
                        return None;
                    };
                    Some((
                        *field_operations.get(boundary)?,
                        operation,
                        completion_receipts,
                    ))
                })
                .collect();
            match calls.as_slice() {
                [
                    (Take, original, _),
                    (Write, _, issued),
                    (Take, returned, _),
                    (Write, _, restored),
                ] => Some((*original, *issued, *returned, *restored)),
                _ => None,
            }
        })
        .expect("the extraction machine takes, refills, reborrows, takes and refills its token");

    let (original, issued, returned, restored) = extract;
    let [original] = original.result.structural().unwrap().claims.as_slice() else {
        panic!("one original token")
    };
    let [issued] = issued.as_slice() else {
        panic!("one replacement token")
    };
    let [returned] = returned.result.structural().unwrap().claims.as_slice() else {
        panic!("one returned token")
    };
    let [restored] = restored.as_slice() else {
        panic!("one restored token")
    };
    assert_ne!(original.claim, issued.claim);
    assert_eq!(issued.argument_index, 1);
    assert!(issued.path.is_empty() && returned.path.is_empty());
    assert_eq!(returned.claim, issued.claim);
    assert_eq!(restored, issued);
}
