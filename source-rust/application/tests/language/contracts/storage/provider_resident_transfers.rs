// We verify that a provider's resident extent retains field bits and linear custody claims across reborrows, calls, and saved Psi artifacts, rejecting vacant handbacks or forged claims.

use super::domain_access_field_observations::{assert_resident_lifecycle, resident_project};
use super::program;
use platform_custody::temporary_directory::TemporaryDirectory;
use terminal_psi::{OperationKind, TerminalAccessorKind};

const TRANSFER: &str =
    include_str!("../../../fixtures/layout/run/provider_resident_transfer/main.omg");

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
fn provider_resident_rejects_handback_while_a_field_is_vacant() {
    let restore = concat!(
        "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable reopened.value, recovered);\n",
        "        let displaced: Token = exchange(reopened, Token { id: 43, guard: 303 });",
    );
    assert_eq!(TRANSFER.matches(restore).count(), 1);
    let source = TRANSFER.replace(restore, "let displaced: Token = recovered;");
    let scratch = resident_project(&source);
    let (output, report) = program::observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("an owned value was moved out of borrowed storage")
            && !report.contains("defect of the checker"),
        "{report}"
    );
}

#[test]
fn saved_provider_resident_returns_the_claim_written_before_reborrowing() {
    let consumer = TemporaryDirectory::create("provider-resident-reader", false).unwrap();
    let artifact = consumer.path().join("resident.psi");
    let producer = resident_project(TRANSFER);
    let target = target::TargetProfile::host().target_name();
    let inputs = [
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let (output, report) = program::observations::run(
        &producer,
        &["--emit-psi", artifact.to_str().unwrap(), "--target", target],
        &inputs,
    );
    assert!(output.status.success(), "{report}");
    // A saved artifact cannot choose the receiving host's allocator and exit
    // bindings. This fixture's disposable host installs exactly its reviewed lock.
    let (review, reviewed) = program::observations::run(
        &producer,
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            target,
            "--dangerously-accept-all",
        ],
        &inputs[..inputs.len() - 1],
    );
    assert!(review.status.success(), "{reviewed}");
    let lock = consumer.path().join("host.lock");
    std::fs::copy(producer.path().join("omega.lock"), &lock).unwrap();
    let approval = {
        wire::crypto::blake3::hash(&std::fs::read(&lock).unwrap())
            .to_hex()
            .to_string()
    };
    drop(producer);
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
        .env("OMEGA_HOST_PACKAGE_LOCK", &lock)
        .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", approval)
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
    let observed = consumer.path().join("observed");
    let termination = std::fs::read_to_string(observed.join("termination.tsv"));
    assert!(
        replay.status.success(),
        "{replay:?}, termination {termination:?}"
    );
    assert_eq!(termination.unwrap(), "psi\texit\t0\n");
    for stream in ["stdout", "stderr"] {
        assert!(std::fs::read(observed.join(stream)).unwrap().is_empty());
    }
}

fn assert_transferred_claim(module: &terminal_psi::TerminalModule) {
    use TerminalAccessorKind::{Take, Write};

    let placement = module
        .access
        .access_view_plans
        .iter()
        .find(|plan| plan.placement.layout().offsets.as_deref() == Some(&[24, 0, 16][..]))
        .expect("the received view preserves the permuted Word layout");
    let token = placement
        .fields
        .iter()
        .find(|field| {
            field
                .operations
                .iter()
                .any(|operation| operation.kind == TerminalAccessorKind::Swap)
        })
        .expect("Word::value is the swap-capable field");
    let field_operations: std::collections::BTreeMap<_, _> = token
        .operations
        .iter()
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
                ] => Some((machine.id, *original, *issued, *returned, *restored)),
                _ => None,
            }
        })
        .expect("the extraction machine takes, refills, reborrows, takes and refills its token");

    let (machine_id, original, issued, returned, restored) = extract;
    let take = returned.id;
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

    let mut forged = module.clone();
    let operation = forged
        .machines
        .iter_mut()
        .find(|machine| machine.id == machine_id)
        .unwrap()
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| operation.id == take)
        .unwrap();
    let terminal_psi::OperationResult::Structural(result) = &mut operation.result else {
        panic!("the take returns a token")
    };
    result.claims[0].claim = original.claim;
    let refusal = terminal_semantics::plain_affine::verify_claims_in(&forged, machine_id)
        .expect_err("a saved take cannot substitute the claim from before the refill");
    assert!(
        matches!(
            refusal,
            terminal_semantics::plain_affine::Error::Malformed {
                detail: "operation result claims do not match transported custody",
                site: Some(terminal_semantics::plain_affine::Site::Operation(at)),
            } if at == take
        ),
        "{refusal:?}"
    );
}
