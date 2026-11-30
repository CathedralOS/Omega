//! The provider supplies an established resident. The stored operation accepts
//! the complete owner by value and returns it in a new closed package.
#[path = "support/program.rs"]
mod program;
mod support;

const SOURCE: &str = include_str!("fixtures/callables/run/some_owned_job/main.omg");

fn saved_complete(source: &str, expected_sites: usize) -> terminal_psi::TerminalModule {
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "owning-package-receipt",
        false,
    )
    .unwrap();
    let file = scratch.path().join("complete.psi");
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            "complete",
            "--output",
            file.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=complete"), "{report}");
    let bytes = std::fs::read(file).unwrap();
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("admit the saved selected machine with its live claims");
    assert_eq!(bytes, saved.to_bytes());
    let module = saved.closed_module().module();
    assert_eq!(module.execution.packages.sites.len(), expected_sites);
    module.clone()
}

fn refused(module: &terminal_psi::TerminalModule) -> bool {
    terminal_codec::encode_module(module)
        .and_then(|bytes| terminal_codec::ClosedTerminalModule::from_semantic_bytes(&bytes))
        .is_err()
}

#[test]
fn a_stored_operation_consumes_an_owner_and_repackages_its_custody() {
    let module = saved_complete(SOURCE, 5);
    let mut lost_claims = module.clone();
    for contract in &mut lost_claims.execution.callables.contracts {
        contract.entry_claim_paths.clear();
    }
    assert!(
        refused(&lost_claims),
        "the stored machine must accept its owned .storage claim"
    );
    let mut lost_domains = module;
    let sites = &lost_domains.execution.packages.sites;
    let mut removed = false;
    for machine in &mut lost_domains.machines {
        for op in machine
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
        {
            if matches!(
                op.kind,
                terminal_psi::OperationKind::MoveStructuralValue { .. }
            ) && sites.iter().any(|site| {
                site.machine == machine.id
                    && site.operation == op.id
                    && matches!(
                        site.event,
                        terminal_psi::TerminalPackageEvent::Project { .. }
                    )
            }) && let terminal_psi::OperationResult::Structural(result) = &mut op.result
            {
                removed |= !result.projected_qualifications.is_empty();
                result.projected_qualifications.clear();
            }
        }
    }
    assert!(removed);
    assert!(
        refused(&lost_domains),
        "the opened owner must retain its resident domain"
    );
}

#[test]
fn a_stored_callback_returns_its_owner_to_another_callback_of_the_same_package() {
    let source = include_str!("fixtures/callables/run/some_owned_job/returned_owner.omg");
    let module = saved_complete(source, 7);
    let mut checked = 0;
    for operation in module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
    {
        if let terminal_psi::OperationKind::CallMachine { contract, .. } = operation.kind {
            let mut missing_returned_custody = module.clone();
            let advertised = missing_returned_custody
                .execution
                .callables
                .contracts
                .iter_mut()
                .find(|row| row.id == contract)
                .unwrap();
            assert!(!advertised.result_claim_paths.is_empty());
            advertised.result_claim_paths.clear();
            assert!(
                refused(&missing_returned_custody),
                "the callable must return its advertised custody"
            );
            checked += 1;
        }
    }
    assert_eq!(
        checked, 2,
        "both the returned owner and receipt carry storage"
    );
}

#[test]
fn the_copying_operation_refuses_an_owning_package() {
    let command = ["psi", "inspect", "--machine", "collect"];
    let (output, report) = program::invoke(SOURCE, &command);
    assert!(output.status.success(), "{report}");
    let (line, original) = SOURCE
        .lines()
        .enumerate()
        .find(|(_, line)| line.starts_with("machine collect("))
        .unwrap();
    let copied = SOURCE.replace(original, &original.replace("u8", "Job"));
    let (output, report) = program::invoke(&copied, &command);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "type argument `Job` for `T` has `[linear]` but the binder requires `[copy]`"
        ),
        "{report}"
    );
    assert!(
        report.contains(&format!("main.omg:{}:", line + 1)),
        "{report}"
    );
}

#[test]
fn an_opened_call_returns_the_owner_and_its_original_field_values() {
    const SOURCE: &str = include_str!("fixtures/callables/run/some_owned_job/linear_payload.omg");
    program::assert_silent_return(SOURCE);
    let wrong_provider = SOURCE.replace("complete(17, 173)", "complete(17, 172)");
    assert_ne!(wrong_provider, SOURCE);
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "received-linear-owner",
        false,
    )
    .unwrap();
    let observed = scratch.path().join("observed");
    let (output, report) = program::invoke(
        &wrong_provider,
        &["run", "--outputs", observed.to_str().unwrap()],
    );
    assert!(output.status.success(), "{report}");
    assert_eq!(
        std::fs::read_to_string(observed.join("termination.tsv")).unwrap(),
        "psi\tcrash\tTrap\n",
        "{report}"
    );
}

#[test]
fn two_factories_share_a_linear_container_and_dispatch_run_or_cancel_with_native_psi_agreement() {
    const QUEUE_SOURCE: &str = r#"data Token [linear] {}
data Pair { a: u64; b: u64; }
data Owner<T> [linear] {
    storage: u64;
    provider: u64;
}

data Run<T> = machine(owner: Owner<T>) -> u64 reaches none crashes none;
data Cancel<T> = machine(owner: Owner<T>) -> u64 reaches none crashes none;
data Job<some S> [linear] {
    owner: Owner<S>;
    run: Run<S>;
    cancel: Cancel<S>;
}

data Queue [linear] {
    first: Job;
    second: Job;
}

machine run_token(owner: Owner<Token>) -> u64 reaches none crashes none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_token(owner: Owner<Token>) -> u64 reaches none crashes none {
    let { storage as _, provider } = move owner;
    provider
}
machine run_pair(owner: Owner<Pair>) -> u64 reaches none crashes none {
    let { storage, provider as _ } = move owner;
    transition storage == 20 { true -> 40, false -> 0 }
}
machine cancel_pair(owner: Owner<Pair>) -> u64 reaches none crashes none {
    let { storage as _, provider } = move owner;
    provider
}

machine make_token_job(storage: u64, provider: u64) -> Job reaches none crashes none {
    Job { owner: Owner { storage: storage, provider: provider }, run: run_token, cancel: cancel_token }
}
machine make_pair_job(storage: u64, provider: u64) -> Job reaches none crashes none {
    Job { owner: Owner { storage: storage, provider: provider }, run: run_pair, cancel: cancel_pair }
}

machine execute_job(job: Job, should_run: bool) -> u64 reaches none crashes none {
    let { owner, run, cancel } = move job;
    transition should_run {
        true -> (run)(move owner),
        false -> (cancel)(move owner)
    }
}

machine main() crashes Trap {
    let queue: Queue = Queue { first: make_token_job(11, 5), second: make_pair_job(20, 7) };
    let { first, second } = move queue;
    let r1: u64 = execute_job(move first, true);
    let r2: u64 = execute_job(move second, false);
    transition r1 == 11 && r2 == 7 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() { crash Trap; }
}
"#;
    program::assert_silent_return(QUEUE_SOURCE);

    let dropped_token = QUEUE_SOURCE.replace(
        "let r1: u64 = execute_job(move first, true);",
        "let r1: u64 = 11;",
    );
    assert_ne!(dropped_token, QUEUE_SOURCE);
    let (output, report) = program::invoke(&dropped_token, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("linear"), "{report}");
}

#[test]
fn opened_witness_repacks_linear_owner_into_pending_package_with_native_psi_agreement() {
    const REPACK_SOURCE: &str = r#"data Pair { a: u64; b: u64; }
data Owner<T> [linear] {
    storage: u64;
    provider: u64;
}

data Run<T> = machine(owner: Owner<T>) -> u64 reaches none crashes none;
data Cancel<T> = machine(owner: Owner<T>) -> u64 reaches none crashes none;
data Job<some S> [linear] {
    owner: Owner<S>;
    run: Run<S>;
    cancel: Cancel<S>;
}
data Pending<some S> [linear] {
    owner: Owner<S>;
    cancel: Cancel<S>;
}

machine run_byte(owner: Owner<u8>) -> u64 reaches none crashes none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_byte(owner: Owner<u8>) -> u64 reaches none crashes none {
    let { storage as _, provider } = move owner;
    provider
}
machine run_pair(owner: Owner<Pair>) -> u64 reaches none crashes none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_pair(owner: Owner<Pair>) -> u64 reaches none crashes none {
    let { storage as _, provider } = move owner;
    provider
}

machine defer_job(job: Job) -> Pending reaches none crashes none {
    let { owner, run as _, cancel } = move job;
    Pending { owner: move owner, cancel: cancel }
}

machine defer_named(job: Job<some S>) -> Pending reaches none crashes none {
    let { owner, run as _, cancel } = move job;
    let held: Owner<S> = move owner;
    Pending { owner: move held, cancel: cancel }
}

machine finish_pending(pending: Pending) -> u64 reaches none crashes none {
    let { owner, cancel } = move pending;
    (cancel)(move owner)
}

machine main() crashes Trap {
    let j1: Job = Job { owner: Owner { storage: 10, provider: 5 }, run: run_byte, cancel: cancel_byte };
    let p1: Pending = defer_job(move j1);
    let r1: u64 = finish_pending(move p1);
    let j2: Job = Job { owner: Owner { storage: 20, provider: 7 }, run: run_pair, cancel: cancel_pair };
    let p2: Pending = defer_named(move j2);
    let r2: u64 = finish_pending(move p2);
    transition r1 == 5 && r2 == 7 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() { crash Trap; }
}
"#;
    program::assert_silent_return(REPACK_SOURCE);

    let crossed = format!(
        "{REPACK_SOURCE}\nmachine bad_repack(a: Job, b: Job) -> Pending reaches none crashes none {{\n    let {{ owner as oa, run as _, cancel as ca }} = move a;\n    let {{ owner as ob, run as _, cancel as _ }} = move b;\n    _ = (ca)(move oa);\n    Pending {{ owner: move ob, cancel: ca }}\n}}\n"
    );
    let (output, report) = program::invoke(&crossed, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("conflicting generic arguments"), "{report}");
}

#[test]
fn allocation_owned_resident_carrier_packs_repacks_and_rejects_wrong_pool_or_affine_package() {
    use std::process::{Command, Stdio};

    const BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "owned_some_test" };
    let allocation: DependencyRegistration = Build::dependency(builder,
        |dependency|::from_source(Source::Bundled { name: "allocation" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;

    const SOURCE: &str = r#"use {allocation}/owned.omg as owned;

data Placement {}
data PoolA {}
data PoolB {}

data Receipt<some S> [linear] {
    returned: |owned|::ResidentOwner<Placement, PoolA, S>;
}

data Finish<T> = machine(
    owner: |owned|::ResidentOwner<Placement, PoolA, T>
) -> Receipt reaches none crashes none;

data Job<some S> [linear] {
    owner: |owned|::ResidentOwner<Placement, PoolA, S>;
    finish: Finish<S>;
}

data Pending<some S> [linear] {
    owner: |owned|::ResidentOwner<Placement, PoolA, S>;
    finish: Finish<S>;
}

machine finish_byte(
    owner: |owned|::ResidentOwner<Placement, PoolA, u8>
) -> Receipt reaches none crashes none {
    Receipt { returned: move owner }
}

machine defer_job(job: Job) -> Pending reaches none crashes none {
    let { owner, finish } = move job;
    Pending { owner: move owner, finish: finish }
}

machine settle_pending(pending: Pending) -> Receipt reaches none crashes none {
    let { owner, finish } = move pending;
    (finish)(move owner)
}

machine round_trip(
    owner: |owned|::ResidentOwner<Placement, PoolA, u8>
) -> Receipt reaches none crashes none {
    let job: Job = Job { owner: move owner, finish: finish_byte };
    let pending: Pending = defer_job(move job);
    settle_pending(move pending)
}

machine main() {}
"#;

    let inspect = |name: &str, source: &str| {
        let dir = program::project::stage(name, &[("main.omg", source), ("build.omg", BUILD)]);
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(dir.path())
            .env(
                "OMEGA_LIBRARY_ROOT",
                support::repository_root().join("source/library"),
            )
            .stdin(Stdio::null())
            .args(["psi", "inspect", "--machine", "round_trip", "build.omg"])
            .output()
            .unwrap();
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status.success(), report)
    };

    let (ok, report) = inspect("owned-resident-ok", SOURCE);
    assert!(ok, "{report}");
    assert!(
        report.contains("psi selected_machine=round_trip"),
        "{report}"
    );

    let round_trip_at = SOURCE.find("machine round_trip").unwrap();
    let wrong_pool = format!(
        "{}{}",
        &SOURCE[..round_trip_at],
        SOURCE[round_trip_at..].replacen("PoolA, u8", "PoolB, u8", 1)
    );
    let (ok, report) = inspect("owned-resident-wrong-pool", &wrong_pool);
    assert!(!ok, "{report}");
    assert!(
        report.contains("Pool = PoolA") && report.contains("PoolB"),
        "{report}"
    );

    let affine = SOURCE.replace("data Job<some S> [linear]", "data Job<some S>");
    let (ok, report) = inspect("owned-resident-affine", &affine);
    assert!(!ok, "{report}");
    assert!(report.contains("requires a [linear] package"), "{report}");
}
