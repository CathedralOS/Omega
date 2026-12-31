// We test owning existential packages (`some S`) carrying linear resources
// across Psi artifact round-trips, native/Psi execution, suspension boundaries,
// and pool or linearity rejections.
#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

const SOURCE: &str = include_str!("../../fixtures/callables/run/some_owned_job/main.omg");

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

// We re-encode a mutated module and decode it as a closed artifact so we test
// the wire verifier's own refusal rather than compiler-side checks.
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
        for operation in machine
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
        {
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::MoveStructuralValue { .. }
            ) && sites.iter().any(|site| {
                site.machine == machine.id
                    && site.operation == operation.id
                    && matches!(
                        site.event,
                        terminal_psi::TerminalPackageEvent::Project { .. }
                    )
            }) && let Some(result) = operation.result.structural_mut()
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
    let source = include_str!("../../fixtures/callables/run/some_owned_job/returned_owner.omg");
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
    const SOURCE: &str =
        include_str!("../../fixtures/callables/run/some_owned_job/linear_payload.omg");
    program::assert_silent_return(SOURCE);
    let wrong_provider = SOURCE.replace("complete(17, 173)", "complete(17, 172)");
    assert_ne!(wrong_provider, SOURCE);
    let (output, report) = program::invoke(&wrong_provider, &["run"]);
    assert_eq!(output.status.code(), Some(203), "{report}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("Psi crash: Trap"),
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

data Run<T> = machine(owner: Owner<T>) -> u64 reaches none;
data Cancel<T> = machine(owner: Owner<T>) -> u64 reaches none;
data Job<some S> [linear] {
    owner: Owner<S>;
    run: Run<S>;
    cancel: Cancel<S>;
}

data Queue [linear] {
    first: Job;
    second: Job;
}

machine run_token(owner: Owner<Token>) -> u64 reaches none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_token(owner: Owner<Token>) -> u64 reaches none {
    let { storage as _, provider } = move owner;
    provider
}
machine run_pair(owner: Owner<Pair>) -> u64 reaches none {
    let { storage, provider as _ } = move owner;
    transition storage == 20 { true -> 40, false -> 0 }
}
machine cancel_pair(owner: Owner<Pair>) -> u64 reaches none {
    let { storage as _, provider } = move owner;
    provider
}

machine make_token_job(storage: u64, provider: u64) -> Job reaches none {
    Job { owner: Owner { storage: storage, provider: provider }, run: run_token, cancel: cancel_token }
}
machine make_pair_job(storage: u64, provider: u64) -> Job reaches none {
    Job { owner: Owner { storage: storage, provider: provider }, run: run_pair, cancel: cancel_pair }
}

machine execute_job(job: Job, should_run: bool8) -> u64 reaches none {
    let { owner, run, cancel } = move job;
    transition should_run {
        true -> invoke run(move owner),
        false -> invoke cancel(move owner)
    }
}

machine main() crashes? Trap {
    let queue: Queue = Queue { first: make_token_job(11, 5), second: make_pair_job(20, 7) };
    let { first, second } = move queue;
    let r1: u64 = execute_job(move first, true);
    let r2: u64 = execute_job(move second, false);
    transition r1 == 11 && r2 == 7 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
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

data Run<T> = machine(owner: Owner<T>) -> u64 reaches none;
data Cancel<T> = machine(owner: Owner<T>) -> u64 reaches none;
data Job<some S> [linear] {
    owner: Owner<S>;
    run: Run<S>;
    cancel: Cancel<S>;
}
data Pending<some S> [linear] {
    owner: Owner<S>;
    cancel: Cancel<S>;
}

machine run_byte(owner: Owner<u8>) -> u64 reaches none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_byte(owner: Owner<u8>) -> u64 reaches none {
    let { storage as _, provider } = move owner;
    provider
}
machine run_pair(owner: Owner<Pair>) -> u64 reaches none {
    let { storage, provider as _ } = move owner;
    storage
}
machine cancel_pair(owner: Owner<Pair>) -> u64 reaches none {
    let { storage as _, provider } = move owner;
    provider
}

machine defer_job(job: Job) -> Pending reaches none {
    let { owner, run as _, cancel } = move job;
    Pending { owner: move owner, cancel: cancel }
}

machine defer_named(job: Job<some S>) -> Pending reaches none {
    let { owner, run as _, cancel } = move job;
    let held: Owner<S> = move owner;
    Pending { owner: move held, cancel: cancel }
}

machine finish_pending(pending: Pending) -> u64 reaches none {
    let { owner, cancel } = move pending;
    invoke cancel(move owner)
}

machine main() crashes? Trap {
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
    machine fail() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(REPACK_SOURCE);

    let crossed = format!(
        "{REPACK_SOURCE}\nmachine bad_repack(a: Job, b: Job) -> Pending reaches none {{\n    let {{ owner as oa, run as _, cancel as ca }} = move a;\n    let {{ owner as ob, run as _, cancel as _ }} = move b;\n    _ = invoke ca(move oa);\n    Pending {{ owner: move ob, cancel: ca }}\n}}\n"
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
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;

    const SOURCE: &str = r#"use {allocation}/owned.omg as owned;

data PoolA {}
data PoolB {}

data Receipt<some S> [linear] {
    returned: |owned|::ResidentOwner<PoolA, S>;
}

data Finish<T> = machine(
    owner: |owned|::ResidentOwner<PoolA, T>
) -> Receipt reaches none;

data Job<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    finish: Finish<S>;
}

data Pending<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    finish: Finish<S>;
}

machine finish_byte(
    owner: |owned|::ResidentOwner<PoolA, u8>
) -> Receipt reaches none {
    Receipt { returned: move owner }
}

machine defer_job(job: Job) -> Pending reaches none {
    let { owner, finish } = move job;
    Pending { owner: move owner, finish: finish }
}

machine settle_pending(pending: Pending) -> Receipt reaches none {
    let { owner, finish } = move pending;
    invoke finish(move owner)
}

machine round_trip(
    owner: |owned|::ResidentOwner<PoolA, u8>
) -> Receipt reaches none {
    let job: Job = Job { owner: move owner, finish: finish_byte };
    let pending: Pending = defer_job(move job);
    settle_pending(move pending)
}

machine main() {}
"#;

    let inspect = |name: &str, source: &str| {
        let directory =
            program::project::stage(name, &[("main.omg", source), ("build.omg", BUILD)]);
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(directory.path())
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

    let (command_succeeded, report) = inspect("owned-resident-ok", SOURCE);
    assert!(command_succeeded, "{report}");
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
    let (command_succeeded, report) = inspect("owned-resident-wrong-pool", &wrong_pool);
    assert!(!command_succeeded, "{report}");
    assert!(
        report.contains("Pool = PoolA") && report.contains("PoolB"),
        "{report}"
    );

    let affine = SOURCE.replace("data Job<some S> [linear]", "data Job<some S>");
    let (command_succeeded, report) = inspect("owned-resident-affine", &affine);
    assert!(!command_succeeded, "{report}");
    assert!(report.contains("requires a [linear] package"), "{report}");
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "linux", target_arch = "aarch64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "macos", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "aarch64")
))]
fn host_exit_binding() -> (&'static str, &'static str) {
    #[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
    {
        (
            "linux_x86_64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned {
                object: "libc.so.6", symbol: "exit", version: "GLIBC_2.2.5"
            } }"#,
        )
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64", target_env = "gnu"))]
    {
        (
            "linux_arm64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned {
                object: "libc.so.6", symbol: "exit", version: "GLIBC_2.17"
            } }"#,
        )
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        (
            "macos_arm64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol {
                install_name: "libSystem.B.dylib", symbol: "_exit"
            } }"#,
        )
    }
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        (
            "macos_x86_64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol {
                install_name: "libSystem.B.dylib", symbol: "_exit"
            } }"#,
        )
    }
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        (
            "windows_x86_64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName {
                library: "kernel32.dll", export: "ExitProcess"
            } }"#,
        )
    }
    #[cfg(all(target_os = "windows", target_arch = "aarch64"))]
    {
        (
            "windows_arm64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName {
                library: "kernel32.dll", export: "ExitProcess"
            } }"#,
        )
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "linux", target_arch = "aarch64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "macos", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "aarch64")
))]
#[test]
fn runtime_resident_backing_establishes_packs_mutates_and_retires_with_native_psi_agreement() {
    use std::process::{Command, Stdio};

    let (target, exit_binding) = host_exit_binding();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/external_binding.omg as binding;
use {{omega}}/language/core/process/process_exit.omg as process;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "owned_some_resident_runtime" }};
    let allocation: DependencyRegistration = Build::dependency(builder,
        |dependency|::from_source(Source::Bundled {{ name: "allocation" }}));
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, {target}, {exit_binding});
}}"#
    );

    const SOURCE: &str = r#"use {allocation}/extent.omg as ext;
use {allocation}/owned.omg as owned;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/process/process_exit.omg as process;

data PoolA {}

public data Word { prefix: u64; value: u64; suffix: u64; }
public data Counter { count: u64; bias: u64; }

data Settled [linear] {
    storage: |ext|::Extent;
    align: u64;
    result: u64;
}

data SettleWord<T> = machine(
    owner: |owned|::ResidentOwner<PoolA, T>
) -> Settled
    ensures result.storage.base == owner.base, result.storage.length == owner.length
    reaches none;

data WordJob<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    settle: SettleWord<S>;
}

data PendingWord<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    settle: SettleWord<S>;
}

data SettleCounter<T> = machine(
    owner: |owned|::ResidentOwner<PoolA, T>
) -> Settled
    ensures result.storage.base == owner.base, result.storage.length == owner.length
    reaches none;

data CounterJob<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    settle: SettleCounter<S>;
}

data PendingCounter<some S> [linear] {
    owner: |owned|::ResidentOwner<PoolA, S>;
    settle: SettleCounter<S>;
}

machine mutate_and_retire_word(
    owner: |owned|::ResidentOwner<PoolA, Word>
) -> Settled
    ensures result.storage.base == owner.base, result.storage.length == owner.length
    reaches none {
    mutable current: |owned|::ResidentOwner<PoolA, Word> = move owner;
    let view: @mutable Word = |owned|::borrow_resident_mut::<PoolA, Word>(@mutable current);
    let before: u64 = view.value;
    view.value = 29u64;
    let retired: |owned|::RetiredResident<PoolA, Word> =
        |owned|::retire_resident::<PoolA, Word>(move current);
    let { storage, align as retired_align, value } = move retired;
    transition before == 17 && value.prefix == 101 && value.value == 29 && value.suffix == 103 && retired_align == 8 {
        true -> Settled { storage: move storage, align: retired_align, result: value.value },
        false -> Settled { storage: move storage, align: retired_align, result: 0u64 }
    }
}

machine mutate_and_retire_counter(
    owner: |owned|::ResidentOwner<PoolA, Counter>
) -> Settled
    ensures result.storage.base == owner.base, result.storage.length == owner.length
    reaches none {
    mutable current: |owned|::ResidentOwner<PoolA, Counter> = move owner;
    let view: @mutable Counter = |owned|::borrow_resident_mut::<PoolA, Counter>(@mutable current);
    let before: u64 = view.count;
    view.count = 40u64;
    let retired: |owned|::RetiredResident<PoolA, Counter> =
        |owned|::retire_resident::<PoolA, Counter>(move current);
    let { storage, align as retired_align, value } = move retired;
    transition before == 10 && value.count == 40 && value.bias == 2 && retired_align == 8 {
        true -> Settled { storage: move storage, align: retired_align, result: value.count +% value.bias },
        false -> Settled { storage: move storage, align: retired_align, result: 0u64 }
    }
}

machine defer_word(job: WordJob) -> PendingWord
    ensures result.owner.base == job.owner.base, result.owner.length == job.owner.length
    reaches none {
    let { owner, settle } = move job;
    PendingWord { owner: move owner, settle: settle }
}

machine run_word(pending: PendingWord) -> Settled
    ensures result.storage.base == pending.owner.base, result.storage.length == pending.owner.length
    reaches none {
    let { owner, settle } = move pending;
    invoke settle(move owner)
}

machine defer_counter(job: CounterJob) -> PendingCounter
    ensures result.owner.base == job.owner.base, result.owner.length == job.owner.length
    reaches none {
    let { owner, settle } = move job;
    PendingCounter { owner: move owner, settle: settle }
}

machine run_counter(pending: PendingCounter) -> Settled
    ensures result.storage.base == pending.owner.base, result.storage.length == pending.owner.length
    reaches none {
    let { owner, settle } = move pending;
    invoke settle(move owner)
}

data RunContext [copy] {}

RunScope satisfies |resident|::StackRegionScope<64u64, RunContext, bool8> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 64u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: RunContext
    ) -> |resident|::StackRegionReturn<base, 64u64, bool8>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let _ctx: RunContext = context;
        let whole: |ext|::Extent = |ext|::from_region::<base, 64u64>(runtime_base, 64u64, move backing);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 32u64);
        let { taken, rest } = move parts;
        let outcome: |resident|::StackRegionReturn<base, 64u64, bool8> = match |owned|::establish_resident::<PoolA, Word>(
            move taken,
            8u64,
            Word { prefix: 101u64, value: 17u64, suffix: 103u64 }
        ) {
            |owned|::ResidentOutcome::Ready { owner as word_owner } -> {
                let word_job: WordJob = WordJob { owner: move word_owner, settle: mutate_and_retire_word };
                let word_pending: PendingWord = defer_word(move word_job);
                let word_settled: Settled = run_word(move word_pending);
                let { storage as s1, align as a1, result as r1 } = move word_settled;
                match |owned|::establish_resident::<PoolA, Counter>(
                    move rest,
                    8u64,
                    Counter { count: 10u64, bias: 2u64 }
                ) {
                    |owned|::ResidentOutcome::Ready { owner as counter_owner } -> {
                        let counter_job: CounterJob = CounterJob {
                            owner: move counter_owner,
                            settle: mutate_and_retire_counter
                        };
                        let counter_pending: PendingCounter = defer_counter(move counter_job);
                        let counter_settled: Settled = run_counter(move counter_pending);
                        let { storage as s2, align as a2, result as r2 } = move counter_settled;
                        let ok: bool8 = r1 == 29u64 && r2 == 42u64 && a1 == 8u64 && a2 == 8u64 && s1.length == 32u64 && s2.length == 32u64;
                        let rejoined: |ext|::Extent = |ext|::merge_extents(move s1, move s2);
                        let { base as _, length as _, region as returned_region } = move rejoined;
                        let returned: |resident|::StackRegionReturn<base, 64u64, bool8> = |resident|::StackRegionReturn { region: move returned_region, output: ok };
                        returned
                    },
                    |owned|::ResidentOutcome::Rejected { storage, align as _, value as _, reason as _ } -> {
                        let rejoined: |ext|::Extent = |ext|::merge_extents(move s1, move storage);
                        let { base as _, length as _, region as returned_region } = move rejoined;
                        let returned: |resident|::StackRegionReturn<base, 64u64, bool8> = |resident|::StackRegionReturn { region: move returned_region, output: false };
                        returned
                    }
                }
            },
            |owned|::ResidentOutcome::Rejected { storage, align as _, value as _, reason as _ } -> {
                let rejoined: |ext|::Extent = |ext|::merge_extents(move storage, move rest);
                let { base as _, length as _, region as returned_region } = move rejoined;
                let returned: |resident|::StackRegionReturn<base, 64u64, bool8> = |resident|::StackRegionReturn { region: move returned_region, output: false };
                returned
            }
        };
        outcome
    }
}

machine main() crashes? Trap crashes? Abort {
    mutable stack_words: [u64; 8] = [0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64];
    let ok: bool8 = |resident|::with_stack_region::<8u64, 64u64, RunContext, bool8, RunScope>(
        @mutable stack_words,
        RunContext {}
    );
    transition ok {
        true -> |process|::ProcessExit::exit_process(0),
        false -> bad()
    }
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let library_root = support::repository_root().join("source/library");
    let directory = program::project::stage(
        "owned-some-resident-runtime",
        &[("build.omg", &build), ("main.omg", SOURCE)],
    );
    let inputs = [
        "--target",
        target,
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];

    let interpreted = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(directory.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(Stdio::null())
        .arg("run")
        .args(inputs)
        .output()
        .unwrap();
    assert_eq!(
        interpreted.status.code(),
        Some(0),
        "psi run failed:\n{}{}",
        String::from_utf8_lossy(&interpreted.stdout),
        String::from_utf8_lossy(&interpreted.stderr)
    );

    let mut build_command = Command::new(env!("CARGO_BIN_EXE_omega"));
    build_command
        .current_dir(directory.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .arg("build")
        .args(inputs);
    let built = program::project::build_and_run_command(&mut build_command);
    assert!(
        built.compiler.status.success(),
        "native build failed:\n{}{}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built.execution.expect("native executable ran");
    assert_eq!(native.status.code(), Some(0), "{native:?}");

    // Negative twin: dropping an owning package holding a live Resident<P, T> must be refused.
    let dropped_job = format!("{SOURCE}\nmachine drop_word_job(job: WordJob) {{}}\n");
    let bad_directory = program::project::stage(
        "owned-some-resident-runtime-neg",
        &[("build.omg", &build), ("main.omg", &dropped_job)],
    );
    let rejected = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(bad_directory.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(Stdio::null())
        .arg("--check")
        .args(inputs)
        .output()
        .unwrap();
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&rejected.stdout),
        String::from_utf8_lossy(&rejected.stderr)
    );
    assert!(!rejected.status.success(), "{report}");
    assert!(report.contains("linear"), "{report}");
}

#[test]
fn suspension_restricted_hidden_resource_crossings_pass_valid_and_refuse_forbidden_crossings() {
    const SOURCE: &str = r#"data LocalGuard [linear] {
    token: u64;
}
public data Owner<T> [linear]
requires
    self.align > 0
{
    state: u64;
    align: u64;
}

public data CriticalStep<T> = machine(owner: @mutable Owner<T>) -> u64 reaches none;
public data CloseSync<T> = machine(owner: Owner<T>) -> u64 reaches none;
public data SettleAsync<T> = machine(owner: Owner<T>) -> u64 suspends? reaches none;

public data ResourceJob<some S> [linear] {
    owner: Owner<S>;
    critical_step: CriticalStep<S>;
    close_sync: CloseSync<S>;
    settle_async: SettleAsync<S>;
}

machine step_guard(owner: @mutable Owner<LocalGuard>) -> u64 reaches none {
    owner.state = owner.state +% 5u64;
    owner.state
}

machine close_guard(owner: Owner<LocalGuard>) -> u64 reaches none {
    let { state, align } = move owner;
    state +% align
}

machine yield_point(v: u64) -> u64 suspends? reaches none {
    v +% 1u64
}

machine settle_guard(owner: Owner<LocalGuard>) -> u64 suspends? reaches none {
    let { state, align } = move owner;
    let resumed: u64 = suspends? yield_point(state);
    resumed +% align
}

// Non-suspending critical section: `settle_async`'s `suspends` contract does not
// attach to `critical_step` or `close_sync` merely because they share a package.
public machine in_critical_section(job: ResourceJob<some S>) -> u64 reaches none {
    let { owner, critical_step, close_sync, settle_async as _ } = move job;
    mutable held: Owner<S> = move owner;
    let stepped: u64 = invoke critical_step(@mutable held);
    let closed: u64 = invoke close_sync(move held);
    stepped +% closed
}

// Suspending runner: mutates the hidden owner in a non-suspending step, carries
// it across a suspension crossing, and settles it with the suspending operation.
machine run_across_suspension(job: ResourceJob<some S>) -> u64 suspends? reaches none {
    let { owner, critical_step, close_sync as _, settle_async } = move job;
    mutable held: Owner<S> = move owner;
    let before: u64 = invoke critical_step(@mutable held);
    let paused: u64 = suspends? yield_point(before);
    let settled: u64 = suspends? invoke settle_async(move held);
    paused +% settled
}

machine main() suspends? crashes? Trap {
    let sync_job: ResourceJob = ResourceJob {
        owner: Owner { state: 2u64, align: 4u64 },
        critical_step: step_guard,
        close_sync: close_guard,
        settle_async: settle_guard
    };
    let async_job: ResourceJob = ResourceJob {
        owner: Owner { state: 10u64, align: 8u64 },
        critical_step: step_guard,
        close_sync: close_guard,
        settle_async: settle_guard
    };
    // sync: stepped = 7, closed = 7 + 4 = 11 -> 18
    let sync_total: u64 = in_critical_section(move sync_job);
    // async: before = 15, paused = 16, settled = (15 + 1) + 8 = 24 -> 40
    let async_total: u64 = suspends? run_across_suspension(move async_job);
    transition sync_total == 18u64 && async_total == 40u64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

    program::assert_silent_return(SOURCE);

    // Negative twin 1: packing a suspending machine into the non-suspending `critical_step` slot
    // must be refused by the lowered-form checker.
    let suspending_step = SOURCE.replace(
        "machine step_guard(owner: @mutable Owner<LocalGuard>) -> u64 reaches none {",
        "machine step_guard(owner: @mutable Owner<LocalGuard>) -> u64 suspends? reaches none {",
    );
    let (output, report) = program::invoke(&suspending_step, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("suspend"),
        "expected suspension ceiling refusal:\n{report}"
    );

    // Negative twin 2: invoking the suspending `settle_async` operation from a non-suspending
    // critical section (`suspends false`) must be refused.
    let suspend_in_critical = SOURCE
        .replace(
            "let { owner, critical_step, close_sync, settle_async as _ } = move job;",
            "let { owner, critical_step, close_sync as _, settle_async } = move job;",
        )
        .replace(
            "let closed: u64 = invoke close_sync(move held);",
            "let closed: u64 = suspends? invoke settle_async(move held);",
        );
    assert_ne!(suspend_in_critical, SOURCE);
    let (output, report) = program::invoke(&suspend_in_critical, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("suspends ceiling is false") || report.contains("may suspend"),
        "expected non-suspending caller refusal:\n{report}"
    );

    // Negative twin 3: invoking the suspending `settle_async` operation without a `suspends?`
    // acknowledgement must be refused.
    let missing_ack = SOURCE.replace(
        "let settled: u64 = suspends? invoke settle_async(move held);",
        "let settled: u64 = invoke settle_async(move held);",
    );
    let (output, report) = program::invoke(&missing_ack, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("acknowledgement") && report.contains("suspends"),
        "expected suspend acknowledgement refusal:\n{report}"
    );

    // Negative twin 4: crossing a suspension point while an invariant window on the package's
    // hidden owner (`self.align > 0`) is open must be refused.
    let open_window_across_suspend = SOURCE.replace(
        "machine settle_guard(owner: Owner<LocalGuard>) -> u64 suspends? reaches none {\n    let { state, align } = move owner;\n    let resumed: u64 = suspends? yield_point(state);\n    resumed +% align\n}",
        "machine settle_guard(owner: Owner<LocalGuard>) -> u64 suspends? reaches none { mutable updated_owner: Owner<LocalGuard> = owner;\n    updated_owner.align = 0u64;\n    let resumed: u64 = suspends? yield_point(updated_owner.state);\n    updated_owner.align = 8u64;\n    let { state as _, align } = move updated_owner;\n    resumed +% align\n}",
    );
    assert_ne!(open_window_across_suspend, SOURCE);
    let (output, report) = program::invoke(&open_window_across_suspend, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("invariant window"),
        "expected open invariant window across suspension refusal:\n{report}"
    );
}
