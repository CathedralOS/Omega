//! Check the same authored call before provider selection and at a closed receipt.
use super::{
    AWAIT_CHANGE, expect_unproved_progress, expect_unproved_progress_at, reject_deadlock,
    requires_an_external_enabler,
};
use crate::RouteVerdict;
use crate::tests::build_purpose::judge_build_published;
use terminal_semantics::synchronization::{ProgressFailure, ProgressScope, private_wait_failure};

fn program(loan: &str, after: &str) -> String {
    format!(
        "{AWAIT_CHANGE}
        data Pair {{ first: Signal; second: Signal; }}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine build_entry() reaches Gate terminates? {{
            mutable pair: Pair;
            pair.first.word.store(1, Publish);
            Gate::receive(@pair.{loan});
            {after}
            await_change(@pair.first);
        }}"
    )
}

fn selected(source: &str) -> Option<ProgressFailure> {
    let verdict =
        judge_build_published(source, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let artifact = accepted.publish().unwrap().artifact;
    let bytes =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
    let module = bytes.semantic_module();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!()
    };
    private_wait_failure(module, entry, ProgressScope::Executable, |_| None)
        .map(|failure| failure.cause)
}

#[test]
fn a_provider_borrow_preserves_disjoint_cells_and_subsequent_stores() {
    reject_deadlock(&program("second", ""));
    assert_eq!(
        selected(&program("first", "")),
        Some(ProgressFailure::Unproved)
    );
    assert_eq!(
        selected(&program("first", "pair.first.word.store(0, Publish);")),
        None
    );
    reject_deadlock(&program("first", "pair.first.word.store(1, Publish);"));
}

#[test]
fn lending_supplied_storage_does_not_create_an_external_enabler() {
    let source = format!(
        "{AWAIT_CHANGE}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine build_entry(signal: @Signal) reaches Gate terminates? {{
            Gate::receive(signal);
            await_change(signal);
        }}"
    );
    requires_an_external_enabler(&source, "await_change");
}

#[test]
fn an_opaque_continuation_only_owes_progress_for_a_wait_that_can_block() {
    let source = format!(
        "boundary trait Peer {{ machine ping() reaches none; }} {}",
        program("first", "")
    )
    .replace("reaches none", "reaches Peer")
    .replace("reaches Gate", "reaches Gate + Peer");
    assert_eq!(
        selected(&source),
        Some(ProgressFailure::UnprovedContinuation)
    );
    let fresh = source.replace(
        "await_change(@pair.first);",
        "mutable fresh: Signal; fresh.word.store(0, Publish); await_change(@fresh);",
    );
    assert_eq!(selected(&fresh), None);
    reject_deadlock(&fresh.replace("fresh.word.store(0", "fresh.word.store(1"));
    let descriptor = source.replace(
        "await_change(@pair.first);",
        "let run: Wait = await_change; run(@pair.first);",
    );
    let descriptor =
        format!("data Wait = machine(signal: @Signal) reaches none terminates?; {descriptor}");
    assert_eq!(
        selected(&descriptor),
        Some(ProgressFailure::UnprovedContinuation)
    );
    let self_enabling = source.replace("word.load(Receive)", "word.swap(0, ReceivePublish)");
    assert_eq!(selected(&self_enabling), None);
}

#[test]
fn the_provider_alternative_cannot_erase_the_other_arms_wait() {
    let source = format!(
        "{AWAIT_CHANGE}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine choose(signal: @Signal, first: bool) reaches Gate terminates? {{
            transition first {{ true -> lend(signal), _ -> release(signal) }}
            machine lend(signal: @Signal) reaches Gate terminates? {{ Gate::receive(signal); }}
            machine release(signal: @Signal) terminates? {{ signal.word.store(0, Publish); }}
        }}
        machine build_entry(first: bool) reaches Gate terminates? {{
            mutable local: Signal;
            choose(@local, first);
            await_change(@local);
        }}"
    );
    assert_eq!(selected(&source), Some(ProgressFailure::Unproved));
    expect_unproved_progress(&source.replace("store(0", "store(1"));
}

#[test]
fn an_owned_provider_result_leaves_a_fresh_private_signal_under_the_callers_control() {
    let source = format!(
        "{AWAIT_CHANGE}
        data Reply {{ case Empty; case Value(number: u32); }}
        boundary trait Gate {{ machine read_value() -> Reply reaches none; }}
        machine build_entry() reaches Gate terminates? {{
            let _: Reply = Gate::read_value();
            mutable signal: Signal;
            signal.word.store(0, Publish);
            await_change(@signal);
        }}"
    );
    assert_eq!(selected(&source), None);
    reject_deadlock(&source.replace("store(0", "store(1"));
}

#[test]
fn acyclic_atomic_helper_with_provider_read_does_not_fail_progress_check() {
    // Regression for `samples/spec/language/atomic_bounded_fetch/target_body`:
    // an acyclic CFG with non-topological block IDs (from short-circuit `&&` and
    // `transition`) after an atomic RMW helper and selected provider read must
    // not be misclassified as an unproved spin loop.
    let target_body = r#"
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
data Cell { value: Atomic<u32 in AtMost<100>>; }
machine mutate(cell: @Cell, mask: u32) -> u32 requires mask <= 63 {
    let prior: u32 in AtMost<100> = cell.value.fetch_and(mask, NoOrdering);
    prior as -AtMost<100>
}
boundary trait SelectedBodyCheck {
    machine require_tag(tag: u64) reaches none crashes? Trap;
}

X86BodyCheck satisfies SelectedBodyCheck {
    machine require_tag(tag: u64) crashes? Trap {
        transition tag == 17u64 { true -> done(), false -> wrong() }
        machine done() {}
        machine wrong() crashes Trap { crash Trap; }
    }
}

ArmBodyCheck satisfies SelectedBodyCheck {
    machine require_tag(tag: u64) crashes? Trap {
        transition tag == 29u64 { true -> done(), false -> wrong() }
        machine done() {}
        machine wrong() crashes Trap { crash Trap; }
    }
}

boundary trait SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100;
}

X86Observe satisfies SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100
    {
        SelectedBodyCheck::require_tag(17u64);
        cell.value.load(NoOrdering) as -AtMost<100>
    }
}

ArmObserve satisfies SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100
    {
        SelectedBodyCheck::require_tag(29u64);
        cell.value.load(NoOrdering) as -AtMost<100>
    }
}

machine main() crashes? Trap {
    let cell: Cell;
    cell.value.store(99 as +AtMost<100>, NoOrdering);
    let prior: u32 = mutate(@cell, 63);
    let observed: u32 = SelectedObserve::observe(@cell);
    let remaining: u32 = 100 - observed;
    transition prior == 99 && observed == 35 && remaining == 65 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine build_entry() crashes? Trap {
    SelectedBodyCheck::require_tag(17u64);
    main();
}
machine arm_entry() crashes? Trap {
    SelectedBodyCheck::require_tag(29u64);
    main();
}
"#;
    assert_eq!(selected(target_body), None);

    // A portable choice can be inspected before selection. It grants no
    // authority to execute synchronous reentry or omit a candidate.
    let crate::RouteVerdict::Accepted(accepted) = judge_build_published(
        target_body,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap() else {
        panic!("expected checked provider choices")
    };
    let artifact = accepted.publish().unwrap().artifact;
    let module = artifact.semantic_module();
    assert!(matches!(
        terminal_codec::first_unreviewed_row(module, module.entry),
        Some((_, 38))
    ));
    assert!(matches!(
        terminal_codec::first_unreviewed_publication_row(module, module.entry),
        Some((_, 38))
    ));
    let outer = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|requirement| !requirement.published_synchronous_entries.is_empty())
        .unwrap();
    let mut unresolved = module.clone();
    unresolved
        .interfaces
        .provider_candidates
        .retain(|candidate| candidate.boundary == outer.id);
    assert!(!unresolved.interfaces.provider_candidates.is_empty());
    assert!(
        terminal_codec::admit_psi_publication(&unresolved)
            .unwrap_err()
            .contains("tag 38")
    );

    // With a single checked provider for the outer call and its leaf, the
    // native scan can resolve both bodies. Removing either selection must
    // restore the refusal, even though all candidates are still present.
    let mut installed = module.clone();
    let package = crate::tests::build_purpose::package();
    for schema in &module.interfaces.service_schemas {
        let Some(candidate) = module.interfaces.provider_candidates.iter().find(|row| {
            module
                .boundary_machine(row.boundary)
                .and_then(|decl| decl.owning_service)
                .and_then(|id| module.service(id))
                .is_some_and(|service| service.identity == schema.application)
        }) else {
            continue;
        };
        installed
            .interfaces
            .provider_selections
            .push(terminal_psi::TerminalProviderSelection {
                target: "linux_x86_64".to_owned(),
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                schema_declaration: schema.declaration,
                schema_application: schema.application,
                provider_declaration: candidate.provider_declaration.identity(),
                provider_identity: candidate.provider_identity,
                provider_application: None,
                provider_package: Some(package),
                provider_custody:
                    semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(package),
            });
    }
    assert_eq!(installed.interfaces.provider_selections.len(), 2);
    assert_eq!(
        terminal_codec::first_unreviewed_publication_row(&installed, installed.entry),
        None
    );
    assert!(matches!(
        terminal_codec::first_unreviewed_row(&installed, installed.entry),
        Some((_, 38))
    ));
    for index in 0..2 {
        let mut partial = installed.clone();
        partial.interfaces.provider_selections.remove(index);
        assert!(matches!(
            terminal_codec::first_unreviewed_publication_row(&partial, partial.entry),
            Some((_, 38))
        ));
    }

    // Plain AtomicU32 without a resident domain behaves identically.
    let plain = "data Cell { value: AtomicU32; }
machine mutate(cell: @Cell, mask: u32) -> u32 {
    let prior: u32 = cell.value.fetch_and(mask, NoOrdering);
    prior
}
boundary trait SelectedObserve {
    machine observe(cell: @Cell) -> u32 reaches none crashes? Trap ensures result <= 100;
}
machine build_entry() reaches SelectedObserve crashes? Trap {
    let cell: Cell;
    cell.value.store(99, NoOrdering);
    let prior: u32 = mutate(@cell, 63);
    let observed: u32 = SelectedObserve::observe(@cell);
    let remaining: u32 = 100 - observed;
    transition prior == 99 && observed == 35 && remaining == 65 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}";
    assert_eq!(selected(plain), None);
}

#[test]
fn ranked_structural_case_walks_distinguish_terminating_loops_from_atomic_spins() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [core!("proof/algebra.omg"), core!("math/nat.omg")];

    // Positive: a proved-terminating multi-block `StructuralCase` loop calling a
    // boundary helper must not be rejected as an unmodeled atomic spin.
    let ranked_walk = r#"
use {omega}/language/core/math/nat.omg;
data Inventory { count: u64; }
data Snapshot {
    case Ready(word: u64);
    case Missing;
}
boundary trait FirmwareProbe {
    machine read_word(inv: @Inventory, index: u64) -> Snapshot reaches none;
}
machine probe(inv: @Inventory, index: u64) -> Snapshot reaches FirmwareProbe {
    FirmwareProbe::read_word(inv, index)
}
machine walk(inv: @Inventory) -> bool reaches FirmwareProbe {
    transition { _ -> next_entry(inv, 0u64) }

    machine next_entry(inv: @Inventory, index: u64) -> bool
    requires index <= 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        transition index < inv.count && index < 8u64 {
            true -> open(inv, index),
            false -> true
        }
    }

    machine open(inv: @Inventory, index: u64) -> bool
    requires index < 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        let snap: Snapshot = probe(inv, index);
        transition snap {
            Snapshot::Ready { word } -> check(inv, index, word),
            Snapshot::Missing -> false
        }
    }

    machine check(inv: @Inventory, index: u64, word: u64) -> bool
    requires index < 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        transition word != 0u64 {
            true -> next_entry(inv, index + 1u64),
            false -> false
        }
    }
}
machine build_entry() reaches FirmwareProbe {
    let inv: Inventory = Inventory { count: 4u64 };
    let _ok: bool = walk(@inv);
}
"#;
    let verdict = judge_build_published(
        ranked_walk,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "proved-terminating StructuralCase walk must be accepted: {verdict:?}"
    );

    // Negative twin: a non-terminating multi-block atomic spin through
    // `StructuralCase` must still be refused.
    let multi_block_atomic_spin = r#"
data Flag { cell: AtomicU32; }
data Status {
    case Wait;
    case Done;
}
boundary trait ExternalGate {
    machine ping(flag: @Flag) -> u32 reaches none;
}
machine observe_status(flag: @Flag) -> Status {
    transition flag.cell.load(NoOrdering) == 0u32 {
        true -> Status::Wait,
        false -> Status::Done
    }
}
machine spin_wait(flag: @Flag) terminates? {
    transition { _ -> check(flag, 0u64) }

    machine check(flag: @Flag, ticks: u64) terminates? {
        let status: Status = observe_status(flag);
        transition status {
            Status::Wait -> retry(flag, ticks),
            Status::Done -> done()
        }
    }

    machine retry(flag: @Flag, ticks: u64) terminates? {
        transition { _ -> check(flag, ticks +% 1u64) }
    }

    machine done() {}
}
machine build_entry() reaches ExternalGate terminates? {
    let flag: Flag;
    flag.cell.store(0u32, NoOrdering);
    let _n: u32 = ExternalGate::ping(@flag);
    spin_wait(@flag);
}
"#;
    expect_unproved_progress_at(multi_block_atomic_spin, "spin_wait");
}

#[test]
fn shared_parameter_retry_wait_defers_pending_provider_and_rejects_unstarted_wait() {
    let make_program = |body: &str| {
        format!(
            r#"
public data Pool {{ active: AtomicU64; }}
public boundary trait Park {{
    machine wait(cell: @AtomicU64, seen: u64) reaches none blocks?;
}}
public boundary trait Host {{
    machine spawn(pool: @Pool) reaches none;
}}
machine wait_idle(pool: @Pool)
reaches Park
blocks?
terminates? {{
    let active: u64 = pool.active.load(Receive);
    transition active == 0u64 {{
        true -> done(),
        false -> blocks? park_idle(pool, active)
    }}

    machine park_idle(pool: @Pool, active: u64)
    reaches Park
    blocks?
    terminates? {{
        blocks? Park::wait(@pool.active, active);
        blocks? wait_idle(pool)
    }}

    machine done() reaches none {{}}
}}
machine start_and_wait(pool: @Pool)
reaches Host + Park
blocks?
terminates? {{
    Host::spawn(pool);
    blocks? wait_idle(pool);
}}
machine build_entry()
reaches Host + Park
blocks?
terminates? {{
    mutable pool: Pool;
    {body}
}}
"#
        )
    };

    // Positive executable (empty / idle pool): `active == 0` exits immediately
    // even without starting workers.
    let idle = make_program("pool.active.store(0u64, Publish); blocks? wait_idle(@pool);");
    let verdict =
        judge_build_published(&idle, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("idle pool wait must pass Stage 06: {verdict:?}");
    };

    // Open-interface library check: both `wait_idle(pool: @Pool)` and
    // `start_and_wait(pool: @Pool)` (which passes `@pool` through a
    // `PendingProvider` boundary before waiting) must pass `OpenInterface` when
    // checked with pending providers.
    let artifact = accepted.publish().unwrap().artifact;
    let bytes =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
    let module = bytes.semantic_module();
    let pending_boundary = |slot| {
        module
            .boundary_machine(slot)
            .and_then(|row| row.declaration.as_ref())
            .is_some_and(|decl| decl.execution == terminal_psi::CheckedBoundaryExecution::Provider)
            .then_some(terminal_semantics::synchronization::SelectedCall::PendingProvider)
    };
    let open_shared_machines: Vec<_> = module
        .machines
        .iter()
        .filter(|m| m.structural_parameters.len() == 1)
        .map(|m| m.id)
        .collect();
    assert!(
        !open_shared_machines.is_empty(),
        "expected shared-parameter helper machines in compiled module"
    );
    for id in open_shared_machines {
        assert_eq!(
            private_wait_failure(module, id, ProgressScope::OpenInterface, pending_boundary,),
            None,
            "shared-parameter library machine {id:?} must pass OpenInterface with pending providers"
        );
    }

    // Negative twin 1: calling `wait_idle(@pool)` in `Executable` with
    // non-zero `active` and no async worker must be rejected.
    let unstarted = make_program("pool.active.store(1u64, Publish); blocks? wait_idle(@pool);");
    let v_unstarted = crate::tests::build_purpose::judge_build(&unstarted).unwrap();
    assert!(
        matches!(v_unstarted, RouteVerdict::Rejected { .. }),
        "unstarted wait_idle must reject: {v_unstarted:?}"
    );
    expect_unproved_progress_at(&unstarted, "wait_idle");

    // Negative twin 2: a synchronous `PendingProvider` call (`Host::spawn`)
    // before `wait_idle(@pool)` does not establish concurrent mutation in Stage 06.
    let unproved_pending =
        make_program("pool.active.store(1u64, Publish); blocks? start_and_wait(@pool);");
    expect_unproved_progress_at(&unproved_pending, "start_and_wait");
}

#[test]
fn shared_plain_input_cannot_carry_an_atomic_update_back_to_a_loop() {
    // Each call to take_byte consumes the only outstanding byte. The counter
    // controls logging, but a shared view cannot replenish the byte.
    let reader = r#"
boundary trait Sink { machine write(bytes: @[u8]) reaches none; }
data Counter { value: Atomic<u64>; }
machine build_entry() reaches Sink terminates? {
    mutable state: Counter;
    state.value.store(0, Publish);
    mutable buffer: [u8; 1];
    buffer[0] = 1;
    read(@state, @mutable buffer[..])

    machine read(counter: @Counter, buffer: @mutable [u8]) terminates? {
        let more: bool = take_byte(buffer);
        transition more {
            true -> {
                observe(counter, buffer);
                read(counter, buffer)
            },
            false -> {}
        }
    }
}
machine take_byte(bytes: @mutable [u8]) -> bool {
    transition bytes.length > 0 && bytes[0] != 0 {
        true -> {
            bytes[0] = 0;
            (true)
        },
        false -> (false)
    }
}
"#;
    let observer = r#"
machine observe(counter: @Counter, bytes: @[u8]) reaches Sink {
    let observed: u64 = counter.value.load(Receive);
    transition observed == 0 { true -> Sink::write(bytes), false -> {} }
}
"#;
    assert_eq!(selected(&format!("{reader}{observer}")), None);

    // The same observation through a writable argument really can keep
    // the reader spinning on the private counter.
    let writer = r#"
machine observe(counter: @Counter, bytes: @mutable [u8]) reaches Sink {
    Sink::write(bytes);
    let observed: u64 = counter.value.load(Receive);
    transition observed == 0 && bytes.length > 0 {
        true -> { bytes[0] = 1; },
        false -> {}
    }
}
"#;
    expect_unproved_progress_at(&format!("{reader}{writer}"), "read");
}

const COUNT_DOWN: &str = r#"
    machine count_down(remaining: u64) terminates by remaining {
        transition remaining > 0 {
            true -> count_down(remaining - 1),
            _ -> done()
        }
        machine done() {}
    }
"#;

fn after_countdown(steps: u64) -> String {
    format!(
        "{AWAIT_CHANGE}
        {COUNT_DOWN}
        machine build_entry() terminates? {{
            mutable signal: Signal;
            count_down({steps});
            signal.word.store(1, Publish);
            await_change(@signal);
        }}"
    )
}

#[test]
fn analysis_limit_must_not_discharge_a_later_wait() {
    reject_deadlock(&after_countdown(2));
    let source = after_countdown(65537);
    let verdict = crate::tests::build_purpose::judge_build(&source).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "analysis limit hid the final wait"
    );
}

#[test]
fn analysis_limit_at_readiness_cannot_skip_a_wait_after_a_call() {
    use terminal_semantics::synchronization::{PausedCall, ProgressStart};

    let check = |steps: u64, suffix: &str| {
        let source = format!(
            "{AWAIT_CHANGE}
            boundary trait Gate {{ machine ready(signal: @Signal) reaches none suspends?; }}
            {COUNT_DOWN}
            machine build_entry() reaches Gate suspends? terminates? {{
                mutable signal: Signal;
                signal.word.store(0, Publish);
                await_change(@signal);
                signal.word.store(1, Publish);
                suspends? Gate::ready(@signal);
                count_down({steps});
                {suffix}
            }}"
        );
        // Run the readiness judgment independently. The ordinary entry
        // judgment can already reject this program for a different reason.
        use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
        use source_provenance::DependencyScope;
        let typed = crate::prepare_fixture(frontier_of("machine product_entry() {}", &source));
        let entry = symbol(typed.trees(), "build_entry");
        let lowered = crate::lowering::prepare_compilation(
            &typed,
            roster(&[entry], &[Some(package())], DependencyScope::Build),
            terminal_codec::TerminalPublication::Portable,
        )
        .unwrap();
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(program) =
            lowered.program
        else {
            panic!("fixture must lower");
        };
        let module = &program.closure.unwrap().module;
        let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
            panic!("missing entry");
        };
        let (parked, boundary) = module
            .machine(entry)
            .unwrap()
            .blocks
            .iter()
            .find_map(|block| {
                block.operations.iter().find_map(|op| {
                    op.suspension_crossing?;
                    let terminal_psi::TargetMachineCallable::Boundary(boundary) =
                        op.declared_invocation()?.callee
                    else {
                        return None;
                    };
                    Some((
                        PausedCall {
                            machine: entry,
                            block: block.id,
                            operation: op.id,
                        },
                        boundary,
                    ))
                })
            })
            .unwrap();
        private_wait_failure(
            module,
            ProgressStart::Readiness {
                entry,
                callers: &[],
                parked,
                boundary,
            },
            ProgressScope::Executable,
            |_| None,
        )
        .map(|failure| failure.cause)
    };

    // A repeated block in the countdown can stop exact exploration. The
    // caller still needs an enabler for the private wait after it returns.
    assert!(check(0, "await_change(@signal);").is_some());
    assert_eq!(
        check(4, "await_change(@signal);"),
        Some(ProgressFailure::UnprovedContinuation)
    );
    assert_eq!(check(4, ""), None);
}
