// Local effects are checked at the operation where a token is live.
use super::program;

fn inspect(source: &str, refusal: Option<&str>) {
    let (output, diagnostic) = program::invoke(source, &["psi", "inspect", "--machine", "work"]);
    if refusal.is_some() && output.status.success() {
        panic!("inspection admitted a live-token violation: expected {refusal:?}");
    }
    if let Some(reason) = refusal {
        assert!(
            !output.status.success()
                && !diagnostic.contains("internal compiler error")
                && diagnostic.contains(reason),
            "{diagnostic}"
        );
    } else {
        assert!(output.status.success(), "{diagnostic}");
    }
}

const MASK: &str = r#"
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/assembly.omg;
public boundary trait Device {
    machine write(value: u64) reaches none blocks?;
}
public machine work() -> |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active
    reaches |assembly|::InterruptControl + Device blocks? crashes? Trap crashes? Abort {
    blocks? Device::write(7u64);
    let mask: |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active = |interrupt|::InterruptMaskControl::save_and_mask();
    move mask
}
machine main() {}
"#;

#[test]
fn blocking_io_must_precede_masking_interrupts() {
    inspect(MASK, None);
    let write = "blocks? Device::write(7u64);";
    let masked = MASK
        .replace(write, "")
        .replace("move mask", &format!("{write}\n    move mask"));
    inspect(&masked, Some("blocking or suspension is forbidden"));
}

#[test]
fn interrupt_preemption_cannot_reenter_the_interrupted_lock() {
    use terminal_psi::{
        TargetMachineCallable, TerminalCallbackApplication, TerminalInstalledInterruptRegistration,
    };
    use terminal_semantics::synchronization::{ProgressFailure, ProgressScope, token_wait_failure};

    let source = r#"use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

public boundary trait Registrar {
    machine install() reaches none;
}
public machine work<'storage>(
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake + Registrar blocks? terminates? crashes? Trap crashes? Abort {
    Registrar::install();
    blocks? enter(lock);
}
machine enter<'storage>(
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
}
machine main() {}"#;
    let scratch = program::project::stage("irq-token-wait", &[("main.omg", source)]);
    let (ok, report) = program::project::status(&program::project::omega(
        scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "work",
            "--output",
            "work.psi",
            "main.omg",
        ],
    ));
    assert!(ok, "{report}");
    let bytes = std::fs::read(scratch.path().join("work.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("expected work entry")
    };
    let outcome = |program: &terminal_psi::TerminalModule| {
        token_wait_failure(
            program,
            Some(entry.into()),
            ProgressScope::Executable,
            |_| None,
        )
        .map(|failure| failure.cause)
    };
    assert_eq!(outcome(&module), None);

    // Model the installation on the inspected module, without needing a
    // hardware IRQ controller. The callback re-enters the same lock-taking
    // body. Its context argument may alias the interrupted activation's lock.
    let work = module.machine(entry).unwrap();
    let (operation, installer) = work
        .operations()
        .find_map(|operation| match operation.declared_invocation()?.callee {
            TargetMachineCallable::Boundary(boundary) => Some((operation.id, boundary)),
            TargetMachineCallable::Machine(_) => None,
        })
        .expect("registration call");
    let callback = work
        .operations()
        .find_map(|operation| match operation.declared_invocation()?.callee {
            TargetMachineCallable::Machine(target) => module.machine(target)?.declaration.clone(),
            TargetMachineCallable::Boundary(_) => None,
        })
        .expect("lock-taking body");
    let boundary = module.boundary_machine(installer).unwrap();
    let registration = TerminalInstalledInterruptRegistration {
        machine: entry,
        operation,
        installer,
        service: boundary.owning_service.unwrap(),
        registrar_boundary: installer,
        registrar: boundary.owner.clone(),
        registrar_owner: boundary.owner.clone(),
        registrar_application: "Registrar".into(),
        registrar_declaring_application: "Registrar".into(),
        registrar_arguments: vec![],
        registrar_lifetimes: vec![],
        registrar_requirement: "Registrar::install".into(),
        slot_declaration: callback.machine.clone(),
        slot_commitment: callback.contract,
        slot_encoding: vec![],
        callbacks: vec![TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: entry,
            registrar: operation,
            static_machine_ordinal: 0,
            requirement: "enter".into(),
            calling_owner_application: "Registrar".into(),
            boundary: Some(installer),
            published_contract: callback.contract,
            entry_admitted: true,
            body: callback,
        }],
    };
    module
        .interfaces
        .installed_interrupt_registrations
        .push(registration);
    assert!(matches!(
        outcome(&module),
        Some(ProgressFailure::TokenAlias | ProgressFailure::LockOrderCycle)
    ));
}

const GUARD: &str = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;
public boundary trait Device {
    machine write(value: u64) reaches none blocks?;
}
public machine work<'storage>(guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>, remaining: u64)
    reaches |wait_wake|::WaitWake + Device blocks? crashes? Trap crashes? Abort {
    blocks? Device::write(remaining);
    |synchronization|::release::<u64>(move guard);
}
machine main() {}
"#;

#[test]
fn a_guard_permits_blocking_external_io() {
    inspect(GUARD, None);
}

#[test]
fn an_unranked_back_edge_cannot_carry_a_guard() {
    let bounded = GUARD
        .replace(
            "blocks? crashes? Trap",
            "blocks? terminates by remaining crashes? Trap",
        )
        .replace(
            "blocks? Device::write(remaining);",
            "transition remaining == 0u64 { true -> {",
        )
        .replace(
            "release::<u64>(move guard);",
            "release::<u64>(move guard); }, false -> blocks? work(move guard, remaining - 1u64) }",
        );
    inspect(&bounded, None);
    inspect(
        &bounded.replace("terminates by remaining", "terminates?"),
        Some("unranked terminates? back-edge"),
    );
}

#[test]
fn a_recoverable_trap_requires_releasing_the_guard_first() {
    let release = "|synchronization|::release::<u64>(move guard);";
    let risky = "Device::maybe_fail(remaining);";
    let source = GUARD.replace(
        "machine write(value: u64)",
        "machine maybe_fail(value: u64) reaches none crashes? Trap;\n    machine write(value: u64)",
    );
    let after = source.replace(release, &format!("{release}\n    {risky}"));
    inspect(&after, None);
    let before = source.replace(release, &format!("{risky}\n    {release}"));
    inspect(&before, Some("recoverable crash"));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn foreign_write_can_borrow_a_scalar_but_not_a_live_guard() {
    use super::atomic_guard::{BUILD, SOURCE};
    let build = format!("use {{omega}}/language/core/process/external_binding.omg as native;\n{BUILD}").replace(
        "    Build::bind(",
        r#"    Build::bind_native::<|application|::Host::write>(builder, linux_x86_64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "write", version: "GLIBC_2.2.5" },
    });
    Build::bind("#,
    );
    let (before, nested) = SOURCE.split_once("    let inner:").unwrap();
    let (_, after) = nested
        .split_once("|synchronization|::release::<u64>(move inner);")
        .unwrap();
    let scalar = format!("{before}    let word: u32 = 32u32;\n    let written: i64 = blocks? Host::write(1i32, @word, 0u64);{after}")
        .replace(
            "machine exercise",
            r#"public boundary trait Host {
    machine write(descriptor: i32, value: @u32, count: u64) -> i64 reaches none blocks?;
}

machine exercise"#,
        )
        .replacen(
            "reaches |wait_wake|::WaitWake",
            "reaches |wait_wake|::WaitWake + Host",
            2,
        );
    let escape = scalar.replace("machine write(", "machine write<'storage>(")
        .replace("value: @u32", "value: @|synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>")
        .replace("@word,", "@outer,");
    for (source, allowed) in [(&scalar, true), (&escape, false)] {
        let (ok, report) = program::project::check(
            "foreign-guard",
            &[("main.omg", source), ("build.omg", &build)],
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
        if !allowed {
            assert!(report.contains("synchronization token escapes"), "{report}");
        }
    }
}

#[test]
fn an_unverified_callback_cannot_run_with_a_live_guard() {
    let source = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

data Callback = machine() reaches none;
public machine work<'storage>(lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>, callback: Callback)
    reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(lock);
    callback();
    |synchronization|::release::<u64>(move guard);
}
machine main() {}
"#;
    inspect(source, None);
    let blocking = source
        .replace("machine() reaches none;", "machine() reaches none blocks?;")
        .replace("callback();", "blocks? callback();");
    inspect(
        &blocking,
        Some("callback has no checked synchronization contract"),
    );
}
