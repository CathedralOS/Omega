// Local effects are checked at the operation where a token is live.
use super::program;

fn inspect(source: &str, refusal: Option<&str>) {
    let (output, diagnostic) = program::invoke(source, &["psi", "inspect", "--machine", "work"]);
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
public machine work(mask: |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active)
    reaches |assembly|::InterruptControl + Device blocks? crashes? Trap crashes? Abort {
    |interrupt|::InterruptMaskRestore::restore(move mask);
    blocks? Device::write(7u64);
}
machine main() {}
"#;

#[test]
fn blocking_io_requires_restoring_the_mask_first() {
    inspect(MASK, None);
    let restore = "|interrupt|::InterruptMaskRestore::restore(move mask);";
    let masked = MASK.replace(restore, "").replace(
        "blocks? Device::write(7u64);",
        &format!("blocks? Device::write(7u64);\n    {restore}"),
    );
    inspect(&masked, Some("block"));
}

#[test]
fn interrupt_preemption_cannot_reenter_the_interrupted_lock() {
    use semantic_vocabulary::{MachineId, OperationId};
    use terminal_semantics::synchronization::{
        LockOrderSummary, LockSubject, ProgressFailure, check_interrupt_preemption,
    };
    let shared = LockSubject {
        parameter: 0,
        path: vec![],
    };
    let mut interrupted = LockOrderSummary::default();
    interrupted.acquires.push(shared.clone());
    let mut handler = LockOrderSummary::default();
    handler.acquires.push(shared.clone());
    assert_eq!(check_interrupt_preemption(&interrupted, &[&handler]), None);
    interrupted.held_while_unmasked.push((
        shared,
        MachineId::new(1).unwrap(),
        OperationId::new(1).unwrap(),
    ));
    let failure =
        check_interrupt_preemption(&interrupted, &[&handler]).expect("unmasked IRQ self-loop");
    assert_eq!(failure.cause, ProgressFailure::Deadlock);
    handler.acquires[0].parameter = 1;
    assert_eq!(check_interrupt_preemption(&interrupted, &[&handler]), None);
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
        Some("terminat"),
    );
}

#[test]
fn a_recoverable_trap_requires_releasing_the_guard_first() {
    let release = "|synchronization|::release::<u64>(move guard);";
    let risky = "transition remaining == 0u64 { true -> { crash Trap; }, false -> {} }";
    let after = GUARD.replace(release, &format!("{release}\n    {risky}"));
    inspect(&after, None);
    let before = GUARD.replace(release, &format!("{risky}\n    {release}"));
    inspect(&before, Some("crash"));
}

#[test]
fn a_shared_channel_cannot_carry_a_guard() {
    let publish = r#"
    mutable slot: |synchronization|::Slot<u64>;
    mutable stream: |synchronization|::Channel<u64> = |synchronization|::channel::<u64>(@mutable slot);
    blocks? |synchronization|::send::<u64>(@mutable stream.sender, remaining);
    |synchronization|::close::<u64>(move stream.sender);
    |synchronization|::release::<u64>(move guard);"#;
    let scalar = GUARD.replace("|synchronization|::release::<u64>(move guard);", publish);
    let scalar = scalar.replace("blocks? crashes? Trap", "blocks? terminates? crashes? Trap");
    inspect(&scalar, None);
    let escape = publish
        .replace("|synchronization|::release::<u64>(move guard);", "")
        .replace("<u64>", "<|synchronization|::Guard<'storage, u64>>")
        .replace("stream.sender, remaining", "stream.sender, move guard");
    inspect(&scalar.replace(publish, &escape), Some("escape"));
}
