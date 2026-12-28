// End-to-end tests exercising caller-owned fixed activations, suspension
// leases, per-step progress, cooperative task scheduling, and borrow custody
// across source Psi, saved `.psi` replay, and native executables.

#[path = "../../support/declared_exit.rs"]
mod declared_exit;
use declared_exit::project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/calls/run/caller_owned_generators")
}

#[test]
fn the_physical_host_process_matches_the_interpreted_producers() {
    declared_exit::assert_declared_exit(&fixture(), "build.omg");
}

#[test]
fn all_five_hosted_targets_build_fixed_stack_transfer() {
    let fixture = fixture();
    let source = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    let system = "../../../../../source/library/system";
    let system_path = fixture.join(system).canonicalize().unwrap();
    let system_location = project::omega_path_literal(&system_path);
    let build = std::fs::read_to_string(fixture.join("build.omg"))
        .unwrap()
        .replace(system, &system_location);
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = project::check(
            &format!("native-generator-{target}"),
            &[("build.omg", &build), ("main.omg", &source)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "fixed-activation native build failed for {target}:\n{diagnostic}"
        );
    }
}

#[test]
fn interleaved_producers_keep_their_publications_locals_and_cleanup() {
    let fixture = fixture();
    let expected: i32 = std::fs::read_to_string(fixture.join("expected_native_exit.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let scratch = TemporaryDirectory::create("caller-owned-generators-replay", false).unwrap();
    let source_run = scratch.path().join("source");
    assert_psi_exit(&fixture, Path::new("build.omg"), &source_run, expected);

    let artifact = scratch.path().join("generators.psi");
    let output = project::omega(
        &fixture,
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(output.status.success(), "{output:?}");

    let replay = scratch.path().join("replay");
    assert_psi_exit(scratch.path(), &artifact, &replay, expected);
}

fn assert_psi_exit(directory: &Path, program: &Path, _outputs: &Path, expected: i32) {
    let output = project::omega(
        directory,
        &["run", "--target", "linux_x86_64", program.to_str().unwrap()],
    );
    assert_eq!(output.status.code(), Some(expected), "{output:?}");
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "unexpected output from {program:?}: {output:?}"
    );
}

#[test]
fn an_owner_or_answer_permit_cannot_be_used_twice() {
    let source =
        include_str!("../../../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
    for (returned, already_moved) in [
        ("move crossed.owner", "move left_parked"),
        ("move crossed.permit", "move right_item.permit"),
    ] {
        assert_eq!(source.matches(returned).count(), 1);
        let invalid = source.replace(returned, already_moved);
        let (accepted, report) = project::check(
            "duplicated-generator-custody",
            &[("main.omg", &invalid)],
            &["--check", "main.omg"],
        );
        assert!(!accepted, "{report}");
        assert!(
            report.contains("owned storage is used after its value was transferred or consumed"),
            "{report}"
        );
    }
}

#[test]
fn dropping_a_suspended_activation_or_stepping_a_task_is_refused() {
    let source =
        include_str!("../../../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
    // 1. Negative: dropping a parked linear SuspendedActivation without resuming or returning it.
    let drop_parked = format!(
        "{source}\n\
machine drop_parked<'back, 'slot>(ready: Ready<'back, 'slot>) blocks crashes Trap crashes Abort {{\n\
    let _abandoned: Parked<'back, 'slot> = block until_park(move ready);\n\
}}\n"
    );
    let (accepted, report) = project::check(
        "drop-suspended-activation",
        &[("main.omg", &drop_parked)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "dropping a SuspendedActivation must be refused:\n{report}"
    );

    // 2. Negative: Task<T> grants no execution custody and cannot be passed to step_fixed.
    let step_task = format!(
        "{source}\n\
machine step_task(task: |task|::Task<u32>) blocks crashes Trap crashes Abort {{\n\
    let _ = block |activation|::step_fixed::<Work<'_>, u32, produce>(move task);\n\
}}\n"
    );
    let (accepted, report) = project::check(
        "task-cannot-step",
        &[("main.omg", &step_task)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "passing Task<T> to step_fixed must be refused:\n{report}"
    );
}

#[test]
fn borrowed_input_stays_enforced_across_park_in_psi_and_native() {
    let fixture = fixture();
    let system_path = fixture
        .join("../../../../../source/library/system")
        .canonicalize()
        .unwrap();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "borrowed_input_park" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        project::omega_path_literal(&system_path)
    );

    // Positive: producer borrows an input array across a park, reads from it before
    // and after resumption, runs cleanup, and returns the sum of both reads.
    let positive = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/types/option.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

public data Mailbox { item: AtomicU32; full: AtomicU32; }
public MailboxOps satisfies |generator|::Transport<Mailbox, u32> {
    machine publish(box: @Mailbox, item: u32) reaches none {
        box.item.store(item, Publish);
        box.full.store(1u32, Publish);
    }
    machine take(box: @Mailbox) -> |option|::Optional<u32> reaches none {
        let outcome: |option|::Optional<u32> = match box.full.load(Receive) == 1u32 {
            false -> |option|::Optional::None,
            true -> take_full(box)
        };
        outcome
        machine take_full(box: @Mailbox) -> |option|::Optional<u32> reaches none {
            let item: u32 = box.item.load(Receive);
            box.full.store(0u32, Publish);
            |option|::Optional::Some { value: item }
        }
    }
}

data Audit { cleanups: AtomicU32; }
data SliceWork<'slot> {
    input: @'slot [u8; 2];
    emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>;
    audit: @'slot Audit;
}

machine produce_from_input<'slot>(work: SliceWork<'slot>) -> u32
reaches none suspends? {
    let first: u32 = work.input[0] as u32;
    let decision: |generator|::Decision =
        suspends? |generator|::emit::<Mailbox, u32, MailboxOps>(move work.emitter, first);
    let second: u32 = work.input[1] as u32;
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition decision {
        |generator|::Decision::Continue -> first +% second,
        |generator|::Decision::Stop -> first
    }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, SliceWork<'slot>, u32, produce_from_input, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, SliceWork<'slot>, u32, produce_from_input, |task|::ActivationStorage::Fixed>;
data Permit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, |generator|::Decision>;
data Received<'slot> { item: u32; permit: Permit<'slot>; }

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}
machine prepare_input<'back, 'slot>(work: SliceWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<SliceWork<'slot>, u32, produce_from_input, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}
machine until_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed::<SliceWork<'slot>, u32, produce_from_input>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}
machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<SliceWork<'slot>, u32, produce_from_input>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> check_backing(retained, value)
    };
    outcome
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {
        expect(retained.length == 65536u64);
        value
    }
}
machine receive<'slot>(waiting: |generator|::Receiver<'slot, Mailbox, u32, MailboxOps>) -> Received<'slot> crashes? Trap {
    let outcome: Received<'slot> = match |generator|::try_receive::<Mailbox, u32, MailboxOps>(move waiting) {
        |generator|::Reception::Pending { receiver } -> failed(),
        |generator|::Reception::Received { item, permit } -> Received { item: item, permit: move permit }
    };
    outcome
}
machine answer<'back, 'work, 'permit>(parked: Parked<'back, 'work>, allowed: Permit<'permit>, decision: |generator|::Decision)
    -> Ready<'back, 'work> crashes? Trap {
    let outcome: Ready<'back, 'work> = match |activation|::resume::<SliceWork<'work>, u32, |generator|::Decision, produce_from_input, |task|::ActivationStorage::Fixed>(
        move parked, move allowed, decision) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    };
    outcome
}

machine drive<'back, 'slot>(
    input: @'slot [u8; 2],
    slot: @'slot mutable |generator|::Slot<Mailbox>,
    audit: @'slot Audit,
    stack: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let pair: |generator|::Pair<'slot, Mailbox, u32, MailboxOps> =
        |generator|::open::<Mailbox, u32, MailboxOps>(slot);
    let ready: Ready<'back, 'slot> = prepare_input(SliceWork { input: input, emitter: move pair.emitter, audit: audit }, stack);
    let parked: Parked<'back, 'slot> = blocks? until_park(move ready);
    let received: Received<'slot> = receive(move pair.receiver);
    expect(received.item == 19u32 && audit.cleanups.load(Receive) == 0u32);
    let resumed: Ready<'back, 'slot> = answer(move parked, move received.permit, |generator|::Decision::Continue);
    blocks? until_return(move resumed)
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {
    mutable box: Mailbox;
    box.full.store(0u32, Publish);
    box.item.store(0u32, Publish);
    mutable slot: |generator|::Slot<Mailbox> = |generator|::Slot {
        reply: |reply|::ReplySlot { anchor: 0u8 },
        endpoint: move box
    };
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable data_buf: [u8; 2] = [19u8, 23u8];
    mutable stack: [u8; 65536];
    let total: u32 = blocks? drive(@data_buf, @mutable slot, @audit, @mutable stack[..]);
    expect(total == 42u32 && audit.cleanups.load(Receive) == 1u32);
    data_buf[0] = 99u8;
    expect(data_buf[0] == 99u8);
    |process_exit|::ProcessExit::exit_process(42);
}
"#;

    let scratch = TemporaryDirectory::create("borrowed-input-park", false).unwrap();
    std::fs::write(scratch.path().join("build.omg"), &build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), positive).unwrap();
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "42\n").unwrap();
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // Negative twin: mutating the borrowed input buffer while the producer is suspended
    // must be refused (the shared borrow of `data_buf` stays live while `parked` exists).
    let mutate_while_parked = positive.replace(
        "let total: u32 = blocks? drive(@data_buf, @mutable slot, @audit, @mutable stack[..]);",
        "let pair: |generator|::Pair<'_, Mailbox, u32, MailboxOps> = |generator|::open::<Mailbox, u32, MailboxOps>(@mutable slot);\n\
    let ready: Ready<'_, '_> = prepare_input(SliceWork { input: @data_buf, emitter: move pair.emitter, audit: @audit }, @mutable stack[..]);\n\
    let parked: Parked<'_, '_> = blocks? until_park(move ready);\n\
    data_buf[0] = 7u8;\n\
    let received: Received<'_> = receive(move pair.receiver);\n\
    let resumed: Ready<'_, '_> = answer(move parked, move received.permit, |generator|::Decision::Continue);\n\
    let total: u32 = blocks? until_return(move resumed);",
    );
    let (accepted, report) = project::check(
        "mutate-borrowed-input-while-parked",
        &[("main.omg", &mutate_while_parked)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "mutating a borrowed input while the producer is suspended must be refused:\n{report}"
    );
}

fn suspension_lease_program() -> &'static str {
    r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

data Packet { a: u32; b: u32; }
data Audit { cleanups: AtomicU32; }

data SharedReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data SharedPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data MutReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data MutPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::MutableLease, Packet>, |generator|::Decision>;

data LeaseWork<'slot> {
    shared_req: SharedReq<'slot>;
    second_shared_req: SharedReq<'slot>;
    mut_req: MutReq<'slot>;
    audit: @'slot Audit;
}

machine lend_local<'slot>(work: LeaseWork<'slot>) -> u32
reaches none suspends? {
    mutable local: Packet = Packet { a: 17u32, b: 25u32 };
    let secret: u32 = 99u32;
    let first: |generator|::Decision =
        suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.shared_req, @local);
    let mid: |generator|::Decision =
        suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.second_shared_req, @local);
    let second: |generator|::Decision =
        suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move work.mut_req, @mutable local);
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    let bonus: u32 = match first {
        |generator|::Decision::Continue -> 0u32,
        |generator|::Decision::Stop -> 100u32
    };
    let mid_bonus: u32 = match mid {
        |generator|::Decision::Continue -> 0u32,
        |generator|::Decision::Stop -> 50u32
    };
    let check_secret: u32 = match secret == 99u32 {
        true -> 0u32,
        false -> 200u32
    };
    transition second {
        |generator|::Decision::Stop -> local.a +% local.b +% bonus +% mid_bonus +% check_secret,
        |generator|::Decision::Continue -> 1u32
    }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, LeaseWork<'slot>, u32, lend_local, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, LeaseWork<'slot>, u32, lend_local, |task|::ActivationStorage::Fixed>;
data SharedLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>;
data MutLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>;

data Mismatched<'back, 'work, 'wrong> {
    owner: Parked<'back, 'work>;
    permit: SharedPermit<'wrong>;
}

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}
machine prepare_lease<'back, 'slot>(work: LeaseWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<LeaseWork<'slot>, u32, lend_local, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}
machine until_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}
machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> check_backing(retained, value)
    };
    outcome
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {
        expect(retained.length == 65536u64);
        value
    }
}
machine open_shared_mismatch<'back, 'work, 'wrong>(
    parked: Parked<'back, 'work>,
    wrong: SharedPermit<'wrong>
) -> Mismatched<'back, 'work, 'wrong> crashes? Trap {
    let outcome: Mismatched<'back, 'work, 'wrong> = match |activation|::open_lease::<LeaseWork<'work>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move wrong
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> failed(),
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> Mismatched { owner: move owner, permit: move permit }
    };
    outcome
}
machine open_shared<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: SharedPermit<'slot>
) -> SharedLease<'back, 'slot> crashes? Trap {
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}
machine open_mut<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: MutPermit<'slot>
) -> MutLease<'back, 'slot> crashes? Trap {
    let outcome: MutLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine drive<'back, 'slot>(
    shared_slot: @'slot mutable |reply|::ReplySlot,
    second_slot: @'slot mutable |reply|::ReplySlot,
    mut_slot: @'slot mutable |reply|::ReplySlot,
    audit: @'slot Audit,
    stack: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let shared_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let second_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(second_slot);
    let mut_pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);

    let ready: Ready<'back, 'slot> = prepare_lease(
        LeaseWork {
            shared_req: move shared_pair.request,
            second_shared_req: move second_pair.request,
            mut_req: move mut_pair.request,
            audit: audit
        },
        stack
    );
    let parked1: Parked<'back, 'slot> = blocks? until_park(move ready);

    // Mismatched permit must return both owner and permit unchanged without exposing local storage.
    let crossed: Mismatched<'back, 'slot, 'slot> = open_shared_mismatch(move parked1, move second_pair.permit);

    // Shared lease exposes paused local storage read-only; reborrow ends before resume.
    let shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);
    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@shared_lease);
    expect(view.a == 17u32 && view.b == 25u32 && audit.cleanups.load(Receive) == 0u32);
    let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);

    // Second park uses the exact permit returned unchanged from the earlier mismatch.
    let parked_mid: Parked<'back, 'slot> = blocks? until_park(move ready2);
    let mid_lease: SharedLease<'back, 'slot> = open_shared(move parked_mid, move crossed.permit);
    let view_mid: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mid_lease);
    expect(view_mid.a == 17u32 && view_mid.b == 25u32);
    let ready_mut: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mid_lease, |generator|::Decision::Continue);

    // Mutable lease allows exclusive in-place mutation of the published local payload.
    let parked2: Parked<'back, 'slot> = blocks? until_park(move ready_mut);
    mutable mut_lease: MutLease<'back, 'slot> = open_mut(move parked2, move mut_pair.permit);
    let view_mut: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mutable mut_lease);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);

    blocks? until_return(move ready3)
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {
    mutable shared_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable second_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable mut_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable stack: [u8; 65536];
    let total: u32 = blocks? drive(@mutable shared_slot, @mutable second_slot, @mutable mut_slot, @audit, @mutable stack[..]);
    expect(total == 73u32 && audit.cleanups.load(Receive) == 1u32);
    |process_exit|::ProcessExit::exit_process(73);
}
"#
}

#[test]
fn suspension_leases_share_and_mutate_paused_local_storage_in_psi_and_native() {
    let fixture = fixture();
    let system_path = fixture
        .join("../../../../../source/library/system")
        .canonicalize()
        .unwrap();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "suspension_leases" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        project::omega_path_literal(&system_path)
    );

    let program = suspension_lease_program();
    let scratch = TemporaryDirectory::create("suspension-leases", false).unwrap();
    std::fs::write(scratch.path().join("build.omg"), &build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), program).unwrap();
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "73\n").unwrap();

    // 1. Native + Psi agreement on the host.
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // 2. Saved Psi emit + replay agreement.
    let artifact = scratch.path().join("suspension_leases.psi");
    let emitted = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(emitted.status.success(), "{emitted:?}");
    assert_psi_exit(
        scratch.path(),
        &artifact,
        &scratch.path().join("replay"),
        73,
    );

    // 3. Cross-target native builds across all five hosted targets.
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = project::check(
            &format!("native-suspension-lease-{target}"),
            &[("build.omg", &build), ("main.omg", program)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "suspension-lease native build failed for {target}:\n{diagnostic}"
        );
    }
}

#[test]
fn suspension_lease_reborrows_block_acknowledgment_and_conflicting_access() {
    let base = suspension_lease_program();

    // 1. Acknowledging while a shared reborrow is still live must be refused.
    let ack_during_shared_reborrow = base.replace(
        "expect(view.a == 17u32 && view.b == 25u32 && audit.cleanups.load(Receive) == 0u32);\n    let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);",
        "let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);\n    expect(view.a == 17u32);",
    );
    let (accepted, report) = project::check(
        "ack-during-shared-reborrow",
        &[("main.omg", &ack_during_shared_reborrow)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "acknowledging a suspension lease while a shared reborrow lives must be refused:\n{report}"
    );

    // 2. Acknowledging while a mutable reborrow is still live must be refused.
    let ack_during_mut_reborrow = base.replace(
        "view_mut.a = 30u32;\n    view_mut.b = 43u32;\n    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);",
        "let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);\n    view_mut.a = 30u32;",
    );
    let (accepted, report) = project::check(
        "ack-during-mut-reborrow",
        &[("main.omg", &ack_during_mut_reborrow)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "acknowledging a suspension lease while a mutable reborrow lives must be refused:\n{report}"
    );

    // 3. Conflicting mutable + shared reborrows on the same mutable lease must be refused.
    let conflicting_reborrows = base.replace(
        "view_mut.a = 30u32;\n    view_mut.b = 43u32;",
        "let view_alias: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mut_lease);\n    view_mut.a = view_alias.b;\n    view_mut.b = 43u32;",
    );
    let (accepted, report) = project::check(
        "conflicting-lease-reborrows",
        &[("main.omg", &conflicting_reborrows)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "overlapping mutable and shared reborrows of a suspension lease must be refused:\n{report}"
    );

    // 4. Calling get_mutable on a SharedLease must be refused.
    let mutate_shared_lease = base.replace(
        "let shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);\n    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@shared_lease);",
        "mutable shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);\n    let view: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mutable shared_lease);",
    );
    let (accepted, report) = project::check(
        "mutate-shared-lease",
        &[("main.omg", &mutate_shared_lease)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "calling get_mutable on a SharedLease must be refused:\n{report}"
    );

    // 5. Dropping an unacknowledged linear SuspensionLease must be refused.
    let drop_lease = format!(
        "{base}\n\
machine abandon_lease<'back, 'slot>(parked: Parked<'back, 'slot>, permit: SharedPermit<'slot>) crashes? Trap {{\n\
    let _abandoned: SharedLease<'back, 'slot> = open_shared(move parked, move permit);\n\
}}\n"
    );
    let (accepted, report) = project::check(
        "drop-suspension-lease",
        &[("main.omg", &drop_lease)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "dropping a linear SuspensionLease without resuming must be refused:\n{report}"
    );
}

fn per_step_progress_program() -> &'static str {
    r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

data Audit { emitted: AtomicU32; cleanups: AtomicU32; last_item: AtomicU32; }

data Request<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, |generator|::Decision>;
data Permit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, |generator|::Decision>;

data TenRequests<'slot> {
    r0: Request<'slot>; r1: Request<'slot>; r2: Request<'slot>; r3: Request<'slot>; r4: Request<'slot>;
    r5: Request<'slot>; r6: Request<'slot>; r7: Request<'slot>; r8: Request<'slot>; r9: Request<'slot>;
}

machine emit_step<'slot>(
    req: Request<'slot>,
    audit: @'slot Audit,
    next_value: u32
) -> |generator|::Decision reaches none suspends? {
    audit.last_item.store(next_value, Publish);
    audit.emitted.store(audit.emitted.load(Receive) +% 1u32, Publish);
    suspends? |activation|::park::<|generator|::Decision>(move req)
}

data StreamWork<'slot> {
    requests: TenRequests<'slot>;
    audit: @'slot Audit;
}

machine finish_stream<'slot>(audit: @'slot Audit, last: u32) -> u32 reaches none {
    audit.cleanups.store(audit.cleanups.load(Receive) +% 1u32, Publish);
    last
}

// Emits 10 items, stopping cleanly and running cleanup on Decision::Stop.
// Declares `terminates?` to demonstrate that `step_fixed_progress` proves
// per-step progress even when the worker opts out of whole-machine termination.
machine stream_worker<'slot>(work: StreamWork<'slot>) -> u32 reaches none suspends? terminates? {
    let _d0: |generator|::Decision = suspends? emit_step(move work.requests.r0, work.audit, 1u32);
    let _d1: |generator|::Decision = suspends? emit_step(move work.requests.r1, work.audit, 2u32);
    let _d2: |generator|::Decision = suspends? emit_step(move work.requests.r2, work.audit, 3u32);
    let _d3: |generator|::Decision = suspends? emit_step(move work.requests.r3, work.audit, 4u32);
    let _d4: |generator|::Decision = suspends? emit_step(move work.requests.r4, work.audit, 5u32);
    let _d5: |generator|::Decision = suspends? emit_step(move work.requests.r5, work.audit, 6u32);
    let _d6: |generator|::Decision = suspends? emit_step(move work.requests.r6, work.audit, 7u32);
    let _d7: |generator|::Decision = suspends? emit_step(move work.requests.r7, work.audit, 8u32);
    let _d8: |generator|::Decision = suspends? emit_step(move work.requests.r8, work.audit, 9u32);
    let d9: |generator|::Decision = suspends? emit_step(move work.requests.r9, work.audit, 10u32);
    transition d9 {
        |generator|::Decision::Continue -> finish_stream(work.audit, 11u32),
        |generator|::Decision::Stop -> finish_stream(work.audit, 10u32)
    }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, StreamWork<'slot>, u32, stream_worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, StreamWork<'slot>, u32, stream_worker, |task|::ActivationStorage::Fixed>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

// Notice: NO `terminates?` on `step_to_park`, `step_to_return`, `drive_one`,
// `run_ten`, or `main`! `step_fixed_progress` proves per-step progress for
// the cyclic `stream_worker`.
machine step_to_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot>
blocks? crashes? Trap crashes? Abort {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed_progress::<StreamWork<'slot>, u32, stream_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine step_to_return<'back, 'slot>(ready: Ready<'back, 'slot>, mark: u8) -> u32
blocks? crashes? Trap crashes? Abort {
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<StreamWork<'slot>, u32, stream_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> mark_back(retained, value, mark)
    };
    outcome
    machine mark_back(retained: @mutable [u8], value: u32, mark: u8) -> u32 crashes? Trap {
        transition retained.length >= 1u64 {
            true -> write(retained, value, mark),
            false -> failed()
        }
        machine write(retained: @mutable [u8], value: u32, mark: u8) -> u32 requires retained.length >= 1u64 {
            retained[0] = mark;
            value
        }
    }
}

machine answer_stream<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: Permit<'slot>,
    reply: |generator|::Decision
) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::resume::<StreamWork<'slot>, u32, |generator|::Decision, stream_worker, |task|::ActivationStorage::Fixed>(
        move parked, move allowed, reply
    ) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    };
    outcome
}

data StepOut<'back, 'slot> {
    ready: Ready<'back, 'slot>;
    sum: u32;
}

machine pull_continue<'back, 'slot>(
    ready: Ready<'back, 'slot>,
    allowed: Permit<'slot>,
    audit: @'slot Audit,
    acc: u32
) -> StepOut<'back, 'slot> blocks? crashes? Trap crashes? Abort {
    let parked: Parked<'back, 'slot> = blocks? step_to_park(move ready);
    let item: u32 = audit.last_item.load(Receive);
    let next_ready: Ready<'back, 'slot> = answer_stream(move parked, move allowed, |generator|::Decision::Continue);
    StepOut { ready: move next_ready, sum: acc +% item }
}

machine pull_stop<'back, 'slot>(
    ready: Ready<'back, 'slot>,
    allowed: Permit<'slot>,
    audit: @'slot Audit,
    acc: u32
) -> u32 blocks? crashes? Trap crashes? Abort {
    let parked: Parked<'back, 'slot> = blocks? step_to_park(move ready);
    let item: u32 = audit.last_item.load(Receive);
    let closing: Ready<'back, 'slot> = answer_stream(move parked, move allowed, |generator|::Decision::Stop);
    let last: u32 = blocks? step_to_return(move closing, 77u8);
    expect(last == 10u32);
    acc +% item
}

data TenSlots {
    s0: |reply|::ReplySlot; s1: |reply|::ReplySlot; s2: |reply|::ReplySlot; s3: |reply|::ReplySlot; s4: |reply|::ReplySlot;
    s5: |reply|::ReplySlot; s6: |reply|::ReplySlot; s7: |reply|::ReplySlot; s8: |reply|::ReplySlot; s9: |reply|::ReplySlot;
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort {
    mutable slots: TenSlots = TenSlots {
        s0: |reply|::ReplySlot { anchor: 0u8 }, s1: |reply|::ReplySlot { anchor: 0u8 },
        s2: |reply|::ReplySlot { anchor: 0u8 }, s3: |reply|::ReplySlot { anchor: 0u8 },
        s4: |reply|::ReplySlot { anchor: 0u8 }, s5: |reply|::ReplySlot { anchor: 0u8 },
        s6: |reply|::ReplySlot { anchor: 0u8 }, s7: |reply|::ReplySlot { anchor: 0u8 },
        s8: |reply|::ReplySlot { anchor: 0u8 }, s9: |reply|::ReplySlot { anchor: 0u8 }
    };
    mutable audit: Audit;
    audit.emitted.store(0u32, Publish);
    audit.cleanups.store(0u32, Publish);
    audit.last_item.store(0u32, Publish);
    mutable stack: [u8; 65536];
    let total: u32 = blocks? run_ten(@mutable slots, @audit, @mutable stack[..]);
    // Sum of 1..=10 is 55; cleanup ran once; backing was settled with mark 77.
    expect(total == 55u32);
    expect(audit.emitted.load(Receive) == 10u32);
    expect(audit.cleanups.load(Receive) == 1u32);
    expect(stack[0] == 77u8);
    |process_exit|::ProcessExit::exit_process(73);
}

machine prepare_stream<'back, 'slot>(
    work: StreamWork<'slot>,
    backing: @'back mutable [u8]
) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<StreamWork<'slot>, u32, stream_worker, |task|::ActivationStorage::Fixed>(
        move work,
        backing
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine run_ten<'back, 'slot>(
    slots: @'slot mutable TenSlots,
    audit: @'slot Audit,
    stack: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort {
    let p0: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s0);
    let p1: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s1);
    let p2: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s2);
    let p3: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s3);
    let p4: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s4);
    let p5: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s5);
    let p6: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s6);
    let p7: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s7);
    let p8: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s8);
    let p9: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s9);
    let batch: TenRequests<'slot> = TenRequests {
        r0: move p0.request, r1: move p1.request, r2: move p2.request, r3: move p3.request,
        r4: move p4.request, r5: move p5.request, r6: move p6.request, r7: move p7.request,
        r8: move p8.request, r9: move p9.request
    };
    let ready: Ready<'back, 'slot> = prepare_stream(
        StreamWork { requests: move batch, audit: audit },
        stack
    );
    let o0: StepOut<'back, 'slot> = blocks? pull_continue(move ready, move p0.permit, audit, 0u32);
    let o1: StepOut<'back, 'slot> = blocks? pull_continue(move o0.ready, move p1.permit, audit, o0.sum);
    let o2: StepOut<'back, 'slot> = blocks? pull_continue(move o1.ready, move p2.permit, audit, o1.sum);
    let o3: StepOut<'back, 'slot> = blocks? pull_continue(move o2.ready, move p3.permit, audit, o2.sum);
    let o4: StepOut<'back, 'slot> = blocks? pull_continue(move o3.ready, move p4.permit, audit, o3.sum);
    let o5: StepOut<'back, 'slot> = blocks? pull_continue(move o4.ready, move p5.permit, audit, o4.sum);
    let o6: StepOut<'back, 'slot> = blocks? pull_continue(move o5.ready, move p6.permit, audit, o5.sum);
    let o7: StepOut<'back, 'slot> = blocks? pull_continue(move o6.ready, move p7.permit, audit, o6.sum);
    let o8: StepOut<'back, 'slot> = blocks? pull_continue(move o7.ready, move p8.permit, audit, o7.sum);
    blocks? pull_stop(move o8.ready, move p9.permit, audit, o8.sum)
}
"#
}

#[test]
fn per_step_progress_runs_cyclic_generator_and_stops_after_ten_items() {
    let fixture = fixture();
    let system_path = fixture
        .join("../../../../../source/library/system")
        .canonicalize()
        .unwrap();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "per_step_progress" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        project::omega_path_literal(&system_path)
    );

    let program = per_step_progress_program();
    let scratch = TemporaryDirectory::create("per-step-progress", false).unwrap();
    std::fs::write(scratch.path().join("build.omg"), &build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), program).unwrap();
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "73\n").unwrap();

    // 1. Native + Psi agreement on the host.
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // 2. Saved Psi emit + replay agreement.
    let artifact = scratch.path().join("per_step_progress.psi");
    let emitted = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(emitted.status.success(), "{emitted:?}");
    assert_psi_exit(
        scratch.path(),
        &artifact,
        &scratch.path().join("replay"),
        73,
    );

    // 3. Cross-target native builds across all five hosted targets.
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = project::check(
            &format!("native-per-step-progress-{target}"),
            &[("build.omg", &build), ("main.omg", program)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "per-step-progress native build failed for {target}:\n{diagnostic}"
        );
    }
}

#[test]
fn per_step_progress_refuses_unranked_park_free_cycles() {
    // 1. Direct unranked park-free recursive worker must be refused by step_fixed_progress.
    let spin_worker = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/task.omg;

machine spin(n: u32) -> u32 reaches none terminates? {
    spin(n +% 1u32)
}

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }

machine run_spin<'back>(stack: @'back mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort {
    let ready: |activation|::ReadyActivation<'back, u32, u32, spin, |task|::ActivationStorage::Fixed> =
        match |activation|::prepare::<u32, u32, spin, |task|::ActivationStorage::Fixed>(1u32, stack) {
            |activation|::ActivationPreparation::Ready { owner } -> move owner,
            |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
        };
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<u32, u32, spin>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

public machine main() blocks? crashes? Trap crashes? Abort {
    mutable stack: [u8; 65536];
    let _v: u32 = blocks? run_spin(@mutable stack[..]);
}
"#;
    let (accepted, report) = project::check(
        "spin-worker-per-step-progress",
        &[("main.omg", spin_worker)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted && report.contains("per-step progress is not proved"),
        "park-free spin worker must be refused by step_fixed_progress:\n{report}"
    );

    // 2. Conditional park where the non-parking branch loops must be refused.
    let conditional_spin = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

data Work<'slot> {
    flag: u32;
    request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>;
}

machine maybe_park<'slot>(work: Work<'slot>) -> u32 reaches none suspends? terminates? {
    transition work.flag == 0u32 {
        true -> park_once(move work),
        false -> spin_without_parking(move work)
    }
    machine park_once<'slot>(work: Work<'slot>) -> u32 reaches none suspends? {
        suspends? |activation|::park::<u32>(move work.request)
    }
    machine spin_without_parking<'slot>(work: Work<'slot>) -> u32 reaches none suspends? terminates? {
        suspends? maybe_park(move work)
    }
}

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }

machine run_maybe<'back, 'slot>(
    slot: @'slot mutable |reply|::ReplySlot,
    stack: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort {
    let pair: |reply|::ReplyPair<'slot, u32> = |reply|::new_reply_pair::<u32>(slot);
    let ready: |activation|::ReadyActivation<'back, Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed> =
        match |activation|::prepare::<Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed>(
            Work { flag: 1u32, request: move pair.request },
            stack
        ) {
            |activation|::ActivationPreparation::Ready { owner } -> move owner,
            |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
        };
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<Work<'slot>, u32, maybe_park>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> finish(move pair.permit, value),
        |activation|::ActivationStep::Parked { owner } -> finish_parked(move owner, move pair.permit)
    };
    outcome
    machine finish<'slot>(permit: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>, value: u32) -> u32 crashes? Trap {
        failed()
    }
    machine finish_parked<'back, 'slot>(
        owner: |activation|::SuspendedActivation<'back, Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed>,
        permit: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>
    ) -> u32 crashes? Trap {
        failed()
    }
}

public machine main() blocks? crashes? Trap crashes? Abort {
    mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable stack: [u8; 65536];
    let _v: u32 = blocks? run_maybe(@mutable slot, @mutable stack[..]);
}
"#;
    let (accepted, report) = project::check(
        "conditional-spin-per-step-progress",
        &[("main.omg", conditional_spin)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted && report.contains("per-step progress is not proved"),
        "conditional park with a park-free cycle must be refused by step_fixed_progress:\n{report}"
    );
}

fn cooperative_task_scheduler_program() -> &'static str {
    r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/task_scheduler.omg;

data Audit { steps: AtomicU32; cleanups: AtomicU32; cancelled: AtomicU32; }

data TaskJob<'slot> {
    seed: u32;
    yield_point: |task_scheduler|::YieldPoint<'slot>;
    audit: @'slot Audit;
}

machine coop_worker<'slot>(job: TaskJob<'slot>) -> u32
reaches none suspends? {
    job.audit.steps.store(job.audit.steps.load(Receive) +% 1u32, Publish);
    let partial: u32 = job.seed *% 4u32 +% 3u32;
    let control: |task_scheduler|::TaskControl =
        suspends? |task_scheduler|::yield_now(move job.yield_point);
    job.audit.cleanups.store(job.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition control {
        |task_scheduler|::TaskControl::Continue -> partial +% 10u32,
        |task_scheduler|::TaskControl::Cancel -> record_cancel(job.audit)
    }
    machine record_cancel<'slot>(audit: @'slot Audit) -> u32 reaches none {
        audit.cancelled.store(1u32, Publish);
        0u32
    }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, TaskJob<'slot>, u32, coop_worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, TaskJob<'slot>, u32, coop_worker, |task|::ActivationStorage::Fixed>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

machine recover_rejected<'slot>(
    job: TaskJob<'slot>,
    short: @mutable [u8]
) -> TaskJob<'slot> crashes? Trap {
    let outcome: TaskJob<'slot> = match |activation|::prepare::<TaskJob<'slot>, u32, coop_worker, |task|::ActivationStorage::Fixed>(
        move job,
        short
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> failed(),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> verify_rejection(move arguments, retained)
    };
    outcome
    machine verify_rejection<'slot>(
        job: TaskJob<'slot>,
        retained: @mutable [u8]
    ) -> TaskJob<'slot> crashes? Trap {
        transition retained.length == 2u64 {
            true -> mark(move job, retained),
            false -> failed()
        }
        machine mark<'slot>(
            job: TaskJob<'slot>,
            retained: @mutable [u8]
        ) -> TaskJob<'slot> requires retained.length == 2u64 crashes? Trap {
            expect(retained[0] == 11u8);
            retained[1] = 99u8;
            move job
        }
    }
}

machine start_checked<'back, 'slot>(
    job: TaskJob<'slot>,
    backing: @'back mutable [u8]
) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<TaskJob<'slot>, u32, coop_worker, |task|::ActivationStorage::Fixed>(
        move job,
        backing
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot>
blocks? crashes? Trap crashes? Abort {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed_progress::<TaskJob<'slot>, u32, coop_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine step_finish<'back, 'slot>(ready: Ready<'back, 'slot>, audit: @'slot Audit, mark: u8) -> |task|::TaskOutcome<u32>
blocks? crashes? Trap crashes? Abort {
    let outcome: |task|::TaskOutcome<u32> = match blocks? |activation|::step_fixed_progress::<TaskJob<'slot>, u32, coop_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> settle_backing(retained, audit, value, mark)
    };
    outcome
    machine settle_backing<'slot>(
        retained: @mutable [u8],
        audit: @'slot Audit,
        value: u32,
        mark: u8
    ) -> |task|::TaskOutcome<u32> crashes? Trap {
        transition retained.length >= 1u64 {
            true -> finish(retained, audit, value, mark),
            false -> failed()
        }
        machine finish<'slot>(
            retained: @mutable [u8],
            audit: @'slot Audit,
            value: u32,
            mark: u8
        ) -> |task|::TaskOutcome<u32> requires retained.length >= 1u64 {
            retained[0] = mark;
            let outcome: |task|::TaskOutcome<u32> = match audit.cancelled.load(Receive) == 0u32 {
                true -> |task|::TaskOutcome::Returned { value: value },
                false -> |task|::TaskOutcome::Cancelled
            };
            outcome
        }
    }
}

machine resume_task<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: |task_scheduler|::ResumePermit<'slot>
) -> Ready<'back, 'slot> crashes? Trap {
    let decision: |task_scheduler|::TaskControl = |task_scheduler|::pending_control(@allowed);
    let outcome: Ready<'back, 'slot> = match |activation|::resume::<TaskJob<'slot>, u32, |task_scheduler|::TaskControl, coop_worker, |task|::ActivationStorage::Fixed>(
        move parked,
        move allowed.permit,
        decision
    ) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    };
    outcome
}

machine run_round_robin<'a_back, 'b_back, 'a_slot, 'b_slot>(
    slot_a: @'a_slot mutable |task_scheduler|::TaskSlot,
    slot_b: @'b_slot mutable |task_scheduler|::TaskSlot,
    audit_a: @'a_slot Audit,
    audit_b: @'b_slot Audit,
    stack_a: @'a_back mutable [u8],
    stack_b: @'b_back mutable [u8]
) blocks? crashes? Trap crashes? Abort {
    let ch_a: |task_scheduler|::TaskChannel<'a_slot> = |task_scheduler|::open_channel(slot_a);
    let ch_b: |task_scheduler|::TaskChannel<'b_slot> = |task_scheduler|::open_channel(slot_b);

    // 1. Transactional start with undersized backing returns job + backing untouched.
    mutable tiny: [u8; 2] = [11u8, 22u8];
    let job_a: TaskJob<'a_slot> = recover_rejected(
        TaskJob { seed: 5u32, yield_point: move ch_a.yield_point, audit: audit_a },
        @mutable tiny[..]
    );
    expect(tiny[0] == 11u8 && tiny[1] == 99u8);

    // 2. Start both tasks on real retained stacks.
    let ready_a: Ready<'a_back, 'a_slot> = start_checked(move job_a, stack_a);
    let ready_b: Ready<'b_back, 'b_slot> = start_checked(
        TaskJob { seed: 9u32, yield_point: move ch_b.yield_point, audit: audit_b },
        stack_b
    );

    // 3. Round-robin step 1: both tasks run until their yield point.
    let parked_a: Parked<'a_back, 'a_slot> = blocks? step_park(move ready_a);
    let parked_b: Parked<'b_back, 'b_slot> = blocks? step_park(move ready_b);
    expect(audit_a.steps.load(Receive) == 1u32 && audit_b.steps.load(Receive) == 1u32);
    expect(audit_a.cleanups.load(Receive) == 0u32 && audit_b.cleanups.load(Receive) == 0u32);

    // 4. Request cooperative cancellation on task B; resume both round-robin.
    |task_scheduler|::request_cancel(@ch_b.permit);
    let next_a: Ready<'a_back, 'a_slot> = resume_task(move parked_a, move ch_a.permit);
    let next_b: Ready<'b_back, 'b_slot> = resume_task(move parked_b, move ch_b.permit);

    let outcome_a: |task|::TaskOutcome<u32> = blocks? step_finish(move next_a, audit_a, 44u8);
    let outcome_b: |task|::TaskOutcome<u32> = blocks? step_finish(move next_b, audit_b, 55u8);
    expect(audit_a.cleanups.load(Receive) == 1u32 && audit_b.cleanups.load(Receive) == 1u32);

    let a_val: u32 = match outcome_a {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Cancelled -> 0u32,
        |task|::TaskOutcome::Failed { receipt } -> 0u32
    };
    expect(a_val == 33u32);
    let b_cancelled: bool8 = match outcome_b {
        |task|::TaskOutcome::Cancelled -> true,
        |task|::TaskOutcome::Returned { value } -> false,
        |task|::TaskOutcome::Failed { receipt } -> false
    };
    expect(b_cancelled);
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort {
    mutable slot_a: |task_scheduler|::TaskSlot = |task_scheduler|::empty_slot();
    mutable slot_b: |task_scheduler|::TaskSlot = |task_scheduler|::empty_slot();
    mutable audit_a: Audit;
    mutable audit_b: Audit;
    audit_a.steps.store(0u32, Publish);
    audit_a.cleanups.store(0u32, Publish);
    audit_a.cancelled.store(0u32, Publish);
    audit_b.steps.store(0u32, Publish);
    audit_b.cleanups.store(0u32, Publish);
    audit_b.cancelled.store(0u32, Publish);
    mutable stack_a: [u8; 65536];
    mutable stack_b: [u8; 65536];
    blocks? run_round_robin(@mutable slot_a, @mutable slot_b, @audit_a, @audit_b, @mutable stack_a[..], @mutable stack_b[..]);
    expect(stack_a[0] == 44u8 && stack_b[0] == 55u8);
    |process_exit|::ProcessExit::exit_process(73);
}
"#
}

#[test]
fn cooperative_task_scheduler_interleaves_and_cancels_in_psi_and_native() {
    let fixture = fixture();
    let system_path = fixture
        .join("../../../../../source/library/system")
        .canonicalize()
        .unwrap();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "coop_task_scheduler" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        project::omega_path_literal(&system_path)
    );

    let program = cooperative_task_scheduler_program();
    let scratch = TemporaryDirectory::create("coop-task-scheduler", false).unwrap();
    std::fs::write(scratch.path().join("build.omg"), &build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), program).unwrap();
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "73\n").unwrap();

    // 1. Native + Psi agreement on the host.
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // 2. Saved Psi emit + replay agreement.
    let artifact = scratch.path().join("coop_task_scheduler.psi");
    let emitted = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(emitted.status.success(), "{emitted:?}");
    assert_psi_exit(
        scratch.path(),
        &artifact,
        &scratch.path().join("replay"),
        73,
    );

    // 3. Cross-target native builds across all five hosted targets.
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = project::check(
            &format!("native-coop-task-scheduler-{target}"),
            &[("build.omg", &build), ("main.omg", program)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "cooperative task scheduler native build failed for {target}:\n{diagnostic}"
        );
    }
}

#[test]
fn mutable_loans_and_nested_reborrows_stay_valid_across_park_in_psi_and_native() {
    let fixture = fixture();
    let system_path = fixture
        .join("../../../../../source/library/system")
        .canonicalize()
        .unwrap();
    let system_text = project::omega_path_literal(&system_path);
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "mutable_loans_park" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{system_text}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    );

    // Positive: activation holds an exclusive `@mutable Counter` input across a
    // nested suspending helper (`run_worker -> accumulate_step -> emit`), while
    // keeping a local multi-hop field reborrow (`outer -> r1 -> r2`) and an
    // aggregate-carried mutable borrow (`Holder { target }`) live across park,
    // settling cleanly on both `Continue` completion and `Stop` cancellation.
    let positive = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/types/option.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

public data Mailbox { item: AtomicU32; full: AtomicU32; }
public MailboxOps satisfies |generator|::Transport<Mailbox, u32> {
    machine publish(box: @Mailbox, item: u32) reaches none {
        box.item.store(item, Publish);
        box.full.store(1u32, Publish);
    }
    machine take(box: @Mailbox) -> |option|::Optional<u32> reaches none {
        let outcome: |option|::Optional<u32> = match box.full.load(Receive) == 1u32 {
            false -> |option|::Optional::None,
            true -> take_full(box)
        };
        outcome
        machine take_full(box: @Mailbox) -> |option|::Optional<u32> reaches none {
            let item: u32 = box.item.load(Receive);
            box.full.store(0u32, Publish);
            |option|::Optional::Some { value: item }
        }
    }
}

data Counter { value: u32; }
data Inner { mark: u32; }
data Outer { inner: Inner; }
data Holder<'a> { target: @'a mutable u32; }
data Audit { cleanups: AtomicU32; }

data MutWork<'slot> {
    counter: @'slot mutable Counter;
    emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>;
    audit: @'slot Audit;
}

machine accumulate_step<'slot>(
    counter: @'slot mutable Counter,
    emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>,
    delta: u32
) -> |generator|::Decision reaches none suspends? {
    mutable outer: Outer = Outer { inner: Inner { mark: delta } };
    let r1: @mutable Outer = @mutable outer;
    let r2: @mutable u32 = @mutable r1.inner.mark;
    mutable acc: u32 = counter.value;
    let holder: Holder = Holder { target: @mutable acc };
    counter.value = counter.value +% delta;
    let decision: |generator|::Decision =
        suspends? |generator|::emit::<Mailbox, u32, MailboxOps>(move emitter, counter.value);
    $r2 = $r2 +% 3u32;
    $holder.target = $holder.target +% $r2;
    counter.value = counter.value +% $holder.target;
    decision
}

machine run_worker<'slot>(work: MutWork<'slot>) -> u32
reaches none suspends? {
    let decision: |generator|::Decision =
        suspends? accumulate_step(work.counter, move work.emitter, 4u32);
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition decision {
        |generator|::Decision::Continue -> work.counter.value +% 10u32,
        |generator|::Decision::Stop -> work.counter.value
    }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, MutWork<'slot>, u32, run_worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, MutWork<'slot>, u32, run_worker, |task|::ActivationStorage::Fixed>;
data Permit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, |generator|::Decision>;
data Received<'slot> { item: u32; permit: Permit<'slot>; }

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}
machine prepare_work<'back, 'slot>(work: MutWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<MutWork<'slot>, u32, run_worker, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}
machine until_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed::<MutWork<'slot>, u32, run_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}
machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<MutWork<'slot>, u32, run_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> check_backing(retained, value)
    };
    outcome
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {
        expect(retained.length == 65536u64);
        value
    }
}
machine receive<'slot>(waiting: |generator|::Receiver<'slot, Mailbox, u32, MailboxOps>) -> Received<'slot> crashes? Trap {
    let outcome: Received<'slot> = match |generator|::try_receive::<Mailbox, u32, MailboxOps>(move waiting) {
        |generator|::Reception::Pending { receiver } -> failed(),
        |generator|::Reception::Received { item, permit } -> Received { item: item, permit: move permit }
    };
    outcome
}
machine answer<'back, 'work, 'permit>(parked: Parked<'back, 'work>, allowed: Permit<'permit>, decision: |generator|::Decision)
    -> Ready<'back, 'work> crashes? Trap {
    let outcome: Ready<'back, 'work> = match |activation|::resume::<MutWork<'work>, u32, |generator|::Decision, run_worker, |task|::ActivationStorage::Fixed>(
        move parked, move allowed, decision) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    };
    outcome
}

machine drive_once<'back, 'slot>(
    counter: @'slot mutable Counter,
    slot: @'slot mutable |generator|::Slot<Mailbox>,
    audit: @'slot Audit,
    stack: @'back mutable [u8],
    decision: |generator|::Decision,
    expected_emit: u32,
    expected_cleanups_before: u32
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let pair: |generator|::Pair<'slot, Mailbox, u32, MailboxOps> =
        |generator|::open::<Mailbox, u32, MailboxOps>(slot);
    let ready: Ready<'back, 'slot> = prepare_work(
        MutWork { counter: counter, emitter: move pair.emitter, audit: audit },
        stack
    );
    let parked: Parked<'back, 'slot> = blocks? until_park(move ready);
    let received: Received<'slot> = receive(move pair.receiver);
    expect(received.item == expected_emit && audit.cleanups.load(Receive) == expected_cleanups_before);
    let resumed: Ready<'back, 'slot> = answer(move parked, move received.permit, decision);
    blocks? until_return(move resumed)
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {
    mutable box: Mailbox;
    box.full.store(0u32, Publish);
    box.item.store(0u32, Publish);
    mutable slot: |generator|::Slot<Mailbox> = |generator|::Slot {
        reply: |reply|::ReplySlot { anchor: 0u8 },
        endpoint: move box
    };
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable counter: Counter = Counter { value: 1u32 };
    mutable stack: [u8; 65536];

    // Run 1 (Continue): init=1, emit=5, r2=7, holder=8, counter=13, return=23
    let first: u32 = blocks? drive_once(@mutable counter, @mutable slot, @audit, @mutable stack[..], |generator|::Decision::Continue, 5u32, 0u32);
    expect(first == 23u32);
    expect(counter.value == 13u32);
    expect(audit.cleanups.load(Receive) == 1u32);

    // Run 2 (Stop / cancellation): init=13, emit=17, r2=7, holder=20, counter=37, return=37
    let second: u32 = blocks? drive_once(@mutable counter, @mutable slot, @audit, @mutable stack[..], |generator|::Decision::Stop, 17u32, 1u32);
    expect(second == 37u32);
    expect(counter.value == 37u32);
    expect(audit.cleanups.load(Receive) == 2u32);

    counter.value = 100u32;
    expect(counter.value == 100u32);
    |process_exit|::ProcessExit::exit_process(60);
}
"#;

    let scratch = TemporaryDirectory::create("mutable-loans-park", false).unwrap();
    std::fs::write(scratch.path().join("build.omg"), &build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), positive).unwrap();
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "60\n").unwrap();
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // Negative twin 1: caller reading an exclusively borrowed `@mutable Counter`
    // while the activation is parked must be refused (exclusive stays exclusive).
    let read_while_parked = positive.replace(
        "let first: u32 = blocks? drive_once(@mutable counter, @mutable slot, @audit, @mutable stack[..], |generator|::Decision::Continue, 5u32, 0u32);",
        "let pair: |generator|::Pair<'_, Mailbox, u32, MailboxOps> = |generator|::open::<Mailbox, u32, MailboxOps>(@mutable slot);\n\
    let ready: Ready<'_, '_> = prepare_work(MutWork { counter: @mutable counter, emitter: move pair.emitter, audit: @audit }, @mutable stack[..]);\n\
    let parked: Parked<'_, '_> = blocks? until_park(move ready);\n\
    let peek: u32 = counter.value;\n\
    let received: Received<'_> = receive(move pair.receiver);\n\
    let resumed: Ready<'_, '_> = answer(move parked, move received.permit, |generator|::Decision::Continue);\n\
    let first: u32 = blocks? until_return(move resumed) +% peek;",
    );
    let (accepted, report) = project::check(
        "read-mut-borrowed-while-parked",
        &[("main.omg", &read_while_parked)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "reading an exclusively borrowed input while parked must be refused:\n{report}"
    );

    // Negative twin 2: caller writing to an exclusively borrowed `@mutable Counter`
    // while the activation is parked must be refused.
    let write_while_parked = read_while_parked.replace(
        "let peek: u32 = counter.value;",
        "counter.value = 99u32;\n    let peek: u32 = 0u32;",
    );
    let (accepted, report) = project::check(
        "write-mut-borrowed-while-parked",
        &[("main.omg", &write_while_parked)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "writing an exclusively borrowed input while parked must be refused:\n{report}"
    );

    // Negative twin 3: reading `outer.inner.mark` while multi-hop reborrow `r2`
    // is live across `emit` inside `accumulate_step` must be refused.
    let conflict_reborrow = positive.replace(
        "counter.value = counter.value +% delta;",
        "counter.value = counter.value +% outer.inner.mark;",
    );
    let (accepted, report) = project::check(
        "conflict-local-reborrow-across-park",
        &[("main.omg", &conflict_reborrow)],
        &["--check", "main.omg"],
    );
    assert!(
        !accepted,
        "conflicting read of reborrowed local backing across park must be refused:\n{report}"
    );
}
