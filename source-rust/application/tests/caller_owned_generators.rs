//! Run the same caller-owned activations from source, saved Psi and the native executable.

#[path = "support/declared_exit.rs"]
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
    let build = std::fs::read_to_string(fixture.join("build.omg"))
        .unwrap()
        .replace(system, system_path.to_str().unwrap());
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

fn assert_psi_exit(directory: &Path, program: &Path, outputs: &Path, expected: i32) {
    let output = project::omega(
        directory,
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--outputs",
            outputs.to_str().unwrap(),
            program.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        std::fs::read_to_string(outputs.join("termination.tsv")).unwrap(),
        format!("psi\texit\t{expected}\n")
    );
    for stream in ["stdout", "stderr"] {
        let bytes = std::fs::read(outputs.join(stream)).unwrap();
        assert!(
            bytes.is_empty(),
            "unexpected {stream} from {program:?} was {bytes:?}"
        );
    }
}

#[test]
fn an_owner_or_answer_permit_cannot_be_used_twice() {
    let source = include_str!("../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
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
    let source = include_str!("../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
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
use {{omega}}/language/core/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "borrowed_input_park" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        system_path.display()
    );

    // Positive: producer borrows an input array across a park, reads from it before
    // and after resumption, runs cleanup, and returns the sum of both reads.
    let positive = r#"use {omega}/language/core/activation.omg;
use {omega}/language/core/generator.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/option.omg;
use {omega}/language/core/process_exit.omg;
use {omega}/language/core/reply.omg;
use {omega}/language/core/task.omg;

public data Mailbox { item: AtomicU32; full: AtomicU32; }
public MailboxOps satisfies |generator|::Transport<Mailbox, u32> {
    machine publish(box: @Mailbox, item: u32) reaches none {
        box.item.store(item, Publish);
        box.full.store(1u32, Publish);
    }
    machine take(box: @Mailbox) -> |option|::Optional<u32> reaches none {
        match box.full.load(Receive) == 1u32 {
            false -> |option|::Optional::None,
            true -> take_full(box)
        }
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
    match decision {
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
machine expect(ok: bool) reaches none crashes? Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}
machine prepare_input<'back, 'slot>(work: SliceWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    match |activation|::prepare::<SliceWork<'slot>, u32, produce_from_input, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
}
machine until_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    match blocks? |activation|::step_fixed::<SliceWork<'slot>, u32, produce_from_input>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    }
}
machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match blocks? |activation|::step_fixed::<SliceWork<'slot>, u32, produce_from_input>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> check_backing(retained, value)
    }
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {
        expect(retained.length == 65536u64);
        value
    }
}
machine receive<'slot>(waiting: |generator|::Receiver<'slot, Mailbox, u32, MailboxOps>) -> Received<'slot> crashes? Trap {
    match |generator|::try_receive::<Mailbox, u32, MailboxOps>(move waiting) {
        |generator|::Reception::Pending { receiver } -> failed(),
        |generator|::Reception::Received { item, permit } -> Received { item: item, permit: move permit }
    }
}
machine answer<'back, 'work, 'permit>(parked: Parked<'back, 'work>, allowed: Permit<'permit>, decision: |generator|::Decision)
    -> Ready<'back, 'work> crashes? Trap {
    match |activation|::resume::<SliceWork<'work>, u32, |generator|::Decision, produce_from_input, |task|::ActivationStorage::Fixed>(
        move parked, move allowed, decision) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    }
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
    let mutable box: Mailbox;
    box.full.store(0u32, Publish);
    box.item.store(0u32, Publish);
    let mutable slot: |generator|::Slot<Mailbox> = |generator|::Slot {
        reply: |reply|::ReplySlot { anchor: 0u8 },
        endpoint: move box
    };
    let mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    let mutable data_buf: [u8; 2] = [19u8, 23u8];
    let mutable stack: [u8; 65536];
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
    r#"use {omega}/language/core/activation.omg;
use {omega}/language/core/generator.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/process_exit.omg;
use {omega}/language/core/reply.omg;
use {omega}/language/core/task.omg;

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
    let mutable local: Packet = Packet { a: 17u32, b: 25u32 };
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
    match second {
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
machine expect(ok: bool) reaches none crashes? Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}
machine prepare_lease<'back, 'slot>(work: LeaseWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    match |activation|::prepare::<LeaseWork<'slot>, u32, lend_local, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
}
machine until_park<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    }
}
machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> failed(),
        |activation|::ActivationStep::Returned { value, retained } -> check_backing(retained, value)
    }
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {
        expect(retained.length == 65536u64);
        value
    }
}
machine open_shared_mismatch<'back, 'work, 'wrong>(
    parked: Parked<'back, 'work>,
    wrong: SharedPermit<'wrong>
) -> Mismatched<'back, 'work, 'wrong> crashes? Trap {
    match |activation|::open_lease::<LeaseWork<'work>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move wrong
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> failed(),
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> Mismatched { owner: move owner, permit: move permit }
    }
}
machine open_shared<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: SharedPermit<'slot>
) -> SharedLease<'back, 'slot> crashes? Trap {
    match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    }
}
machine open_mut<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: MutPermit<'slot>
) -> MutLease<'back, 'slot> crashes? Trap {
    match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    }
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
    let mutable mut_lease: MutLease<'back, 'slot> = open_mut(move parked2, move mut_pair.permit);
    let view_mut: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mutable mut_lease);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);

    blocks? until_return(move ready3)
}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {
    let mutable shared_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable second_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable mut_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    let mutable stack: [u8; 65536];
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
use {{omega}}/language/core/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "suspension_leases" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}}
"#,
        system_path.display()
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
        "let mutable shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);\n    let view: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mutable shared_lease);",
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
