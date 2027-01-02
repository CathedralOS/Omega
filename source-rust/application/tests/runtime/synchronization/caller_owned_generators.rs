// End-to-end tests exercising caller-owned fixed activations, suspension
// leases, per-step progress, cooperative task scheduling, and borrow custody
// across source Psi, saved `.psi` replay, and native executables.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/declared_exit.rs"]
mod declared_exit;
use declared_exit::project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};

const CROSS_BUILD_TARGETS: &[&str] = &[
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "windows_x86_64",
    "windows_arm64",
];

const CORE_CONCURRENCY_USES: &str = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;"#;

const MAILBOX_TRANSPORT_PRELUDE: &str = r#"public data Mailbox { item: AtomicU32; full: AtomicU32; }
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
}"#;

const FAILED_AND_EXPECT_PRELUDE: &str = r#"machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap ensures ok {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}"#;

fn fixed_activation_types_and_prepare(
    work_type: &str,
    worker_name: &str,
    prepare_name: &str,
) -> String {
    format!(
        r#"data Ready<'back, 'slot> = |activation|::ReadyActivation<'back, {work_type}<'slot>, u32, {worker_name}, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> = |activation|::SuspendedActivation<'back, {work_type}<'slot>, u32, {worker_name}, |task|::ActivationStorage::Fixed>;
{FAILED_AND_EXPECT_PRELUDE}
machine {prepare_name}<'back, 'slot>(work: {work_type}<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {{
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<{work_type}<'slot>, u32, {worker_name}, |task|::ActivationStorage::Fixed>(move work, backing) {{
        |activation|::ActivationPreparation::Ready {{ owner }} -> move owner,
        |activation|::ActivationPreparation::Rejected {{ arguments, retained }} -> failed()
    }};
    outcome
}}"#
    )
}

fn fixed_park_step_helper(
    work_type: &str,
    worker_name: &str,
    step_machine: &str,
    helper_name: &str,
    effects: &str,
) -> String {
    format!(
        r#"machine {helper_name}<'back, 'slot>(ready: Ready<'back, 'slot>) -> Parked<'back, 'slot> {effects} {{
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::{step_machine}::<{work_type}<'slot>, u32, {worker_name}>(move ready) {{
        |activation|::ActivationStep::Parked {{ owner }} -> move owner,
        |activation|::ActivationStep::Returned {{ value, retained }} -> failed()
    }};
    outcome
}}"#
    )
}

fn fixed_return_backing_check_helper(work_type: &str, worker_name: &str) -> String {
    format!(
        r#"machine until_return<'back, 'slot>(ready: Ready<'back, 'slot>) -> u32 blocks? crashes? Trap crashes? Abort terminates? {{
    let outcome: u32 = match blocks? |activation|::step_fixed::<{work_type}<'slot>, u32, {worker_name}>(move ready) {{
        |activation|::ActivationStep::Parked {{ owner }} -> failed(),
        |activation|::ActivationStep::Returned {{ value, retained }} -> check_backing(retained, value)
    }};
    outcome
    machine check_backing(retained: @mutable [u8], value: u32) -> u32 crashes? Trap {{
        expect(retained.length == 65536u64);
        value
    }}
}}"#
    )
}

fn mailbox_activation_helpers(work_type: &str, worker_name: &str, prepare_name: &str) -> String {
    let base = fixed_activation_types_and_prepare(work_type, worker_name, prepare_name);
    let park = fixed_park_step_helper(
        work_type,
        worker_name,
        "step_fixed",
        "until_park",
        "blocks? crashes? Trap crashes? Abort terminates?",
    );
    let return_helper = fixed_return_backing_check_helper(work_type, worker_name);
    format!(
        r#"{base}
data Permit<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, |generator|::Decision>;
data Received<'slot> {{ item: u32; permit: Permit<'slot>; }}
{park}
{return_helper}
machine receive<'slot>(waiting: |generator|::Receiver<'slot, Mailbox, u32, MailboxOps>) -> Received<'slot> crashes? Trap {{
    let outcome: Received<'slot> = match |generator|::try_receive::<Mailbox, u32, MailboxOps>(move waiting) {{
        |generator|::Reception::Pending {{ receiver }} -> failed(),
        |generator|::Reception::Received {{ item, permit }} -> Received {{ item: item, permit: move permit }}
    }};
    outcome
}}
machine answer<'back, 'work, 'permit>(parked: Parked<'back, 'work>, allowed: Permit<'permit>, decision: |generator|::Decision) -> Ready<'back, 'work> crashes? Trap {{
    let outcome: Ready<'back, 'work> = match |activation|::resume::<{work_type}<'work>, u32, |generator|::Decision, {worker_name}, |task|::ActivationStorage::Fixed>(
        move parked, move allowed, decision) {{
        |activation|::ResumeAttempt::Ready {{ owner }} -> move owner,
        |activation|::ResumeAttempt::Mismatch {{ owner, permit, value }} -> failed()
    }};
    outcome
}}"#
    )
}

fn fixture_directory() -> PathBuf {
    project::workspace_fixture_directory("calls/run/caller_owned_generators")
}

fn process_exit_system_manifest(product_name: &str) -> String {
    let system_path = project::library_root_directory()
        .join("system")
        .canonicalize()
        .unwrap();
    let binds = build_manifest::ALL_HOSTED_TARGETS
        .iter()
        .map(|target| format!("    Build::bind(plan, {target}::ProgramEntry, |app|::main);"))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "{product_name}" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
{binds}
}}
"#,
        project::omega_path_literal(&system_path)
    )
}

fn assert_psi_exit(directory: &Path, program: &Path, expected_exit_code: i32) {
    let output = project::omega(
        directory,
        &["run", "--target", "linux_x86_64", program.to_str().unwrap()],
    );
    assert_eq!(output.status.code(), Some(expected_exit_code), "{output:?}");
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "unexpected output from {program:?}: {output:?}"
    );
}

fn assert_check_refused(
    directory_prefix: &str,
    source: &str,
    expected_fragment: Option<&str>,
    context: &str,
) {
    let (accepted, report) = project::check(
        directory_prefix,
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    assert!(!accepted, "{context}:\n{report}");
    if let Some(fragment) = expected_fragment {
        assert!(report.contains(fragment), "{context}:\n{report}");
    }
}

fn assert_cross_target_generator_builds(
    prefix_stem: &str,
    build_manifest: &str,
    source: &str,
    context: &str,
) {
    for target_name in CROSS_BUILD_TARGETS {
        let (built, diagnostic) = project::check(
            &format!("{prefix_stem}-{target_name}"),
            &[("build.omg", build_manifest), ("main.omg", source)],
            &["build", "--target", target_name, "build.omg"],
        );
        assert!(built, "{context} failed for {target_name}:\n{diagnostic}");
    }
}

fn assert_generator_host_replay_and_cross_builds(
    directory_prefix: &str,
    product_name: &str,
    program_source: &str,
    expected_exit_code: i32,
    cross_prefix_stem: &str,
    cross_context: &str,
    dependencies: &str,
) {
    let build_manifest = build_manifest::insert_before_first_bind(
        &process_exit_system_manifest(product_name),
        dependencies,
    );
    let expected_exit_file = format!("{expected_exit_code}\n");
    let scratch_directory = project::stage(
        directory_prefix,
        &[
            ("build.omg", &build_manifest),
            ("main.omg", program_source),
            ("expected_native_exit.txt", &expected_exit_file),
        ],
    );

    // 1. Native + Psi agreement on the host.
    declared_exit::assert_declared_exit(scratch_directory.path(), "build.omg");

    // 2. Saved Psi emit + replay agreement.
    let artifact_path = scratch_directory.path().join(format!("{product_name}.psi"));
    let emitted = project::omega(
        scratch_directory.path(),
        &[
            "--emit-psi",
            artifact_path.to_str().unwrap(),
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
    assert_psi_exit(scratch_directory.path(), &artifact_path, expected_exit_code);

    // 3. Cross-target native builds across all five hosted targets.
    assert_cross_target_generator_builds(
        cross_prefix_stem,
        &build_manifest,
        program_source,
        cross_context,
    );
}

#[test]
fn the_physical_host_process_matches_the_interpreted_producers() {
    declared_exit::assert_declared_exit(&fixture_directory(), "build.omg");
}

#[test]
fn all_five_hosted_targets_build_fixed_stack_transfer() {
    let fixture = fixture_directory();
    let source = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    let system_relative = "../../../../../source/library/system";
    let system_path = fixture.join(system_relative).canonicalize().unwrap();
    let system_location = project::omega_path_literal(&system_path);
    let build_manifest = std::fs::read_to_string(fixture.join("build.omg"))
        .unwrap()
        .replace(system_relative, &system_location);
    assert_cross_target_generator_builds(
        "native-generator",
        &build_manifest,
        &source,
        "fixed-activation native build",
    );
}

#[test]
fn interleaved_producers_keep_their_publications_locals_and_cleanup() {
    let fixture = fixture_directory();
    let expected_exit_code: i32 = std::fs::read_to_string(fixture.join("expected_native_exit.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let scratch_directory =
        TemporaryDirectory::create("caller-owned-generators-replay", false).unwrap();
    assert_psi_exit(&fixture, Path::new("build.omg"), expected_exit_code);

    let artifact_path = scratch_directory.path().join("generators.psi");
    let output = project::omega(
        &fixture,
        &[
            "--emit-psi",
            artifact_path.to_str().unwrap(),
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
    assert_psi_exit(scratch_directory.path(), &artifact_path, expected_exit_code);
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
        assert_check_refused(
            "duplicated-generator-custody",
            &invalid,
            Some("owned storage is used after its value was transferred or consumed"),
            "duplicated generator custody",
        );
    }
}

#[test]
fn dropping_a_suspended_activation_or_stepping_a_task_is_refused() {
    let source =
        include_str!("../../../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
    for (prefix, suffix, context) in [
        (
            "drop-suspended-activation",
            "machine drop_parked<'back, 'slot>(ready: Ready<'back, 'slot>) blocks crashes Trap crashes Abort { let _abandoned: Parked<'back, 'slot> = block until_park(move ready); }",
            "dropping a SuspendedActivation must be refused",
        ),
        (
            "task-cannot-step",
            "machine step_task(task: |task|::Task<u32>) blocks crashes Trap crashes Abort { let _ = block |activation|::step_fixed::<Work<'_>, u32, produce>(move task); }",
            "passing Task<T> to step_fixed must be refused",
        ),
    ] {
        assert_check_refused(prefix, &format!("{source}\n{suffix}\n"), None, context);
    }
}

#[test]
fn borrowed_input_stays_enforced_across_park_in_psi_and_native() {
    let build_manifest = process_exit_system_manifest("borrowed_input_park");
    let helpers = mailbox_activation_helpers("SliceWork", "produce_from_input", "prepare_input");

    // Positive: producer borrows an input array across a park, reads from it before
    // and after resumption, runs cleanup, and returns the sum of both reads.
    let positive = format!(
        r#"{CORE_CONCURRENCY_USES}
use {{omega}}/language/core/types/option.omg;
{MAILBOX_TRANSPORT_PRELUDE}

data Audit {{ cleanups: AtomicU32; }}
data SliceWork<'slot> {{ input: @'slot [u8; 2]; emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>; audit: @'slot Audit; }}

machine produce_from_input<'slot>(work: SliceWork<'slot>) -> u32 reaches none suspends? {{
    let first: u32 = work.input[0] as u32;
    let decision: |generator|::Decision = suspends? |generator|::emit::<Mailbox, u32, MailboxOps>(move work.emitter, first);
    let second: u32 = work.input[1] as u32;
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition decision {{
        |generator|::Decision::Continue -> first +% second,
        |generator|::Decision::Stop -> first
    }}
}}
{helpers}
machine drive<'back, 'slot>(input: @'slot [u8; 2], slot: @'slot mutable |generator|::Slot<Mailbox>, audit: @'slot Audit, stack: @'back mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort terminates? {{
    let pair: |generator|::Pair<'slot, Mailbox, u32, MailboxOps> = |generator|::open::<Mailbox, u32, MailboxOps>(slot);
    let ready: Ready<'back, 'slot> = prepare_input(SliceWork {{ input: input, emitter: move pair.emitter, audit: audit }}, stack);
    let parked: Parked<'back, 'slot> = blocks? until_park(move ready);
    let received: Received<'slot> = receive(move pair.receiver);
    expect(received.item == 19u32 && audit.cleanups.load(Receive) == 0u32);
    let resumed: Ready<'back, 'slot> = answer(move parked, move received.permit, |generator|::Decision::Continue);
    blocks? until_return(move resumed)
}}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {{
    mutable box: Mailbox;
    box.full.store(0u32, Publish);
    box.item.store(0u32, Publish);
    mutable slot: |generator|::Slot<Mailbox> = |generator|::Slot {{ reply: |reply|::ReplySlot {{ anchor: 0u8 }}, endpoint: move box }};
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable data_buf: [u8; 2] = [19u8, 23u8];
    mutable stack: [u8; 65536];
    let total: u32 = blocks? drive(@data_buf, @mutable slot, @audit, @mutable stack[..]);
    expect(total == 42u32 && audit.cleanups.load(Receive) == 1u32);
    data_buf[0] = 99u8;
    expect(data_buf[0] == 99u8);
    |process_exit|::ProcessExit::exit_process(42);
}}
"#
    );

    let scratch_directory = project::stage(
        "borrowed-input-park",
        &[
            ("build.omg", &build_manifest),
            ("main.omg", &positive),
            ("expected_native_exit.txt", "42\n"),
        ],
    );
    declared_exit::assert_declared_exit(scratch_directory.path(), "build.omg");

    // Negative twin: mutating the borrowed input buffer while the producer is suspended must be refused.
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
    assert_check_refused(
        "mutate-borrowed-input-while-parked",
        &mutate_while_parked,
        None,
        "mutating a borrowed input while the producer is suspended must be refused",
    );
}

fn suspension_lease_program() -> String {
    let base = fixed_activation_types_and_prepare("LeaseWork", "lend_local", "prepare_lease");
    let park = fixed_park_step_helper(
        "LeaseWork",
        "lend_local",
        "step_fixed",
        "until_park",
        "blocks? crashes? Trap crashes? Abort terminates?",
    );
    let return_helper = fixed_return_backing_check_helper("LeaseWork", "lend_local");
    format!(
        r#"{CORE_CONCURRENCY_USES}
data Packet {{ a: u32; b: u32; }}
data Audit {{ cleanups: AtomicU32; }}
data SharedReq<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data SharedPermit<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data MutReq<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data MutPermit<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data LeaseWork<'slot> {{ shared_req: SharedReq<'slot>; second_shared_req: SharedReq<'slot>; mut_req: MutReq<'slot>; audit: @'slot Audit; }}

machine lend_local<'slot>(work: LeaseWork<'slot>) -> u32 reaches none suspends? {{
    mutable local: Packet = Packet {{ a: 17u32, b: 25u32 }};
    let secret: u32 = 99u32;
    let first: |generator|::Decision = suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.shared_req, @local);
    let mid: |generator|::Decision = suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.second_shared_req, @local);
    let second: |generator|::Decision = suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move work.mut_req, @mutable local);
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    let bonus: u32 = match first {{ |generator|::Decision::Continue -> 0u32, |generator|::Decision::Stop -> 100u32 }};
    let mid_bonus: u32 = match mid {{ |generator|::Decision::Continue -> 0u32, |generator|::Decision::Stop -> 50u32 }};
    let check_secret: u32 = match secret == 99u32 {{ true -> 0u32, false -> 200u32 }};
    transition second {{
        |generator|::Decision::Stop -> local.a +% local.b +% bonus +% mid_bonus +% check_secret,
        |generator|::Decision::Continue -> 1u32
    }}
}}
{base}
data SharedLease<'back, 'slot> = |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>;
data MutLease<'back, 'slot> = |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>;
data Mismatched<'back, 'work, 'wrong> {{ owner: Parked<'back, 'work>; permit: SharedPermit<'wrong>; }}
{park}
{return_helper}
machine open_shared_mismatch<'back, 'work, 'wrong>(parked: Parked<'back, 'work>, wrong: SharedPermit<'wrong>) -> Mismatched<'back, 'work, 'wrong> crashes? Trap {{
    let outcome: Mismatched<'back, 'work, 'wrong> = match |activation|::open_lease::<LeaseWork<'work>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move parked, move wrong) {{
        |activation|::LeaseAttempt::Leased {{ lease }} -> failed(),
        |activation|::LeaseAttempt::Mismatch {{ owner, permit }} -> Mismatched {{ owner: move owner, permit: move permit }}
    }};
    outcome
}}
machine open_shared<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: SharedPermit<'slot>) -> SharedLease<'back, 'slot> crashes? Trap {{
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move parked, move allowed) {{
        |activation|::LeaseAttempt::Leased {{ lease }} -> move lease,
        |activation|::LeaseAttempt::Mismatch {{ owner, permit }} -> failed()
    }};
    outcome
}}
machine open_mut<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: MutPermit<'slot>) -> MutLease<'back, 'slot> crashes? Trap {{
    let outcome: MutLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move parked, move allowed) {{
        |activation|::LeaseAttempt::Leased {{ lease }} -> move lease,
        |activation|::LeaseAttempt::Mismatch {{ owner, permit }} -> failed()
    }};
    outcome
}}

machine drive<'back, 'slot>(shared_slot: @'slot mutable |reply|::ReplySlot, second_slot: @'slot mutable |reply|::ReplySlot, mut_slot: @'slot mutable |reply|::ReplySlot, audit: @'slot Audit, stack: @'back mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort terminates? {{
    let shared_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> = |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let second_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> = |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(second_slot);
    let mut_pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> = |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);
    let ready: Ready<'back, 'slot> = prepare_lease(LeaseWork {{ shared_req: move shared_pair.request, second_shared_req: move second_pair.request, mut_req: move mut_pair.request, audit: audit }}, stack);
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
}}

public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {{
    mutable shared_slot: |reply|::ReplySlot = |reply|::ReplySlot {{ anchor: 0u8 }};
    mutable second_slot: |reply|::ReplySlot = |reply|::ReplySlot {{ anchor: 0u8 }};
    mutable mut_slot: |reply|::ReplySlot = |reply|::ReplySlot {{ anchor: 0u8 }};
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable stack: [u8; 65536];
    let total: u32 = blocks? drive(@mutable shared_slot, @mutable second_slot, @mutable mut_slot, @audit, @mutable stack[..]);
    expect(total == 73u32 && audit.cleanups.load(Receive) == 1u32);
    |process_exit|::ProcessExit::exit_process(73);
}}
"#
    )
}

#[test]
fn suspension_leases_share_and_mutate_paused_local_storage_in_psi_and_native() {
    let program = suspension_lease_program();
    assert_generator_host_replay_and_cross_builds(
        "suspension-leases",
        "suspension_leases",
        &program,
        73,
        "native-suspension-lease",
        "suspension-lease native build",
        "",
    );
}

#[test]
fn suspension_lease_reborrows_block_acknowledgment_and_conflicting_access() {
    let base = suspension_lease_program();
    for (prefix, target, replacement, context) in [
        (
            "ack-during-shared-reborrow",
            "expect(view.a == 17u32 && view.b == 25u32 && audit.cleanups.load(Receive) == 0u32);\n    let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);",
            "let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);\n    expect(view.a == 17u32);",
            "acknowledging a suspension lease while a shared reborrow lives must be refused",
        ),
        (
            "ack-during-mut-reborrow",
            "view_mut.a = 30u32;\n    view_mut.b = 43u32;\n    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);",
            "let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);\n    view_mut.a = 30u32;",
            "acknowledging a suspension lease while a mutable reborrow lives must be refused",
        ),
        (
            "conflicting-lease-reborrows",
            "view_mut.a = 30u32;\n    view_mut.b = 43u32;",
            "let view_alias: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mut_lease);\n    view_mut.a = view_alias.b;\n    view_mut.b = 43u32;",
            "overlapping mutable and shared reborrows of a suspension lease must be refused",
        ),
        (
            "mutate-shared-lease",
            "let shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);\n    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@shared_lease);",
            "mutable shared_lease: SharedLease<'back, 'slot> = open_shared(move crossed.owner, move shared_pair.permit);\n    let view: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local, |task|::ActivationStorage::Fixed>(@mutable shared_lease);",
            "calling get_mutable on a SharedLease must be refused",
        ),
    ] {
        let mutated = base.replace(target, replacement);
        assert_ne!(mutated, base, "{prefix}: replacement anchor not found");
        assert_check_refused(prefix, &mutated, None, context);
    }

    // 5. Dropping an unacknowledged linear SuspensionLease must be refused.
    let drop_lease = format!(
        "{base}\nmachine abandon_lease<'back, 'slot>(parked: Parked<'back, 'slot>, permit: SharedPermit<'slot>) crashes? Trap {{ let _abandoned: SharedLease<'back, 'slot> = open_shared(move parked, move permit); }}\n"
    );
    assert_check_refused(
        "drop-suspension-lease",
        &drop_lease,
        None,
        "dropping a linear SuspensionLease without resuming must be refused",
    );
}

fn per_step_progress_program() -> String {
    let base = fixed_activation_types_and_prepare("StreamWork", "stream_worker", "prepare_stream");
    let park = fixed_park_step_helper(
        "StreamWork",
        "stream_worker",
        "step_fixed_progress",
        "step_to_park",
        "blocks? crashes? Trap crashes? Abort",
    );
    let req_fields = (0..10)
        .map(|slot_index| format!("r{slot_index}: Request<'slot>;"))
        .collect::<Vec<_>>()
        .join(" ");
    let slot_fields = (0..10)
        .map(|slot_index| format!("s{slot_index}: |reply|::ReplySlot;"))
        .collect::<Vec<_>>()
        .join(" ");
    let slot_inits = (0..10)
        .map(|slot_index| format!("s{slot_index}: |reply|::ReplySlot {{ anchor: 0u8 }}"))
        .collect::<Vec<_>>()
        .join(", ");
    let emit_steps = (0..9)
        .map(|step_index| {
            format!(
                "    let _d{step_index}: |generator|::Decision = suspends? emit_step(move work.requests.r{step_index}, work.audit, {}u32);",
                step_index + 1
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let reply_pairs = (0..10)
        .map(|slot_index| {
            format!(
                "    let p{slot_index}: |reply|::ReplyPair<'slot, |generator|::Decision> = |reply|::new_reply_pair::<|generator|::Decision>(@mutable slots.s{slot_index});"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let batch_fields = (0..10)
        .map(|slot_index| format!("r{slot_index}: move p{slot_index}.request"))
        .collect::<Vec<_>>()
        .join(", ");
    let pull_steps = (0..9)
        .map(|step_index| {
            let (ready_expr, sum_expr) = if step_index == 0 {
                ("move ready".to_string(), "0u32".to_string())
            } else {
                let prev = step_index - 1;
                (format!("move o{prev}.ready"), format!("o{prev}.sum"))
            };
            format!(
                "    let o{step_index}: StepOut<'back, 'slot> = blocks? pull_continue({ready_expr}, move p{step_index}.permit, audit, {sum_expr});"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");

    format!(
        r#"{CORE_CONCURRENCY_USES}
data Audit {{ emitted: AtomicU32; cleanups: AtomicU32; last_item: AtomicU32; }}
data Request<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, |generator|::Decision>;
data Permit<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, |generator|::Decision>;
data TenRequests<'slot> {{ {req_fields} }}
data StreamWork<'slot> {{ requests: TenRequests<'slot>; audit: @'slot Audit; }}
data TenSlots {{ {slot_fields} }}

machine emit_step<'slot>(req: Request<'slot>, audit: @'slot Audit, next_value: u32) -> |generator|::Decision reaches none suspends? {{
    audit.last_item.store(next_value, Publish);
    audit.emitted.store(audit.emitted.load(Receive) +% 1u32, Publish);
    suspends? |activation|::park::<|generator|::Decision>(move req)
}}
machine finish_stream<'slot>(audit: @'slot Audit, last: u32) -> u32 reaches none {{
    audit.cleanups.store(audit.cleanups.load(Receive) +% 1u32, Publish);
    last
}}
// Declares `terminates?` so `step_fixed_progress` proves per-step progress for a cyclic worker.
machine stream_worker<'slot>(work: StreamWork<'slot>) -> u32 reaches none suspends? terminates? {{
{emit_steps}
    let d9: |generator|::Decision = suspends? emit_step(move work.requests.r9, work.audit, 10u32);
    transition d9 {{
        |generator|::Decision::Continue -> finish_stream(work.audit, 11u32),
        |generator|::Decision::Stop -> finish_stream(work.audit, 10u32)
    }}
}}
{base}
// Notice: NO `terminates?` on `step_to_park`, `step_to_return`, `run_ten`, or `main`!
{park}
machine step_to_return<'back, 'slot>(ready: Ready<'back, 'slot>, mark: u8) -> u32 blocks? crashes? Trap crashes? Abort {{
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<StreamWork<'slot>, u32, stream_worker>(move ready) {{
        |activation|::ActivationStep::Parked {{ owner }} -> failed(),
        |activation|::ActivationStep::Returned {{ value, retained }} -> mark_back(retained, value, mark)
    }};
    outcome
    machine mark_back(retained: @mutable [u8], value: u32, mark: u8) -> u32 crashes? Trap {{
        transition retained.length >= 1u64 {{ true -> write(retained, value, mark), false -> failed() }}
        machine write(retained: @mutable [u8], value: u32, mark: u8) -> u32 requires retained.length >= 1u64 {{
            retained[0] = mark;
            value
        }}
    }}
}}
machine answer_stream<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: Permit<'slot>, reply: |generator|::Decision) -> Ready<'back, 'slot> crashes? Trap {{
    let outcome: Ready<'back, 'slot> = match |activation|::resume::<StreamWork<'slot>, u32, |generator|::Decision, stream_worker, |task|::ActivationStorage::Fixed>(move parked, move allowed, reply) {{
        |activation|::ResumeAttempt::Ready {{ owner }} -> move owner,
        |activation|::ResumeAttempt::Mismatch {{ owner, permit, value }} -> failed()
    }};
    outcome
}}
data StepOut<'back, 'slot> {{ ready: Ready<'back, 'slot>; sum: u32; }}
machine pull_continue<'back, 'slot>(ready: Ready<'back, 'slot>, allowed: Permit<'slot>, audit: @'slot Audit, acc: u32) -> StepOut<'back, 'slot> blocks? crashes? Trap crashes? Abort {{
    let parked: Parked<'back, 'slot> = blocks? step_to_park(move ready);
    let item: u32 = audit.last_item.load(Receive);
    let next_ready: Ready<'back, 'slot> = answer_stream(move parked, move allowed, |generator|::Decision::Continue);
    StepOut {{ ready: move next_ready, sum: acc +% item }}
}}
machine pull_stop<'back, 'slot>(ready: Ready<'back, 'slot>, allowed: Permit<'slot>, audit: @'slot Audit, acc: u32) -> u32 blocks? crashes? Trap crashes? Abort {{
    let parked: Parked<'back, 'slot> = blocks? step_to_park(move ready);
    let item: u32 = audit.last_item.load(Receive);
    let closing: Ready<'back, 'slot> = answer_stream(move parked, move allowed, |generator|::Decision::Stop);
    let last: u32 = blocks? step_to_return(move closing, 77u8);
    expect(last == 10u32);
    acc +% item
}}
machine run_ten<'back, 'slot>(slots: @'slot mutable TenSlots, audit: @'slot Audit, stack: @'back mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort {{
{reply_pairs}
    let batch: TenRequests<'slot> = TenRequests {{ {batch_fields} }};
    let ready: Ready<'back, 'slot> = prepare_stream(StreamWork {{ requests: move batch, audit: audit }}, stack);
{pull_steps}
    blocks? pull_stop(move o8.ready, move p9.permit, audit, o8.sum)
}}
public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort {{
    mutable slots: TenSlots = TenSlots {{ {slot_inits} }};
    mutable audit: Audit;
    audit.emitted.store(0u32, Publish);
    audit.cleanups.store(0u32, Publish);
    audit.last_item.store(0u32, Publish);
    mutable stack: [u8; 65536];
    let total: u32 = blocks? run_ten(@mutable slots, @audit, @mutable stack[..]);
    expect(total == 55u32);
    expect(audit.emitted.load(Receive) == 10u32);
    expect(audit.cleanups.load(Receive) == 1u32);
    expect(stack[0] == 77u8);
    |process_exit|::ProcessExit::exit_process(73);
}}
"#
    )
}

#[test]
fn per_step_progress_runs_cyclic_generator_and_stops_after_ten_items() {
    let program = per_step_progress_program();
    assert_generator_host_replay_and_cross_builds(
        "per-step-progress",
        "per_step_progress",
        &program,
        73,
        "native-per-step-progress",
        "per-step-progress native build",
        "",
    );
}

#[test]
fn per_step_progress_refuses_unranked_park_free_cycles() {
    // 1. Direct unranked park-free recursive worker must be refused by step_fixed_progress.
    let spin_worker = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/task.omg;
machine spin(n: u32) -> u32 reaches none terminates? { spin(n +% 1u32) }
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
public machine main() blocks? crashes? Trap crashes? Abort { mutable stack: [u8; 65536]; let _v: u32 = blocks? run_spin(@mutable stack[..]); }
"#;
    assert_check_refused(
        "spin-worker-per-step-progress",
        spin_worker,
        Some("per-step progress is not proved"),
        "park-free spin worker must be refused by step_fixed_progress",
    );

    // 2. Conditional park where the non-parking branch loops must be refused.
    let conditional_spin = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;
data Work<'slot> { flag: u32; request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>; }
machine maybe_park<'slot>(work: Work<'slot>) -> u32 reaches none suspends? terminates? {
    transition work.flag == 0u32 { true -> park_once(move work), false -> spin_without_parking(move work) }
    machine park_once<'slot>(work: Work<'slot>) -> u32 reaches none suspends? { suspends? |activation|::park::<u32>(move work.request) }
    machine spin_without_parking<'slot>(work: Work<'slot>) -> u32 reaches none suspends? terminates? { suspends? maybe_park(move work) }
}
machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine run_maybe<'back, 'slot>(slot: @'slot mutable |reply|::ReplySlot, stack: @'back mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort {
    let pair: |reply|::ReplyPair<'slot, u32> = |reply|::new_reply_pair::<u32>(slot);
    let ready: |activation|::ReadyActivation<'back, Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed> =
        match |activation|::prepare::<Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed>(Work { flag: 1u32, request: move pair.request }, stack) {
            |activation|::ActivationPreparation::Ready { owner } -> move owner,
            |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
        };
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<Work<'slot>, u32, maybe_park>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> finish(move pair.permit, value),
        |activation|::ActivationStep::Parked { owner } -> finish_parked(move owner, move pair.permit)
    };
    outcome
    machine finish<'slot>(permit: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>, value: u32) -> u32 crashes? Trap { failed() }
    machine finish_parked<'back, 'slot>(owner: |activation|::SuspendedActivation<'back, Work<'slot>, u32, maybe_park, |task|::ActivationStorage::Fixed>, permit: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>) -> u32 crashes? Trap { failed() }
}
public machine main() blocks? crashes? Trap crashes? Abort { mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 }; mutable stack: [u8; 65536]; let _v: u32 = blocks? run_maybe(@mutable slot, @mutable stack[..]); }
"#;
    assert_check_refused(
        "conditional-spin-per-step-progress",
        conditional_spin,
        Some("per-step progress is not proved"),
        "conditional park with a park-free cycle must be refused by step_fixed_progress",
    );
}

fn cooperative_task_scheduler_program() -> String {
    let base = fixed_activation_types_and_prepare("TaskJob", "coop_worker", "start_checked");
    let park = fixed_park_step_helper(
        "TaskJob",
        "coop_worker",
        "step_fixed_progress",
        "step_park",
        "blocks? crashes? Trap crashes? Abort",
    );
    format!(
        r#"use {{omega}}/language/core/concurrency/activation.omg;
use {{omega}}/language/core/types/never.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/concurrency/task.omg;
use {{task_scheduler}}/task_scheduler.omg;

data Audit {{ steps: AtomicU32; cleanups: AtomicU32; cancelled: AtomicU32; }}
data TaskJob<'slot> {{ seed: u32; yield_point: |task_scheduler|::YieldPoint<'slot>; audit: @'slot Audit; }}

machine coop_worker<'slot>(job: TaskJob<'slot>) -> u32 reaches none suspends? {{
    job.audit.steps.store(job.audit.steps.load(Receive) +% 1u32, Publish);
    let partial: u32 = job.seed *% 4u32 +% 3u32;
    let control: |task_scheduler|::TaskControl = suspends? |task_scheduler|::yield_now(move job.yield_point);
    job.audit.cleanups.store(job.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition control {{
        |task_scheduler|::TaskControl::Continue -> partial +% 10u32,
        |task_scheduler|::TaskControl::Cancel -> record_cancel(job.audit)
    }}
    machine record_cancel<'slot>(audit: @'slot Audit) -> u32 reaches none {{ audit.cancelled.store(1u32, Publish); 0u32 }}
}}
{base}
machine recover_rejected<'slot>(job: TaskJob<'slot>, short: @mutable [u8]) -> TaskJob<'slot> crashes? Trap {{
    let outcome: TaskJob<'slot> = match |activation|::prepare::<TaskJob<'slot>, u32, coop_worker, |task|::ActivationStorage::Fixed>(move job, short) {{
        |activation|::ActivationPreparation::Ready {{ owner }} -> failed(),
        |activation|::ActivationPreparation::Rejected {{ arguments, retained }} -> verify_rejection(move arguments, retained)
    }};
    outcome
    machine verify_rejection<'slot>(job: TaskJob<'slot>, retained: @mutable [u8]) -> TaskJob<'slot> crashes? Trap {{
        transition retained.length == 2u64 {{ true -> mark(move job, retained), false -> failed() }}
        machine mark<'slot>(job: TaskJob<'slot>, retained: @mutable [u8]) -> TaskJob<'slot> requires retained.length == 2u64 crashes? Trap {{
            expect(retained[0] == 11u8);
            retained[1] = 99u8;
            move job
        }}
    }}
}}
{park}
machine step_finish<'back, 'slot>(ready: Ready<'back, 'slot>, audit: @'slot Audit, mark: u8) -> |task|::TaskOutcome<u32> blocks? crashes? Trap crashes? Abort {{
    let outcome: |task|::TaskOutcome<u32> = match blocks? |activation|::step_fixed_progress::<TaskJob<'slot>, u32, coop_worker>(move ready) {{
        |activation|::ActivationStep::Parked {{ owner }} -> failed(),
        |activation|::ActivationStep::Returned {{ value, retained }} -> settle_backing(retained, audit, value, mark)
    }};
    outcome
    machine settle_backing<'slot>(retained: @mutable [u8], audit: @'slot Audit, value: u32, mark: u8) -> |task|::TaskOutcome<u32> crashes? Trap {{
        transition retained.length >= 1u64 {{ true -> finish(retained, audit, value, mark), false -> failed() }}
        machine finish<'slot>(retained: @mutable [u8], audit: @'slot Audit, value: u32, mark: u8) -> |task|::TaskOutcome<u32> requires retained.length >= 1u64 {{
            retained[0] = mark;
            let outcome: |task|::TaskOutcome<u32> = match audit.cancelled.load(Receive) == 0u32 {{
                true -> |task|::TaskOutcome::Returned {{ value: value }},
                false -> |task|::TaskOutcome::Cancelled
            }};
            outcome
        }}
    }}
}}
machine resume_task<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: |task_scheduler|::ResumePermit<'slot>) -> Ready<'back, 'slot> crashes? Trap {{
    let decision: |task_scheduler|::TaskControl = |task_scheduler|::pending_control(@allowed);
    let outcome: Ready<'back, 'slot> = match |activation|::resume::<TaskJob<'slot>, u32, |task_scheduler|::TaskControl, coop_worker, |task|::ActivationStorage::Fixed>(move parked, move allowed.permit, decision) {{
        |activation|::ResumeAttempt::Ready {{ owner }} -> move owner,
        |activation|::ResumeAttempt::Mismatch {{ owner, permit, value }} -> failed()
    }};
    outcome
}}
machine run_round_robin<'a_back, 'b_back, 'a_slot, 'b_slot>(
    slot_a: @'a_slot mutable |task_scheduler|::TaskSlot, slot_b: @'b_slot mutable |task_scheduler|::TaskSlot,
    audit_a: @'a_slot Audit, audit_b: @'b_slot Audit,
    stack_a: @'a_back mutable [u8], stack_b: @'b_back mutable [u8]
) blocks? crashes? Trap crashes? Abort {{
    let ch_a: |task_scheduler|::TaskChannel<'a_slot> = |task_scheduler|::open_channel(slot_a);
    let ch_b: |task_scheduler|::TaskChannel<'b_slot> = |task_scheduler|::open_channel(slot_b);
    mutable tiny: [u8; 2] = [11u8, 22u8];
    let job_a: TaskJob<'a_slot> = recover_rejected(TaskJob {{ seed: 5u32, yield_point: move ch_a.yield_point, audit: audit_a }}, @mutable tiny[..]);
    expect(tiny[0] == 11u8 && tiny[1] == 99u8);
    let ready_a: Ready<'a_back, 'a_slot> = start_checked(move job_a, stack_a);
    let ready_b: Ready<'b_back, 'b_slot> = start_checked(TaskJob {{ seed: 9u32, yield_point: move ch_b.yield_point, audit: audit_b }}, stack_b);
    let parked_a: Parked<'a_back, 'a_slot> = blocks? step_park(move ready_a);
    let parked_b: Parked<'b_back, 'b_slot> = blocks? step_park(move ready_b);
    expect(audit_a.steps.load(Receive) == 1u32 && audit_b.steps.load(Receive) == 1u32);
    expect(audit_a.cleanups.load(Receive) == 0u32 && audit_b.cleanups.load(Receive) == 0u32);
    |task_scheduler|::request_cancel(@ch_b.permit);
    let next_a: Ready<'a_back, 'a_slot> = resume_task(move parked_a, move ch_a.permit);
    let next_b: Ready<'b_back, 'b_slot> = resume_task(move parked_b, move ch_b.permit);
    let outcome_a: |task|::TaskOutcome<u32> = blocks? step_finish(move next_a, audit_a, 44u8);
    let outcome_b: |task|::TaskOutcome<u32> = blocks? step_finish(move next_b, audit_b, 55u8);
    expect(audit_a.cleanups.load(Receive) == 1u32 && audit_b.cleanups.load(Receive) == 1u32);
    let a_val: u32 = match outcome_a {{
        |task|::TaskOutcome::Returned {{ value }} -> value,
        |task|::TaskOutcome::Cancelled -> 0u32,
        |task|::TaskOutcome::Failed {{ receipt }} -> 0u32
    }};
    expect(a_val == 33u32);
    let b_cancelled: bool8 = match outcome_b {{
        |task|::TaskOutcome::Cancelled -> true,
        |task|::TaskOutcome::Returned {{ value }} -> false,
        |task|::TaskOutcome::Failed {{ receipt }} -> false
    }};
    expect(b_cancelled);
}}
public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort {{
    mutable slot_a: |task_scheduler|::TaskSlot = |task_scheduler|::empty_slot();
    mutable slot_b: |task_scheduler|::TaskSlot = |task_scheduler|::empty_slot();
    mutable audit_a: Audit;
    mutable audit_b: Audit;
    audit_a.steps.store(0u32, Publish); audit_a.cleanups.store(0u32, Publish); audit_a.cancelled.store(0u32, Publish);
    audit_b.steps.store(0u32, Publish); audit_b.cleanups.store(0u32, Publish); audit_b.cancelled.store(0u32, Publish);
    mutable stack_a: [u8; 65536];
    mutable stack_b: [u8; 65536];
    blocks? run_round_robin(@mutable slot_a, @mutable slot_b, @audit_a, @audit_b, @mutable stack_a[..], @mutable stack_b[..]);
    expect(stack_a[0] == 44u8 && stack_b[0] == 55u8);
    |process_exit|::ProcessExit::exit_process(73);
}}
"#
    )
}

#[test]
fn cooperative_task_scheduler_interleaves_and_cancels_in_psi_and_native() {
    let program = cooperative_task_scheduler_program();
    assert_generator_host_replay_and_cross_builds(
        "coop-task-scheduler",
        "coop_task_scheduler",
        &program,
        73,
        "native-coop-task-scheduler",
        "cooperative task scheduler native build",
        &project::package_dependency("plan", "task-scheduler"),
    );
}

#[test]
fn mutable_loans_and_nested_reborrows_stay_valid_across_park_in_psi_and_native() {
    let build_manifest = process_exit_system_manifest("mutable_loans_park");
    let helpers = mailbox_activation_helpers("MutWork", "run_worker", "prepare_work");

    // Positive: activation holds an exclusive `@mutable Counter` input across a
    // nested suspending helper while keeping local reborrows live across park.
    let positive = format!(
        r#"{CORE_CONCURRENCY_USES}
use {{omega}}/language/core/types/option.omg;
{MAILBOX_TRANSPORT_PRELUDE}

data Counter {{ value: u32; }}
data Inner {{ mark: u32; }}
data Outer {{ inner: Inner; }}
data Holder<'a> {{ target: @'a mutable u32; }}
data Audit {{ cleanups: AtomicU32; }}
data MutWork<'slot> {{ counter: @'slot mutable Counter; emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>; audit: @'slot Audit; }}

machine accumulate_step<'slot>(counter: @'slot mutable Counter, emitter: |generator|::Emitter<'slot, Mailbox, u32, MailboxOps>, delta: u32) -> |generator|::Decision reaches none suspends? {{
    mutable outer: Outer = Outer {{ inner: Inner {{ mark: delta }} }};
    let r1: @mutable Outer = @mutable outer;
    let r2: @mutable u32 = @mutable r1.inner.mark;
    mutable acc: u32 = counter.value;
    let holder: Holder = Holder {{ target: @mutable acc }};
    counter.value = counter.value +% delta;
    let decision: |generator|::Decision = suspends? |generator|::emit::<Mailbox, u32, MailboxOps>(move emitter, counter.value);
    $r2 = $r2 +% 3u32;
    $holder.target = $holder.target +% $r2;
    counter.value = counter.value +% $holder.target;
    decision
}}
machine run_worker<'slot>(work: MutWork<'slot>) -> u32 reaches none suspends? {{
    let decision: |generator|::Decision = suspends? accumulate_step(work.counter, move work.emitter, 4u32);
    work.audit.cleanups.store(work.audit.cleanups.load(Receive) +% 1u32, Publish);
    transition decision {{
        |generator|::Decision::Continue -> work.counter.value +% 10u32,
        |generator|::Decision::Stop -> work.counter.value
    }}
}}
{helpers}
machine drive_once<'back, 'slot>(
    counter: @'slot mutable Counter, slot: @'slot mutable |generator|::Slot<Mailbox>, audit: @'slot Audit,
    stack: @'back mutable [u8], decision: |generator|::Decision, expected_emit: u32, expected_cleanups_before: u32
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {{
    let pair: |generator|::Pair<'slot, Mailbox, u32, MailboxOps> = |generator|::open::<Mailbox, u32, MailboxOps>(slot);
    let ready: Ready<'back, 'slot> = prepare_work(MutWork {{ counter: counter, emitter: move pair.emitter, audit: audit }}, stack);
    let parked: Parked<'back, 'slot> = blocks? until_park(move ready);
    let received: Received<'slot> = receive(move pair.receiver);
    expect(received.item == expected_emit && audit.cleanups.load(Receive) == expected_cleanups_before);
    let resumed: Ready<'back, 'slot> = answer(move parked, move received.permit, decision);
    blocks? until_return(move resumed)
}}
public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {{
    mutable box: Mailbox;
    box.full.store(0u32, Publish);
    box.item.store(0u32, Publish);
    mutable slot: |generator|::Slot<Mailbox> = |generator|::Slot {{ reply: |reply|::ReplySlot {{ anchor: 0u8 }}, endpoint: move box }};
    mutable audit: Audit;
    audit.cleanups.store(0u32, Publish);
    mutable counter: Counter = Counter {{ value: 1u32 }};
    mutable stack: [u8; 65536];
    let first: u32 = blocks? drive_once(@mutable counter, @mutable slot, @audit, @mutable stack[..], |generator|::Decision::Continue, 5u32, 0u32);
    expect(first == 23u32 && counter.value == 13u32 && audit.cleanups.load(Receive) == 1u32);
    let second: u32 = blocks? drive_once(@mutable counter, @mutable slot, @audit, @mutable stack[..], |generator|::Decision::Stop, 17u32, 1u32);
    expect(second == 37u32 && counter.value == 37u32 && audit.cleanups.load(Receive) == 2u32);
    counter.value = 100u32;
    expect(counter.value == 100u32);
    |process_exit|::ProcessExit::exit_process(60);
}}
"#
    );

    let scratch_directory = project::stage(
        "mutable-loans-park",
        &[
            ("build.omg", &build_manifest),
            ("main.omg", &positive),
            ("expected_native_exit.txt", "60\n"),
        ],
    );
    declared_exit::assert_declared_exit(scratch_directory.path(), "build.omg");

    // Negative twins 1..3: reading/writing exclusively borrowed input while parked, or conflicting local reborrow across park.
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
    let write_while_parked = read_while_parked.replace(
        "let peek: u32 = counter.value;",
        "counter.value = 99u32;\n    let peek: u32 = 0u32;",
    );
    let conflict_reborrow = positive.replace(
        "counter.value = counter.value +% delta;",
        "counter.value = counter.value +% outer.inner.mark;",
    );
    for (prefix, source, context) in [
        (
            "read-mut-borrowed-while-parked",
            &read_while_parked,
            "reading an exclusively borrowed input while parked must be refused",
        ),
        (
            "write-mut-borrowed-while-parked",
            &write_while_parked,
            "writing an exclusively borrowed input while parked must be refused",
        ),
        (
            "conflict-local-reborrow-across-park",
            &conflict_reborrow,
            "conflicting read of reborrowed local backing across park must be refused",
        ),
    ] {
        assert_check_refused(prefix, source, None, context);
    }
}

#[test]
fn aarch64_active_dit_frame_rejects_crossing_suspension_park_and_allows_isolated_helper() {
    let base = fixed_activation_types_and_prepare("DitWork", "worker", "prepare_dit");
    let park = fixed_park_step_helper(
        "DitWork",
        "worker",
        "step_fixed",
        "until_park",
        "blocks? crashes? Trap crashes? Abort terminates?",
    );
    let return_helper = fixed_return_backing_check_helper("DitWork", "worker");
    let system_path = project::library_root_directory()
        .join("system")
        .canonicalize()
        .unwrap();
    let dit_build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/hardware/aarch64.omg as arm;
use {{omega}}/language/core/process/process_exit.omg;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "dit_suspend" }};
    Optimizations::disable_all(@mutable plan.optimizations);
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {{
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed
    }};
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {{
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed
    }};
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
}}
"#,
        project::omega_path_literal(&system_path)
    );

    let make_program = |extra_helpers: &str, worker_body: &str| -> String {
        format!(
            r#"{CORE_CONCURRENCY_USES}
use {{omega}}/language/core/secret.omg as secret;
data Packet {{ value: u32; }}
data SharedReq<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data SharedPermit<'slot> = |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data DitWork<'slot> {{ req: SharedReq<'slot>; seed: u32; }}
{extra_helpers}
machine worker<'slot>(work: DitWork<'slot>) -> u32 reaches none suspends? {{
{worker_body}
}}
{base}
data SharedLease<'back, 'slot> = |activation|::SuspensionLease<'back, 'slot, DitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>;
{park}
{return_helper}
machine open_shared<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: SharedPermit<'slot>) -> SharedLease<'back, 'slot> crashes? Trap {{
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<DitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>(move parked, move allowed) {{
        |activation|::LeaseAttempt::Leased {{ lease }} -> move lease,
        |activation|::LeaseAttempt::Mismatch {{ owner, permit }} -> failed()
    }};
    outcome
}}
public machine main() reaches |process_exit|::ProcessExit blocks? crashes? Trap crashes? Abort terminates? {{
    mutable slot: |reply|::ReplySlot = |reply|::ReplySlot {{ anchor: 0u8 }};
    let pair: |reply|::LeasePair<'_, |reply|::SharedLease, Packet, |generator|::Decision> = |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(@mutable slot);
    mutable stack: [u8; 65536];
    let ready: Ready<'_, '_> = prepare_dit(DitWork {{ req: move pair.request, seed: 7u32 }}, @mutable stack[..]);
    let parked: Parked<'_, '_> = blocks? until_park(move ready);
    let lease: SharedLease<'_, '_> = open_shared(move parked, move pair.permit);
    let resumed: Ready<'_, '_> = |activation|::resume_lease::<DitWork<'_>, u32, |reply|::SharedLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>(move lease, |generator|::Decision::Stop);
    let done: u32 = blocks? until_return(move resumed);
    expect(done == 1u32);
    |process_exit|::ProcessExit::exit_process(0);
}}
"#
        )
    };

    // 1. Negative: worker itself executes secret operations (acquiring an automatic AArch64 DIT frame)
    //    and crosses `park_shared` without restoring DIT before parking -> MUST fail closed.
    let direct_dit_across_park = make_program(
        "",
        r#"    let sa: |secret|::Secret<u32> = work.seed as |secret|::Secret<u32>;
    let sb: |secret|::Secret<u32> = 12u32 as |secret|::Secret<u32>;
    let mixed: |secret|::Secret<u32> = (sa ^ sb) +% sa;
    mutable pkt: Packet = Packet { value: 1u32 };
    let decision: |generator|::Decision = suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.req, @pkt);
    let _after: |secret|::Secret<u32> = mixed ^ sa;
    transition decision {
        |generator|::Decision::Stop -> 1u32,
        |generator|::Decision::Continue -> 0u32
    }"#,
    );
    let (built, diagnostic) = project::check(
        "aarch64-dit-across-park-refused",
        &[
            ("build.omg", &dit_build),
            ("main.omg", &direct_dit_across_park),
        ],
        &["build", "--offline", "--target", "macos_arm64", "build.omg"],
    );
    assert!(
        !built,
        "secret worker holding an active AArch64 DIT interval across park must fail closed:\n{diagnostic}"
    );
    assert!(
        diagnostic.contains("AArch64 DIT timing interval"),
        "expected AArch64 DIT suspension refusal diagnostic, got:\n{diagnostic}"
    );

    // 1b. Negative (transitive): worker holds an active AArch64 DIT frame and calls a
    //     non-secret helper `park_helper` which parks -> MUST be caught by `may_suspend`
    //     closure in fixed-activation planning and fail closed.
    let transitive_dit_across_park = make_program(
        r#"machine park_helper<'slot>(req: SharedReq<'slot>) -> |generator|::Decision reaches none suspends? {
    mutable pkt: Packet = Packet { value: 1u32 };
    suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move req, @pkt)
}"#,
        r#"    let sa: |secret|::Secret<u32> = work.seed as |secret|::Secret<u32>;
    let sb: |secret|::Secret<u32> = 12u32 as |secret|::Secret<u32>;
    let mixed: |secret|::Secret<u32> = (sa ^ sb) +% sa;
    let decision: |generator|::Decision = suspends? park_helper(move work.req);
    let _after: |secret|::Secret<u32> = mixed ^ sa;
    transition decision {
        |generator|::Decision::Stop -> 1u32,
        |generator|::Decision::Continue -> 0u32
    }"#,
    );
    let (trans_built, trans_diag) = project::check(
        "aarch64-dit-transitive-park-refused",
        &[
            ("build.omg", &dit_build),
            ("main.omg", &transitive_dit_across_park),
        ],
        &["build", "--offline", "--target", "macos_arm64", "build.omg"],
    );
    assert!(
        !trans_built,
        "secret worker transitively calling park while holding AArch64 DIT must fail closed:\n{trans_diag}"
    );
    assert!(
        trans_diag
            .contains("active AArch64 DIT timing interval cannot cross a suspension park boundary"),
        "expected transitive AArch64 DIT suspension refusal diagnostic, got:\n{trans_diag}"
    );

    // 2. Positive: secret work is isolated inside `secret_mix` which opens and restores DIT
    //    completely before `worker` parks -> MUST succeed with `--every-validator`.
    let isolated_dit_before_park = make_program(
        r#"machine secret_mix(a: u32, b: u32) reaches none {
    let sa: |secret|::Secret<u32> = a as |secret|::Secret<u32>;
    let sb: |secret|::Secret<u32> = b as |secret|::Secret<u32>;
    let _mixed: |secret|::Secret<u32> = (sa ^ sb) +% sa;
}"#,
        r#"    secret_mix(work.seed, 12u32);
    mutable pkt: Packet = Packet { value: 1u32 };
    let decision: |generator|::Decision = suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.req, @pkt);
    transition decision {
        |generator|::Decision::Stop -> 1u32,
        |generator|::Decision::Continue -> 0u32
    }"#,
    );
    let (ok, ok_diag) = project::check(
        "aarch64-dit-isolated-before-park-ok",
        &[
            ("build.omg", &dit_build),
            ("main.omg", &isolated_dit_before_park),
        ],
        &[
            "build",
            "--offline",
            "--every-validator",
            "--target",
            "macos_arm64",
            "build.omg",
        ],
    );
    assert!(
        ok,
        "isolated secret helper that restores DIT before park must build cleanly:\n{ok_diag}"
    );
}
