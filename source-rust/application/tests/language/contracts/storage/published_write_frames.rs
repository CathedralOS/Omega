// We verify published write frames end to end (`dependent_values.md#mutation-frames`), covering cross-package frame preservation, interface-identity invalidation, generic binder dependencies, ceilings, atomics, fresh backing, and save-and-restore.

#[path = "../../../support/program.rs"]
mod program;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::{Command, Stdio};

fn omega_command(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

fn emit_psi_for_source(source: &str, name: &str) -> terminal_psi::TerminalModule {
    let directory = TemporaryDirectory::create(name, false).unwrap();
    let psi_path = directory.path().join("out.psi");
    let (output, report) = program::invoke(source, &["--emit-psi", psi_path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&psi_path).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    artifact.semantic_module().clone()
}

fn emit_psi_for_build(
    directory: &Path,
    build_argument: &str,
    psi_name: &str,
) -> terminal_psi::TerminalModule {
    let psi_path = directory.join(psi_name);
    let output = omega_command(directory)
        .args([
            "build",
            "--emit-psi",
            psi_path.to_str().unwrap(),
            build_argument,
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let bytes = std::fs::read(&psi_path).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    artifact.semantic_module().clone()
}

fn find_machine<'a>(
    module: &'a terminal_psi::TerminalModule,
    name_fragment: &str,
) -> &'a terminal_psi::TerminalMachine {
    let matches: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .declaration
                .as_ref()
                .is_some_and(|machine_declaration| {
                    module
                        .identities
                        .text(machine_declaration.callable)
                        .is_some_and(|text| text.contains(name_fragment))
                })
        })
        .collect();
    assert_eq!(
        matches.len(),
        1,
        "expected unique machine matching `{name_fragment}`, found {}: {:?}",
        matches.len(),
        matches
            .iter()
            .filter_map(|machine| machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.callable)))
            .collect::<Vec<_>>()
    );
    matches[0]
}

fn portable_paths(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Option<Vec<terminal_psi::PortableWriteEntry>> {
    terminal_semantics::borrowed_storage::portable_write_frame(module, &machine.contract).unwrap()
}

fn field_names(
    paths: &Option<Vec<terminal_psi::PortableWriteEntry>>,
) -> Option<Vec<(u32, Vec<String>)>> {
    paths.as_ref().map(|rows| {
        rows.iter()
            .map(|row| match row {
                terminal_psi::PortableWriteEntry::Structural {
                    authored_parameter,
                    fields,
                } => (
                    *authored_parameter,
                    fields.iter().map(|(_, field)| field.to_string()).collect(),
                ),
                terminal_psi::PortableWriteEntry::NativeAddress { authored_parameter } => {
                    (*authored_parameter, vec!["<native-address>".to_owned()])
                }
            })
            .collect()
    })
}

/// Acceptance cases 1 & 2:
/// - A caller in another package keeps a fact about `e.owner` across `set_time(@mutable e, 5)`
///   in native and interpreted tests, using the imported published frame.
/// - Editing `set_time` to also write `entry.owner` changes its interface identity with the
///   header unchanged, and the dependent that relied on `e.owner` fails against the new frame.
#[test]
fn cross_package_published_write_frame_and_body_edit_changes_interface_identity() {
    let library_build = r#"
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "entry_lib" };
}
"#;
    let library_narrow = r#"
public data Entry [copy] { at: u64; owner: u64; }
public machine set_time(entry: @mutable Entry, time: u64)
reaches none
{
    entry.at = time;
}
"#;
    let library_widened = r#"
public data Entry [copy] { at: u64; owner: u64; }
public machine set_time(entry: @mutable Entry, time: u64)
reaches none
{
    entry.at = time;
    entry.owner = time;
}
"#;
    let application_build = r#"
use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "entry_app" };
    _ = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "../lib" }),
    );
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;
    let application_relying_on_owner = r#"
use {entry_lib}/main.omg as entry_lib;

machine verify_owner(e: |entry_lib|::Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{
    mutable updated_e: |entry_lib|::Entry = e;
    |entry_lib|::set_time(@mutable updated_e, 5u64);
    updated_e.owner
}

machine main() crashes? Trap {
    mutable e: |entry_lib|::Entry = |entry_lib|::Entry { at: 1u64, owner: 42u64 };
    let owner: u64 = verify_owner(e);
    transition owner == 42u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let application_unconstrained = r#"
use {entry_lib}/main.omg as entry_lib;

machine main() {
    mutable e: |entry_lib|::Entry = |entry_lib|::Entry { at: 1u64, owner: 42u64 };
    |entry_lib|::set_time(@mutable e, 5u64);
}
"#;

    // 1. Positive cross-package execution in BOTH Psi and native, plus Psi inspection.
    let directory = program::project::stage(
        "published-write-frame-cross-pkg",
        &[
            ("lib/build.omg", library_build),
            ("lib/main.omg", library_narrow),
            ("app/build.omg", application_build),
            ("app/main.omg", application_relying_on_owner),
        ],
    );
    let application_directory = directory.path().join("app");
    let psi_run = omega_command(&application_directory)
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\n{}",
        String::from_utf8_lossy(&psi_run.stderr)
    );
    let native = program::project::build_and_run_command(
        omega_command(&application_directory).args(["build", "build.omg"]),
    );
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let guest = native.execution.unwrap();
    assert!(guest.status.success(), "{guest:?}");

    let narrow_module = emit_psi_for_build(&application_directory, "build.omg", "narrow.psi");
    let narrow_set_time = find_machine(&narrow_module, "set_time");
    assert_eq!(
        field_names(&portable_paths(&narrow_module, narrow_set_time)),
        Some(vec![(0, vec!["at".to_owned()])]),
    );
    let narrow_contract_commitment = narrow_set_time.declaration.as_ref().unwrap().contract;

    // 2. Edit `set_time`'s body to also write `entry.owner` (header unchanged):
    //    - dependent `app` relying on `e.owner` MUST fail verification.
    std::fs::write(directory.path().join("lib/main.omg"), library_widened).unwrap();
    let widened_check = omega_command(&application_directory)
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !widened_check.status.success(),
        "dependent relying on e.owner must fail after widening set_time"
    );

    //    - compiling an unconstrained caller emits the widened published frame AND
    //      a DIFFERENT `declaration.contract` (interface identity) with unchanged header.
    std::fs::write(
        application_directory.join("main.omg"),
        application_unconstrained,
    )
    .unwrap();
    let widened_module = emit_psi_for_build(&application_directory, "build.omg", "widened.psi");
    let widened_set_time = find_machine(&widened_module, "set_time");
    assert_eq!(
        field_names(&portable_paths(&widened_module, widened_set_time)),
        Some(vec![
            (0, vec!["at".to_owned()]),
            (0, vec!["owner".to_owned()]),
        ]),
    );
    let widened_contract_commitment = widened_set_time.declaration.as_ref().unwrap().contract;
    assert_ne!(
        narrow_contract_commitment, widened_contract_commitment,
        "widening set_time's body write frame must change its contract commitment even with an unchanged header"
    );
}

/// Acceptance case 3 & Decision 5:
/// - `apply<set_time>` publishes `e.at`; a second selection writing the whole entry publishes
///   the whole entry.
/// - `apply` and `forward` publish their write-frame dependency term as a row of static binder
///   contract dependencies, and tampering with it is refused.
#[test]
fn generic_apply_and_forward_publish_write_frame_dependency_and_refuse_tampering() {
    let prelude = r#"
public data Entry [copy] { at: u64; owner: u64; }
public data UpdateEntry = machine(entry: @mutable Entry, time: u64) reaches none;

public machine set_time(entry: @mutable Entry, time: u64)
reaches none
{
    entry.at = time;
}

public machine reset_entry(entry: @mutable Entry, time: u64)
reaches none
{
    $entry = Entry { at: time, owner: 0u64 };
}

public machine apply<const F: UpdateEntry>(entry: @mutable Entry, time: u64)
reaches none
{
    F(entry, time);
}

public machine forward<const G: UpdateEntry>(entry: @mutable Entry, time: u64)
reaches none
{
    apply::<G>(entry, time);
}
"#;
    let positive = format!(
        r#"{prelude}
machine keep_via_apply(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{{
    mutable updated_e: Entry = e;
    apply::<set_time>(@mutable updated_e, 5u64);
    updated_e.owner
}}

machine keep_via_forward(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{{
    mutable updated_e: Entry = e;
    forward::<set_time>(@mutable updated_e, 5u64);
    updated_e.owner
}}

machine touch_whole(e: Entry) {{
    mutable updated_e: Entry = e;
    apply::<reset_entry>(@mutable updated_e, 5u64);
}}

machine main() crashes? Trap {{
    let e1: Entry = Entry {{ at: 1u64, owner: 42u64 }};
    let e2: Entry = Entry {{ at: 2u64, owner: 42u64 }};
    let e3: Entry = Entry {{ at: 3u64, owner: 42u64 }};
    let a: u64 = keep_via_apply(e1);
    let b: u64 = keep_via_forward(e2);
    touch_whole(e3);
    transition a == 42u64 && b == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&positive);

    let module = emit_psi_for_source(&positive, "apply-write-frames");
    let apply_set_time = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    application.forwarded_calls.is_empty()
                        && application.calls.len() == 1
                        && field_names(&portable_paths(&module, machine))
                            == Some(vec![(0, vec!["at".to_owned()])])
                })
        })
        .expect("apply<set_time> must publish entry.at and retain its closed reach application");
    let apply_whole = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    application.forwarded_calls.is_empty()
                        && application.calls.len() == 1
                        && field_names(&portable_paths(&module, machine)) == Some(vec![(0, vec![])])
                })
        })
        .expect("apply<reset_entry> must publish the whole entry");
    let forward_set_time = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    !application.forwarded_calls.is_empty()
                        && field_names(&portable_paths(&module, machine))
                            == Some(vec![(0, vec!["at".to_owned()])])
                })
        })
        .expect(
            "forward<set_time> must compose apply's write-frame dependency and publish entry.at",
        );

    let expected_term = Some(terminal_psi::ContractDependency {
        concrete: Vec::new(),
        parameters: vec![
            terminal_psi::WriteFrameBinderMapping::Invoked { binder: 0 },
            terminal_psi::WriteFrameBinderMapping::Formal {
                binder: 0,
                callee_formal: 0,
                target: terminal_psi::WriteFrameTarget::Exact {
                    formal: 0,
                    fields: Vec::new(),
                },
            },
        ],
    });
    assert_eq!(
        apply_set_time
            .closed_reach_application
            .as_ref()
            .unwrap()
            .write_frame_dependency,
        expected_term
    );
    assert_eq!(
        apply_whole
            .closed_reach_application
            .as_ref()
            .unwrap()
            .write_frame_dependency,
        expected_term
    );
    assert_eq!(
        forward_set_time
            .closed_reach_application
            .as_ref()
            .unwrap()
            .write_frame_dependency,
        expected_term
    );

    // Tampering `write_frame_dependency` (clearing binder projections) must be caught.
    let mut tampered = module.clone();
    let owner = tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == forward_set_time.id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let reach_application = owner.closed_reach_application.as_mut().unwrap();
    reach_application.write_frame_dependency = Some(terminal_psi::ContractDependency::default());
    reach_application.template_commitment = terminal_psi::closed_reach_template_commitment(
        reach_application.template_base_commitment,
        reach_application.parameters(),
        &reach_application.suspension_dependency,
        &reach_application.blocking_dependency,
        &reach_application.crash_dependencies,
        &reach_application.termination_dependency,
        &reach_application.write_frame_dependency,
        |_| None,
        |formal, fields| {
            terminal_semantics::borrowed_storage::portable_write_path(
                &module,
                &owner_contract,
                formal,
                fields,
            )
        },
    )
    .unwrap();
    assert!(
        terminal_semantics::closed_reach::validate_closed_reach_applications(&tampered).is_err(),
        "dropping write-frame binder projections must fail closed reach validation"
    );

    // Negative twin: `apply::<reset_entry>` cannot preserve `e.owner`.
    let negative = format!(
        r#"{prelude}
machine bad(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{{
    mutable updated_e: Entry = e;
    apply::<reset_entry>(@mutable updated_e, 5u64);
    updated_e.owner
}}
machine main() {{}}
"#
    );
    let (output, report) = program::invoke(&negative, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

/// Acceptance case 4:
/// A static requirement call takes the selected conformer's published frame.
#[test]
fn static_requirement_call_takes_selected_conformer_published_frame() {
    let prelude = r#"
public data Entry [copy] { at: u64; owner: u64; }

public trait Updater {
    machine update(entry: @mutable Entry, time: u64) reaches none;
}

public TimeOnly satisfies Updater {
    machine update(entry: @mutable Entry, time: u64) reaches none {
        entry.at = time;
    }
}

public WholeEntry satisfies Updater {
    machine update(entry: @mutable Entry, time: u64) reaches none {
        $entry = Entry { at: time, owner: 0u64 };
    }
}

public machine run<const U: Updater>(entry: @mutable Entry, time: u64)
reaches none
{
    U::update(entry, time);
}
"#;
    let positive = format!(
        r#"{prelude}
machine check_time_only(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{{
    mutable updated_e: Entry = e;
    run::<TimeOnly>(@mutable updated_e, 5u64);
    updated_e.owner
}}
machine main() crashes? Trap {{
    let e: Entry = Entry {{ at: 1u64, owner: 42u64 }};
    let owner: u64 = check_time_only(e);
    transition owner == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&positive);

    let negative = format!(
        r#"{prelude}
machine check_whole(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{{
    mutable updated_e: Entry = e;
    run::<WholeEntry>(@mutable updated_e, 5u64);
    updated_e.owner
}}
machine main() {{}}
"#
    );
    let (output, report) = program::invoke(&negative, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

/// Acceptance case 5 & Decisions 4, 11:
/// A call through a runtime callable field and a boundary operation uses the ceiling;
/// a requirement stating `ensures entry.owner == old(entry.owner)` returns the value fact.
#[test]
fn runtime_callable_and_boundary_use_ceiling_while_ensures_old_returns_value_fact() {
    let runtime_without_ensures = r#"
public data Entry [copy] { at: u64; owner: u64; }
public data Op = machine(entry: @mutable Entry, time: u64) reaches none;
public data Holder { op: Op; }

public machine set_time(entry: @mutable Entry, time: u64)
reaches none
{
    entry.at = time;
}

machine call_opaque(holder: @Holder, e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{
    mutable updated_e: Entry = e;
    let f: Op = holder.op;
    invoke f(@mutable updated_e, 5u64);
    updated_e.owner
}

machine main() {
    let h: Holder = Holder { op: set_time };
    let e: Entry = Entry { at: 1u64, owner: 42u64 };
    let _owner: u64 = call_opaque(@h, e);
}
"#;
    let (output, report) = program::invoke(runtime_without_ensures, &["--check"]);
    assert!(
        !output.status.success(),
        "runtime callable field without ensures must use ceiling: {report}"
    );

    let runtime_with_ensures = r#"
public data Entry [copy] { at: u64; owner: u64; }
public data PreservingOp = machine(entry: @mutable Entry, time: u64)
reaches none
ensures entry.owner == old(entry.owner);
public data Holder { op: PreservingOp; }

public machine set_time(entry: @mutable Entry, time: u64)
reaches none
ensures entry.owner == old(entry.owner)
{
    entry.at = time;
}

machine call_preserving(holder: @Holder, e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{
    mutable updated_e: Entry = e;
    let f: PreservingOp = holder.op;
    invoke f(@mutable updated_e, 5u64);
    updated_e.owner
}

machine main() crashes? Trap {
    let h: Holder = Holder { op: set_time };
    let e: Entry = Entry { at: 1u64, owner: 42u64 };
    let owner: u64 = call_preserving(@h, e);
    transition owner == 42u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(runtime_with_ensures);

    // Boundary operation: ceiling without `ensures`, value fact returned with `ensures`.
    let boundary_build = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "boundary_frame" };
    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, linux_x86_64);
    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, linux_arm64);
    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, macos_arm64);
    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, macos_x86_64);
    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, windows_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;
    let boundary_without_ensures = r#"
public data Entry [copy] { at: u64; owner: u64; }
public boundary trait EntryClock {
    machine stamp(entry: @mutable Entry, time: u64) reaches none;
}
public LocalClock satisfies EntryClock {
    machine stamp(entry: @mutable Entry, time: u64) reaches none {
        entry.at = time;
    }
}
machine call_boundary(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{
    mutable updated_e: Entry = e;
    EntryClock::stamp(@mutable updated_e, 5u64);
    updated_e.owner
}
machine main() {
    let e: Entry = Entry { at: 1u64, owner: 42u64 };
    let _owner: u64 = call_boundary(e);
}
"#;
    let negative_directory = program::project::stage(
        "boundary-write-frame-neg",
        &[
            ("build.omg", boundary_build),
            ("main.omg", boundary_without_ensures),
        ],
    );
    let negative_output = omega_command(negative_directory.path())
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !negative_output.status.success(),
        "boundary operation without ensures must use ceiling even when provider only writes entry.at"
    );

    let boundary_with_ensures = r#"
public data Entry [copy] { at: u64; owner: u64; }
public boundary trait EntryClock {
    machine stamp(entry: @mutable Entry, time: u64)
    reaches none
    ensures entry.owner == old(entry.owner);
}
public LocalClock satisfies EntryClock {
    machine stamp(entry: @mutable Entry, time: u64)
    reaches none
    ensures entry.owner == old(entry.owner)
    {
        entry.at = time;
    }
}
machine call_boundary(e: Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64
{
    mutable updated_e: Entry = e;
    EntryClock::stamp(@mutable updated_e, 5u64);
    updated_e.owner
}
machine main() crashes? Trap {
    let e: Entry = Entry { at: 1u64, owner: 42u64 };
    let owner: u64 = call_boundary(e);
    transition owner == 42u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let positive_directory = program::project::stage(
        "boundary-write-frame-pos",
        &[
            ("build.omg", boundary_build),
            ("main.omg", boundary_with_ensures),
        ],
    );
    let psi_run = omega_command(positive_directory.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\n{}",
        String::from_utf8_lossy(&psi_run.stderr)
    );
    let native = program::project::build_and_run_command(
        omega_command(positive_directory.path()).args(["build", "build.omg"]),
    );
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    assert!(native.execution.unwrap().status.success());
}

/// Acceptance case 6 & Decision 8:
/// An atomic store through a shared reference appears in the published frame.
#[test]
fn atomic_store_through_shared_reference_appears_in_published_frame() {
    let source = r#"
public data SharedEntry { counter: AtomicU64; owner: u64; }

public machine bump(entry: @SharedEntry, value: u64)
reaches none
{
    entry.counter.store(value, Publish);
}

machine verify_owner(entry: @SharedEntry) -> u64
requires entry.owner == 42u64
ensures result == 42u64
{
    bump(entry, 7u64);
    entry.owner
}

machine main() crashes? Trap {
    mutable e: SharedEntry;
    e.owner = 42u64;
    let owner: u64 = verify_owner(@e);
    let count: u64 = e.counter.load(Receive);
    transition owner == 42u64 && count == 7u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    let module = emit_psi_for_source(source, "atomic-write-frame");
    let bump = find_machine(&module, "bump");
    assert_eq!(
        field_names(&portable_paths(&module, bump)),
        Some(vec![(0, vec!["counter".to_owned()])]),
        "atomic store through a shared reference must appear in the published write frame"
    );
}

/// Acceptance case 7 & Decision 9:
/// `push` that allocates fresh backing, fills it and installs it publishes `vec`;
/// a machine that writes only locals publishes an empty frame.
#[test]
fn fresh_backing_push_publishes_vec_and_local_only_publishes_empty_frame() {
    let source = r#"
public data SmallVec [copy] { buf: [u64; 4]; len: u64; }
public data Entry [copy] { at: u64; owner: u64; }

public machine push_fresh(vec: @mutable SmallVec, value: u64)
reaches none
{
    mutable fresh: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    fresh[0] = value;
    $vec = SmallVec { buf: fresh, len: 1u64 };
}

public machine local_only_scalar(n: u64) -> u64
reaches none
{
    mutable x: u64 = n;
    x = 7u64;
    x
}

public machine local_only_struct(entry: @mutable Entry) -> u64
reaches none
{
    mutable scratch: Entry = Entry { at: 1u64, owner: 2u64 };
    scratch.at = 9u64;
    scratch.at
}

machine verify_local_only(e: Entry) -> u64
requires e.at == 10u64, e.owner == 42u64
ensures result == 52u64
{
    mutable updated_e: Entry = e;
    let _scratch: u64 = local_only_struct(@mutable updated_e);
    updated_e.at + updated_e.owner
}

machine main() crashes? Trap {
    mutable v: SmallVec = SmallVec { buf: [0u64, 0u64, 0u64, 0u64], len: 0u64 };
    push_fresh(@mutable v, 19u64);
    let s: u64 = local_only_scalar(3u64);
    let e: Entry = Entry { at: 10u64, owner: 42u64 };
    let sum: u64 = verify_local_only(e);
    transition v.buf[0] == 19u64 && v.len == 1u64 && s == 7u64 && sum == 52u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    let module = emit_psi_for_source(source, "fresh-and-local-write-frame");
    let push_fresh = find_machine(&module, "push_fresh");
    let local_scalar = find_machine(&module, "local_only_scalar");
    let local_struct = find_machine(&module, "local_only_struct");
    assert_eq!(
        field_names(&portable_paths(&module, push_fresh)),
        Some(vec![(0, vec![])]),
        "push installing fresh initialized backing publishes vec whole"
    );
    assert_eq!(
        field_names(&portable_paths(&module, local_scalar)),
        Some(vec![]),
        "scalar local-only machine must publish a complete empty frame (not None)"
    );
    assert_eq!(
        field_names(&portable_paths(&module, local_struct)),
        Some(vec![]),
        "struct local-only machine must publish a complete empty frame"
    );
}

/// Acceptance case 8 & Decisions 6, 10:
/// A save and restore of one element lists that element's place (whole indexed collection).
#[test]
fn save_and_restore_of_element_lists_that_element_place() {
    let prelude = r#"
public data SlotBox [copy] { items: [u64; 4]; owner: u64; }

public machine touch_element(slots: @mutable SlotBox, index: u64)
requires index < 4u64
reaches none
{
    let saved: u64 = slots.items[index];
    slots.items[index] = 99u64;
    slots.items[index] = saved;
}
"#;
    let positive = format!(
        r#"{prelude}
machine keep_owner(slots: SlotBox) -> u64
requires slots.owner == 42u64
ensures result == 42u64
{{
    mutable updated_slots: SlotBox = slots;
    touch_element(@mutable updated_slots, 1u64);
    updated_slots.owner
}}

machine main() crashes? Trap {{
    let slots: SlotBox = SlotBox {{ items: [1u64, 7u64, 3u64, 4u64], owner: 42u64 }};
    let owner: u64 = keep_owner(slots);
    transition owner == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&positive);

    let module = emit_psi_for_source(&positive, "save-restore-element-write-frame");
    let touch = find_machine(&module, "touch_element");
    assert_eq!(
        field_names(&portable_paths(&module, touch)),
        Some(vec![(0, vec!["items".to_owned()])]),
        "saving and restoring an indexed element must list the indexed place whole"
    );

    // Negative twin: caller cannot rely on `slots.items[1]` surviving across save-and-restore.
    let negative = format!(
        r#"{prelude}
machine rely_on_restored_element(slots: SlotBox) -> u64
requires slots.items[1] == 7u64
ensures result == 7u64
{{
    mutable updated_slots: SlotBox = slots;
    touch_element(@mutable updated_slots, 1u64);
    updated_slots.items[1]
}}
machine main() {{}}
"#
    );
    let (output, report) = program::invoke(&negative, &["--check"]);
    assert!(
        !output.status.success(),
        "save-and-restore still writes slots.items, so caller cannot keep slots.items[1]: {report}"
    );
}

#[test]
fn forwarded_buffer_writes_preserve_only_unmodified_cursor_bounds() {
    let build = include_str!("../../../fixtures/ownership/run/provider_slice_store/build.omg");
    // One helper forwards a whole view. Its caller sees an element write.
    // Both describe the buffer's backing, separate from the cursor.
    let source = r#"
use {system}/virtual_memory/dynamic_buffer.omg as dyn;

public data State [linear] {
    cursor: u64;
    buffer: |dyn|::DynamicBuffer<u32>;
}

machine clear(slots: @mutable [u32], i: u64)
    requires i <= slots.length
    terminates by slots.length - i {
    match i < slots.length {
        true -> {
            slots[i] = 0u32;
            clear(slots, i + 1u64)
        },
        false -> {}
    };
}

machine clear_all(slots: @mutable [u32]) {
    clear(slots, 0u64)
}

machine clear_forwarded(slots: @mutable [u32]) {
    clear_all(slots)
}

machine reset(state: @mutable State) {
    let slots: @mutable [u32] = |dyn|::as_mut_slice::<u32>(@mutable state.buffer);
    clear_forwarded(slots)
}

public machine read(state: @mutable State, values: @[u32]) -> u32 {
    let result: u32 = match state.cursor < values.length {
        true -> {
            reset(state);
            values[state.cursor]
        },
        false -> 0u32
    };
    result
}

machine main() {}
"#;
    let check = |source: &str| {
        let project = program::project::stage(
            "forwarded-buffer-write",
            &[("build.omg", build), ("main.omg", source)],
        );
        program::observations::run(&project, &["--check"], &["build.omg"])
    };
    let (output, report) = check(source);
    assert!(output.status.success(), "{report}");

    let changed = source.replace(
        "clear_forwarded(slots)",
        "clear_forwarded(slots); state.cursor = 18446744073709551615u64;",
    );
    let (output, report) = check(&changed);
    assert!(
        !output.status.success() && report.contains("cannot prove index is within length"),
        "{report}"
    );
}
