// We verify published write frames end to end (`dependent_values.md#mutation-frames`), covering cross-package frame preservation, interface-identity invalidation, generic binder dependencies, ceilings, atomics, fresh backing, and save-and-restore.

#[path = "../../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../../support/program.rs"]
mod program;

use platform_custody::temporary_directory::TemporaryDirectory;
use program::project;
use std::path::Path;

const FIVE_HOSTED_TARGETS: &[&str] = &[
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
    "windows_x86_64",
];

fn load_emitted_module(psi_path: &Path) -> terminal_psi::TerminalModule {
    let bytes = std::fs::read(psi_path).unwrap();
    terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .unwrap()
        .semantic_module()
        .clone()
}

fn emit_psi_for_source(source: &str, directory_prefix: &str) -> terminal_psi::TerminalModule {
    let scratch_directory = TemporaryDirectory::create(directory_prefix, false).unwrap();
    let psi_path = scratch_directory.path().join("out.psi");
    let (output, report) = program::invoke(source, &["--emit-psi", psi_path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    load_emitted_module(&psi_path)
}

fn emit_psi_for_build(
    project_directory: &Path,
    build_argument: &str,
    psi_filename: &str,
) -> terminal_psi::TerminalModule {
    let psi_path = project_directory.join(psi_filename);
    let output = project::isolated_omega_command(project_directory)
        .args([
            "build",
            "--emit-psi",
            psi_path.to_str().unwrap(),
            build_argument,
        ])
        .output()
        .unwrap();
    project::assert_output_succeeds(&output, "emit-psi failed");
    load_emitted_module(&psi_path)
}

fn assert_build_runs_in_psi_and_native(application_directory: &Path) {
    let psi_run = project::isolated_omega_command(application_directory)
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_succeeds(&psi_run, "Psi run failed");
    let native = project::build_and_run_command(
        project::isolated_omega_command(application_directory).args(["build", "build.omg"]),
    );
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let execution = native.execution.unwrap();
    assert!(execution.status.success(), "{execution:?}");
}

fn find_machine<'a>(
    module: &'a terminal_psi::TerminalModule,
    name_fragment: &str,
) -> &'a terminal_psi::TerminalMachine {
    let matches: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| {
            machine.declaration.as_ref().is_some_and(|declaration| {
                module
                    .identities
                    .text(declaration.callable)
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
    let lib_manifest = build_manifest::package_manifest("entry_lib", "", "");
    let lib_narrow = "public data Entry [copy] { at: u64; owner: u64; }\npublic machine set_time(entry: @mutable Entry, time: u64) reaches none { entry.at = time; }\n";
    let lib_widened =
        lib_narrow.replace("entry.at = time;", "entry.at = time; entry.owner = time;");
    let app_manifest = format!(
        "use {{omega}}/build/dependency.omg;\n{}",
        build_manifest::hosted_application_manifest(
            "entry_app",
            "|app|::main",
            FIVE_HOSTED_TARGETS,
            &[],
            &[],
            &[],
            "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"../lib\" }));",
        )
    );
    let app_relying_on_owner = r#"use {entry_lib}/main.omg as entry_lib;
machine verify_owner(e: |entry_lib|::Entry) -> u64
requires e.owner == 42u64
ensures result == 42u64 {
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
    let app_unconstrained = "use {entry_lib}/main.omg as entry_lib;\nmachine main() {\n    mutable e: |entry_lib|::Entry = |entry_lib|::Entry { at: 1u64, owner: 42u64 };\n    |entry_lib|::set_time(@mutable e, 5u64);\n}\n";

    // 1. Positive cross-package execution in BOTH Psi and native, plus Psi inspection.
    let scratch_directory = project::stage(
        "published-write-frame-cross-pkg",
        &[
            ("lib/build.omg", &lib_manifest),
            ("lib/main.omg", lib_narrow),
            ("app/build.omg", &app_manifest),
            ("app/main.omg", app_relying_on_owner),
        ],
    );
    let app_directory = scratch_directory.path().join("app");
    assert_build_runs_in_psi_and_native(&app_directory);

    let narrow_module = emit_psi_for_build(&app_directory, "build.omg", "narrow.psi");
    let narrow_set_time = find_machine(&narrow_module, "set_time");
    assert_eq!(
        field_names(&portable_paths(&narrow_module, narrow_set_time)),
        Some(vec![(0, vec!["at".to_owned()])]),
    );
    let narrow_contract_commitment = narrow_set_time.declaration.as_ref().unwrap().contract;

    // 2. Edit `set_time`'s body to also write `entry.owner` (header unchanged):
    //    - dependent `app` relying on `e.owner` MUST fail verification.
    std::fs::write(scratch_directory.path().join("lib/main.omg"), lib_widened).unwrap();
    let widened_check = project::isolated_omega_command(&app_directory)
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !widened_check.status.success(),
        "dependent relying on e.owner must fail after widening set_time"
    );

    //    - compiling an unconstrained caller emits the widened published frame AND
    //      a DIFFERENT `declaration.contract` (interface identity) with unchanged header.
    std::fs::write(app_directory.join("main.omg"), app_unconstrained).unwrap();
    let widened_module = emit_psi_for_build(&app_directory, "build.omg", "widened.psi");
    let widened_set_time = find_machine(&widened_module, "set_time");
    assert_eq!(
        field_names(&portable_paths(&widened_module, widened_set_time)),
        Some(vec![
            (0, vec!["at".to_owned()]),
            (0, vec!["owner".to_owned()]),
        ]),
    );
    assert_ne!(
        narrow_contract_commitment,
        widened_set_time.declaration.as_ref().unwrap().contract,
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
public machine set_time(entry: @mutable Entry, time: u64) reaches none { entry.at = time; }
public machine reset_entry(entry: @mutable Entry, time: u64) reaches none { $entry = Entry { at: time, owner: 0u64 }; }
public machine apply<const F: UpdateEntry>(entry: @mutable Entry, time: u64) reaches none { F(entry, time); }
public machine forward<const G: UpdateEntry>(entry: @mutable Entry, time: u64) reaches none { apply::<G>(entry, time); }
"#;
    let positive = format!(
        "{prelude}
machine keep_via_apply(e: Entry) -> u64 requires e.owner == 42u64 ensures result == 42u64 {{
    mutable updated_e: Entry = e; apply::<set_time>(@mutable updated_e, 5u64); updated_e.owner
}}
machine keep_via_forward(e: Entry) -> u64 requires e.owner == 42u64 ensures result == 42u64 {{
    mutable updated_e: Entry = e; forward::<set_time>(@mutable updated_e, 5u64); updated_e.owner
}}
machine touch_whole(e: Entry) {{ mutable updated_e: Entry = e; apply::<reset_entry>(@mutable updated_e, 5u64); }}
machine main() crashes? Trap {{
    let e1: Entry = Entry {{ at: 1u64, owner: 42u64 }};
    let e2: Entry = Entry {{ at: 2u64, owner: 42u64 }};
    let e3: Entry = Entry {{ at: 3u64, owner: 42u64 }};
    let first: u64 = keep_via_apply(e1);
    let second: u64 = keep_via_forward(e2);
    touch_whole(e3);
    transition first == 42u64 && second == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"
    );
    program::assert_silent_return(&positive);

    let module = emit_psi_for_source(&positive, "apply-write-frames");
    let find_closed_reach = |want_forwarded: bool, expected_fields: Vec<String>, message: &str| {
        module
            .machines
            .iter()
            .find(|machine| {
                machine
                    .closed_reach_application
                    .as_ref()
                    .is_some_and(|application| {
                        application.forwarded_calls.is_empty() != want_forwarded
                            && (want_forwarded || application.calls.len() == 1)
                            && field_names(&portable_paths(&module, machine))
                                == Some(vec![(0, expected_fields.clone())])
                    })
            })
            .expect(message)
    };
    let apply_set_time = find_closed_reach(
        false,
        vec!["at".to_owned()],
        "apply<set_time> must publish entry.at and retain its closed reach application",
    );
    let apply_whole = find_closed_reach(
        false,
        vec![],
        "apply<reset_entry> must publish the whole entry",
    );
    let forward_set_time = find_closed_reach(
        true,
        vec!["at".to_owned()],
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
    for machine in [apply_set_time, apply_whole, forward_set_time] {
        assert_eq!(
            machine
                .closed_reach_application
                .as_ref()
                .unwrap()
                .write_frame_dependency,
            expected_term
        );
    }

    // Tampering `write_frame_dependency` (clearing binder projections) must be caught.
    let mut tampered = module.clone();
    let owner = tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == forward_set_time.id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.write_frame_dependency = Some(terminal_psi::ContractDependency::default());
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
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
        "{prelude}
machine bad(e: Entry) -> u64 requires e.owner == 42u64 ensures result == 42u64 {{
    mutable updated_e: Entry = e; apply::<reset_entry>(@mutable updated_e, 5u64); updated_e.owner
}}
machine main() {{}}"
    );
    program::assert_check_refused(&negative, &[]);
}

/// Acceptance case 4:
/// A static requirement call takes the selected conformer's published frame.
#[test]
fn static_requirement_call_takes_selected_conformer_published_frame() {
    let prelude = r#"
public data Entry [copy] { at: u64; owner: u64; }
public trait Updater { machine update(entry: @mutable Entry, time: u64) reaches none; }
public TimeOnly satisfies Updater { machine update(entry: @mutable Entry, time: u64) reaches none { entry.at = time; } }
public WholeEntry satisfies Updater { machine update(entry: @mutable Entry, time: u64) reaches none { $entry = Entry { at: time, owner: 0u64 }; } }
public machine run<const U: Updater>(entry: @mutable Entry, time: u64) reaches none { U::update(entry, time); }
"#;
    let positive = format!(
        "{prelude}
machine check_time_only(e: Entry) -> u64 requires e.owner == 42u64 ensures result == 42u64 {{
    mutable updated_e: Entry = e; run::<TimeOnly>(@mutable updated_e, 5u64); updated_e.owner
}}
machine main() crashes? Trap {{
    let e: Entry = Entry {{ at: 1u64, owner: 42u64 }};
    let owner: u64 = check_time_only(e);
    transition owner == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"
    );
    program::assert_silent_return(&positive);

    let negative = format!(
        "{prelude}
machine check_whole(e: Entry) -> u64 requires e.owner == 42u64 ensures result == 42u64 {{
    mutable updated_e: Entry = e; run::<WholeEntry>(@mutable updated_e, 5u64); updated_e.owner
}}
machine main() {{}}"
    );
    program::assert_check_refused(&negative, &[]);
}

/// Acceptance case 5 & Decisions 4, 11:
/// A call through a runtime callable field and a boundary operation uses the ceiling;
/// a requirement stating `ensures entry.owner == old(entry.owner)` returns the value fact.
#[test]
fn runtime_callable_and_boundary_use_ceiling_while_ensures_old_returns_value_fact() {
    let runtime_program = |ensures_clause: &str, check_main: bool| {
        let main_body = if check_main {
            "machine main() crashes? Trap {\n    let holder: Holder = Holder { op: set_time };\n    let entry: Entry = Entry { at: 1u64, owner: 42u64 };\n    let owner: u64 = call_op(@holder, entry);\n    transition owner == 42u64 { true -> done(), false -> wrong() }\n    machine done() {}\n    machine wrong() crashes? Trap { crash Trap; }\n}"
        } else {
            "machine main() {\n    let holder: Holder = Holder { op: set_time };\n    let entry: Entry = Entry { at: 1u64, owner: 42u64 };\n    let _owner: u64 = call_op(@holder, entry);\n}"
        };
        format!(
            "public data Entry [copy] {{ at: u64; owner: u64; }}\n\
             public data Op = machine(entry: @mutable Entry, time: u64) reaches none {ensures_clause};\n\
             public data Holder {{ op: Op; }}\n\
             public machine set_time(entry: @mutable Entry, time: u64) reaches none {ensures_clause} {{ entry.at = time; }}\n\
             machine call_op(holder: @Holder, entry: Entry) -> u64 requires entry.owner == 42u64 ensures result == 42u64 {{\n\
                 mutable updated_e: Entry = entry;\n\
                 let callee: Op = holder.op;\n\
                 invoke callee(@mutable updated_e, 5u64);\n\
                 updated_e.owner\n\
             }}\n\
             {main_body}\n"
        )
    };
    program::assert_check_refused(&runtime_program("", false), &[]);
    program::assert_silent_return(&runtime_program(
        "ensures entry.owner == old(entry.owner)",
        true,
    ));

    // Boundary operation: ceiling without `ensures`, value fact returned with `ensures`.
    let provider_selections: String = FIVE_HOSTED_TARGETS
        .iter()
        .map(|target_name| {
            format!(
                "    Build::select_provider::<|app|::EntryClock, |app|::LocalClock>(builder, {target_name});\n"
            )
        })
        .collect();
    let boundary_manifest = build_manifest::hosted_application_manifest(
        "boundary_frame",
        "|app|::main",
        FIVE_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        &provider_selections,
    );
    let boundary_program = |ensures_clause: &str, check_main: bool| {
        let main_body = if check_main {
            "machine main() crashes? Trap {\n    let entry: Entry = Entry { at: 1u64, owner: 42u64 };\n    let owner: u64 = call_boundary(entry);\n    transition owner == 42u64 { true -> done(), false -> wrong() }\n    machine done() {}\n    machine wrong() crashes? Trap { crash Trap; }\n}"
        } else {
            "machine main() {\n    let entry: Entry = Entry { at: 1u64, owner: 42u64 };\n    let _owner: u64 = call_boundary(entry);\n}"
        };
        format!(
            "public data Entry [copy] {{ at: u64; owner: u64; }}\n\
             public boundary trait EntryClock {{ machine stamp(entry: @mutable Entry, time: u64) reaches none {ensures_clause}; }}\n\
             public LocalClock satisfies EntryClock {{ machine stamp(entry: @mutable Entry, time: u64) reaches none {ensures_clause} {{ entry.at = time; }} }}\n\
             machine call_boundary(entry: Entry) -> u64 requires entry.owner == 42u64 ensures result == 42u64 {{\n\
                 mutable updated_e: Entry = entry;\n\
                 EntryClock::stamp(@mutable updated_e, 5u64);\n\
                 updated_e.owner\n\
             }}\n\
             {main_body}\n"
        )
    };
    let negative_directory = project::stage(
        "boundary-write-frame-neg",
        &[
            ("build.omg", &boundary_manifest),
            ("main.omg", &boundary_program("", false)),
        ],
    );
    let negative_output = project::isolated_omega_command(negative_directory.path())
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !negative_output.status.success(),
        "boundary operation without ensures must use ceiling even when provider only writes entry.at"
    );

    let positive_directory = project::stage(
        "boundary-write-frame-pos",
        &[
            ("build.omg", &boundary_manifest),
            (
                "main.omg",
                &boundary_program("ensures entry.owner == old(entry.owner)", true),
            ),
        ],
    );
    assert_build_runs_in_psi_and_native(positive_directory.path());
}

/// Acceptance case 6 & Decision 8:
/// An atomic store through a shared reference appears in the published frame.
#[test]
fn atomic_store_through_shared_reference_appears_in_published_frame() {
    let source = r#"
public data SharedEntry { counter: AtomicU64; owner: u64; }
public machine bump(entry: @SharedEntry, value: u64) reaches none { entry.counter.store(value, Publish); }
machine verify_owner(entry: @SharedEntry) -> u64 requires entry.owner == 42u64 ensures result == 42u64 {
    bump(entry, 7u64);
    entry.owner
}
machine main() crashes? Trap {
    mutable entry: SharedEntry;
    entry.owner = 42u64;
    let owner: u64 = verify_owner(@entry);
    let count: u64 = entry.counter.load(Receive);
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
public machine push_fresh(vec: @mutable SmallVec, value: u64) reaches none {
    mutable fresh: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    fresh[0] = value;
    $vec = SmallVec { buf: fresh, len: 1u64 };
}
public machine local_only_scalar(n: u64) -> u64 reaches none { mutable value: u64 = n; value = 7u64; value }
public machine local_only_struct(entry: @mutable Entry) -> u64 reaches none {
    mutable scratch: Entry = Entry { at: 1u64, owner: 2u64 };
    scratch.at = 9u64;
    scratch.at
}
machine verify_local_only(entry: Entry) -> u64 requires entry.at == 10u64, entry.owner == 42u64 ensures result == 52u64 {
    mutable updated_e: Entry = entry;
    let _scratch: u64 = local_only_struct(@mutable updated_e);
    updated_e.at + updated_e.owner
}
machine main() crashes? Trap {
    mutable vec: SmallVec = SmallVec { buf: [0u64, 0u64, 0u64, 0u64], len: 0u64 };
    push_fresh(@mutable vec, 19u64);
    let scalar: u64 = local_only_scalar(3u64);
    let entry: Entry = Entry { at: 10u64, owner: 42u64 };
    let sum: u64 = verify_local_only(entry);
    transition vec.buf[0] == 19u64 && vec.len == 1u64 && scalar == 7u64 && sum == 52u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
    let module = emit_psi_for_source(source, "fresh-and-local-write-frame");
    for (machine_name, expected, message) in [
        (
            "push_fresh",
            Some(vec![(0, vec![])]),
            "push installing fresh initialized backing publishes vec whole",
        ),
        (
            "local_only_scalar",
            Some(vec![]),
            "scalar local-only machine must publish a complete empty frame (not None)",
        ),
        (
            "local_only_struct",
            Some(vec![]),
            "struct local-only machine must publish a complete empty frame",
        ),
    ] {
        assert_eq!(
            field_names(&portable_paths(
                &module,
                find_machine(&module, machine_name)
            )),
            expected,
            "{message}"
        );
    }
}

/// Acceptance case 8 & Decisions 6, 10:
/// A save and restore of one element lists that element's place (whole indexed collection).
#[test]
fn save_and_restore_of_element_lists_that_element_place() {
    let prelude = r#"
public data SlotBox [copy] { items: [u64; 4]; owner: u64; }
public machine touch_element(slots: @mutable SlotBox, index: u64) requires index < 4u64 reaches none {
    let saved: u64 = slots.items[index];
    slots.items[index] = 99u64;
    slots.items[index] = saved;
}
"#;
    let positive = format!(
        "{prelude}
machine keep_owner(slots: SlotBox) -> u64 requires slots.owner == 42u64 ensures result == 42u64 {{
    mutable updated_slots: SlotBox = slots; touch_element(@mutable updated_slots, 1u64); updated_slots.owner
}}
machine main() crashes? Trap {{
    let slots: SlotBox = SlotBox {{ items: [1u64, 7u64, 3u64, 4u64], owner: 42u64 }};
    let owner: u64 = keep_owner(slots);
    transition owner == 42u64 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"
    );
    program::assert_silent_return(&positive);
    let module = emit_psi_for_source(&positive, "save-restore-element-write-frame");
    assert_eq!(
        field_names(&portable_paths(
            &module,
            find_machine(&module, "touch_element")
        )),
        Some(vec![(0, vec!["items".to_owned()])]),
        "saving and restoring an indexed element must list the indexed place whole"
    );

    // Negative twin: caller cannot rely on `slots.items[1]` surviving across save-and-restore.
    let negative = format!(
        "{prelude}
machine rely_on_restored_element(slots: SlotBox) -> u64 requires slots.items[1] == 7u64 ensures result == 7u64 {{
    mutable updated_slots: SlotBox = slots; touch_element(@mutable updated_slots, 1u64); updated_slots.items[1]
}}
machine main() {{}}"
    );
    program::assert_check_refused(&negative, &[]);
}

#[test]
fn forwarded_buffer_writes_preserve_only_unmodified_cursor_bounds() {
    let build_manifest =
        include_str!("../../../fixtures/ownership/run/provider_slice_store/build.omg");
    // One helper forwards a whole view. Its caller sees an element write.
    // Both describe the buffer's backing, separate from the cursor.
    let source = r#"
use {system}/virtual_memory/dynamic_buffer.omg as dyn;
public data State [linear] { cursor: u64; buffer: |dyn|::DynamicBuffer<u32>; }
machine clear(slots: @mutable [u32], index: u64)
    requires index <= slots.length
    terminates by slots.length - index {
    match index < slots.length {
        true -> { slots[index] = 0u32; clear(slots, index + 1u64) },
        false -> {}
    };
}
machine clear_all(slots: @mutable [u32]) { clear(slots, 0u64) }
machine clear_forwarded(slots: @mutable [u32]) { clear_all(slots) }
machine reset(state: @mutable State) {
    let slots: @mutable [u32] = |dyn|::as_mut_slice::<u32>(@mutable state.buffer);
    clear_forwarded(slots)
}
public machine read(state: @mutable State, values: @[u32]) -> u32 {
    let result: u32 = match state.cursor < values.length {
        true -> { reset(state); values[state.cursor] },
        false -> 0u32
    };
    result
}
machine main() {}
"#;
    let check_buffer = |program_source: &str| {
        let scratch = project::stage(
            "forwarded-buffer-write",
            &[("build.omg", build_manifest), ("main.omg", program_source)],
        );
        program::observations::run(&scratch, &["--check"], &["build.omg"])
    };
    let (output, report) = check_buffer(source);
    assert!(output.status.success(), "{report}");

    let changed = source.replace(
        "clear_forwarded(slots)",
        "clear_forwarded(slots); state.cursor = 18446744073709551615u64;",
    );
    let (output, report) = check_buffer(&changed);
    assert!(
        !output.status.success() && report.contains("cannot prove index is within length"),
        "{report}"
    );
}
