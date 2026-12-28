// We test Psi runtime admission and execution for platform console descriptors,
// owned record sequences, atomic fences, and sum-typed constants.
#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

fn assert_psi_runs(case_name: &str, source: &str) {
    let build_source = build_manifest::hosted_application_manifest(
        "structural_domain_issuer",
        "|app|::main",
        &[
            "linux_x86_64",
            "linux_arm64",
            "macos_arm64",
            "macos_x86_64",
            "windows_x86_64",
        ],
        &[],
        &[],
        &[],
        "",
    );
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", source), ("build.omg", &build_source)],
    );
    let (output, report) = project::run_combined(scratch_directory.path(), &["run", "build.omg"]);
    assert!(
        output.status.success() && output.stdout.is_empty(),
        "{report}"
    );
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64"),
))]
fn system_console_input_manifest(product_name: &str, targets: &[&str]) -> String {
    let system_path =
        project::omega_path_literal(&project::library_root_directory().join("system"));
    let mut manifest = format!(
        "use main.omg as app;\n\
         use {{omega}}/build/dependency.omg;\n\
         use {{omega}}/language/core/authority/process_authority.omg;\n\
         use {{omega}}/language/core/process/process_exit.omg;\n\
         machine build(builder: @mutable BuildPlan) {{\n\
         \x20   builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
         \x20   let allowed: [BoundaryServiceReference; 2] = [\n\
         \x20       Build::service::<|process_authority|::StandardInput>(builder),\n\
         \x20       Build::service::<|process_exit|::ProcessExit>(builder)\n\
         \x20   ];\n\
         \x20   _ = |dependency|::add(builder, |dependency|::from_source(Source::Path {{ location: \"{system_path}\" }}), @allowed[..]);\n"
    );
    for target_name in targets {
        manifest.push_str(&format!(
            "    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n"
        ));
    }
    manifest.push_str("}\n");
    manifest
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn interpreted_and_built_programs_replay_eof_for_the_darwin_console_descriptor() {
    let build_source =
        system_console_input_manifest("console_descriptor_eof", &["macos_arm64", "macos_x86_64"]);
    let scratch_directory = project::stage(
        "darwin-descriptor-input",
        &[
            (
                "main.omg",
                r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;
machine main() reaches |process_exit|::ProcessExit + |process_authority|::StandardInput blocks? terminates? {
    let read: |console|::ByteRead = blocks? |console|::Console::read_byte();
    transition read { |console|::ByteRead::Eof -> done(), _ -> unexpected() }
    machine done() { |process_exit|::ProcessExit::exit_process(0); }
    machine unexpected() { |process_exit|::ProcessExit::exit_process(1); }
}
"#,
            ),
            ("build.omg", &build_source),
        ],
    );
    let library_root = project::library_root_directory();
    for action in ["run", "build"] {
        let output = project::observe_command(
            project::omega_command(scratch_directory.path())
                .args([action, "build.omg"])
                .env("OMEGA_LIBRARY_ROOT", &library_root),
        );
        assert!(
            output.status.success() && output.stdout.is_empty(),
            "{}",
            project::combined_output(&output)
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn failed_standard_input_returns_the_written_prefix() {
    use std::io::Write;
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::process::{Command, Stdio};

    let build_source = system_console_input_manifest("partial_read_error", &["linux_x86_64"]);
    let scratch_directory = project::stage(
        "partial-read-error",
        &[
            (
                "main.omg",
                r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;
machine main() reaches |process_authority|::StandardInput + |process_exit|::ProcessExit blocks? terminates? {
    mutable bytes: [u8; 3];
    bytes[2] = 99;
    let result: |console|::LineReadResult = blocks? |console|::Console::read_line(@mutable bytes[..]);
    transition result {
        |console|::LineReadResult::Error { count } -> inspect(count, bytes[0], bytes[1], bytes[2]),
        _ -> wrong()
    }
    machine inspect(count: u64, first: u8, second: u8, last: u8) {
        transition count == 2 && first == 65 && second == 66 && last == 99 {
            true -> ok(), false -> wrong()
        }
    }
    machine ok() { |process_exit|::ProcessExit::exit_process(0); }
    machine wrong() { |process_exit|::ProcessExit::exit_process(1); }
}
"#,
            ),
            ("build.omg", &build_source),
        ],
    );
    let output_directory = scratch_directory.path().join("native");
    let library_root = project::library_root_directory();
    let build_output = project::omega_with_env(
        scratch_directory.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            output_directory.to_str().unwrap(),
            "build.omg",
        ],
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    );
    project::assert_output_succeeds(&build_output, "partial_read_error build");

    let (input_stream, mut writer_stream) = UnixStream::pair().unwrap();
    input_stream.set_nonblocking(true).unwrap();
    writer_stream.write_all(b"AB").unwrap();
    let status = Command::new(output_directory.join("partial_read_error"))
        .stdin(Stdio::from(OwnedFd::from(input_stream)))
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(0));
}

#[test]
fn psi_runs_an_owned_record_sequence_literal() {
    assert_psi_runs(
        "owned-sequence",
        "data Ticket { number: u32; }\n\
         machine main() {\n\
         \x20   let tickets: [Ticket] = [Ticket { number: 11u32 }];\n\
         }\n",
    );
}

#[test]
fn psi_moves_a_returned_owned_sequence_into_a_by_value_argument() {
    assert_psi_runs(
        "move-owned-sequence",
        "data Ticket { number: u32; }\n\
         machine main() { consume(make(11u32)); }\n\
         machine make(number: u32) -> [Ticket] { [Ticket { number: number }] }\n\
         machine consume(tickets: [Ticket]) {}\n",
    );
}

#[test]
fn psi_runs_the_bundled_atomic_fence_in_its_module() {
    assert_psi_runs(
        "atomic-fence",
        r#"use {omega}/language/core/concurrency/atomic.omg;
use {omega}/language/core/concurrency/fence_ordering.omg;
machine main() {
    let ordering: |fence_ordering|::FenceOrdering = |fence_ordering|::FenceOrdering::Receive;
    let alias: |fence_ordering|::FenceOrdering = ordering;
    |atomic|::fence(alias);
    |atomic|::fence(|fence_ordering|::FenceOrdering::Publish);
    |atomic|::fence(|fence_ordering|::FenceOrdering::ReceivePublish);
}
"#,
    );
}

#[test]
fn psi_runs_a_named_sum_constant_with_its_case_payload() {
    let source = build_manifest::trap_check_program(
        "data Policy [copy] { case Read(number: u64); case Write(number: u64); }\n\
         const selected: Policy = Policy::Read { number: 7u64 };",
        "",
        "    let result: u64 = match selected { Policy::Read { number } -> number, _ -> 99u64 };",
        "result == 7u64",
    );
    assert_psi_runs("sum-constant", &source);
}
