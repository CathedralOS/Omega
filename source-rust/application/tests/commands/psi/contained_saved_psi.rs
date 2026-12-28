// We verify contained execution of untrusted saved Psi artifacts on Linux: default and
// explicit directory mounts, stream capture, and refusal of network, process launch, and
// untrusted native compilation.

#![cfg(target_os = "linux")]

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use project::{omega, stage};
use std::path::PathBuf;
use std::process::Output;

const TARGET_ARGS: [&str; 2] = ["--target", "linux_x86_64"];

fn linux_syscall_build(product_name: &str, syscall_bindings: &[(&str, u32)]) -> String {
    let mut extra = String::from(
        "    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n\
         \x20   let allowed: [BoundaryServiceReference; 0] = [];\n\
         \x20   _ = |dependency|::add(builder, system, @allowed[..]);\n",
    );
    let mut manifest = build_manifest::hosted_application_manifest(
        product_name,
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        &extra,
    );
    extra.clear();
    for (method_path, syscall_number) in syscall_bindings {
        extra.push_str(&format!(
            "    Build::bind_native::<{method_path}>(builder, linux_x86_64, |native|::ForeignBinding::Syscall {{ number: {syscall_number} }});\n"
        ));
    }
    manifest = format!(
        "use {{omega}}/build/dependency.omg;\n\
         use {{omega}}/language/core/process/external_binding.omg as native;\n{}",
        manifest.replacen("}\n", &format!("{extra}}}\n"), 1)
    );
    manifest
}

const PRINT_SOURCE: &str = "use {omega}/language/core/authority/process_authority.omg;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;

boundary trait Streams: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine write(fd: i32, byte: @u8, count: u64) -> i64 reaches |process_authority|::StandardOutput;
}

machine main() reaches |process_authority|::StandardOutput crashes? Trap {
    let letter: u8 = 72;
    let written: i64 = Streams::write(1, @letter, 1);
    transition written == 1 { true -> passed(), _ -> failed() }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}
";

const FILES_SOURCE: &str = "use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {omega}/language/core/authority/process_authority.omg;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;

public boundary trait Files: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine openat(dir: i32, path: @[u8; 4096], flags: i32, mode: i32) -> i32
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation;
    machine read(descriptor: i32, bytes: @mutable [u8; 1], count: u64) -> i64
    requires count <= 1u64 reaches |authority|::FilesystemContentRead;
    machine write(descriptor: i32, bytes: @[u8; 1], count: u64) -> i64
    requires count <= 1u64 reaches |authority|::FilesystemContentWrite;
    machine close(fd: i32) -> i32 reaches none;
}

public boundary trait Streams: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine write(fd: i32, byte: @[u8; 1], count: u64) -> i64
    requires count <= 1u64 reaches |process_authority|::StandardOutput;
}

public machine main() reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation + |process_authority|::StandardOutput {
    mutable input: [u8; 4096];
    input[0] = 47u8; input[1] = 105u8; input[2] = 110u8;
    mutable read: [u8; 1];
    let fd: i32 = Files::openat(-100i32, @input, 0i32, 0i32);
    _ = Files::read(fd, @mutable read, 1u64);
    _ = Files::close(fd);

    mutable link: [u8; 4096];
    link[0] = 47u8; link[1] = 108u8; link[2] = 105u8; link[3] = 110u8; link[4] = 107u8;
    mutable escaped: [u8; 1];
    let linked: i32 = Files::openat(-100i32, @link, 0i32, 0i32);
    _ = Files::read(linked, @mutable escaped, 1u64);
    _ = Files::close(linked);

    mutable output: [u8; 4096];
    output[0] = 47u8; output[1] = 111u8; output[2] = 117u8; output[3] = 116u8;
    let created: i32 = Files::openat(-100i32, @output, 65i32, 384i32);
    _ = Files::write(created, @read, 1u64);
    _ = Files::close(created);

    _ = Streams::write(1i32, @read, 1u64);
    _ = Streams::write(1i32, @escaped, 1u64);
}
";

const SOCKET_SOURCE: &str = "use {omega}/language/core/authority/network_authority.omg as network;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;

boundary trait Net: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine socket(domain: i32, kind: i32, protocol: i32) -> i32 reaches |network|::NetworkInitiateContact;
}

machine main() reaches |network|::NetworkInitiateContact {
    _ = Net::socket(2i32, 1i32, 0i32);
}
";

const LAUNCH_SOURCE: &str = "use {omega}/language/core/process/program_launch.omg as launch;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;

boundary trait Process: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine fork() -> i32 reaches |launch|::ProgramLaunch;
}

machine main() reaches |launch|::ProgramLaunch {
    _ = Process::fork();
}
";

fn files_build_manifest() -> String {
    linux_syscall_build(
        "contained_files",
        &[
            ("|app|::Files::openat", 257),
            ("|app|::Files::read", 0),
            ("|app|::Files::write", 1),
            ("|app|::Files::close", 3),
            ("|app|::Streams::write", 1),
        ],
    )
}

fn format_output(output: &Output) -> String {
    format!("{:?}\n{}", output.status, project::combined_output(output))
}

struct SavedArtifact {
    _project: TemporaryDirectory,
    consumer_directory: PathBuf,
    lock_path: PathBuf,
    approval_digest: String,
    manifest: String,
}

impl SavedArtifact {
    fn publish(prefix: &str, main_source: &str, build_source: &str) -> Self {
        let project_directory = stage(
            prefix,
            &[
                ("source/main.omg", main_source),
                ("source/build.omg", build_source),
            ],
        );
        let source_directory = project_directory.path().join("source");
        let emitted = omega(
            &source_directory,
            &[&["--emit-psi", "app.psi"][..], &TARGET_ARGS, &["build.omg"]].concat(),
        );
        assert!(emitted.status.success(), "{}", format_output(&emitted));
        let manifest = String::from_utf8(emitted.stdout)
            .unwrap()
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .expect("the source publisher reports its manifest")
            .to_owned();
        let review = omega(
            &source_directory,
            &[
                &["packages", "update", "--project", ".", "--offline"][..],
                &TARGET_ARGS,
                &["--build-input", "build.omg", "--build-input", "main.omg"],
                &["--dangerously-accept-all"],
            ]
            .concat(),
        );
        assert!(review.status.success(), "{}", format_output(&review));
        let lock_path = project_directory.path().join("approved.lock");
        std::fs::rename(source_directory.join("omega.lock"), &lock_path).unwrap();
        let approval_digest = wire::crypto::blake3::hash(&std::fs::read(&lock_path).unwrap())
            .to_hex()
            .to_string();
        let consumer_directory = project_directory.path().join("consumer");
        std::fs::create_dir(&consumer_directory).unwrap();
        std::fs::rename(
            source_directory.join("app.psi"),
            consumer_directory.join("app.psi"),
        )
        .unwrap();
        std::fs::remove_dir_all(source_directory).unwrap();
        Self {
            _project: project_directory,
            consumer_directory,
            lock_path,
            approval_digest,
            manifest,
        }
    }

    fn command(&self, arguments: &[&str]) -> std::process::Command {
        let mut command = project::omega_command(&self.consumer_directory);
        command
            .env(
                "OMEGA_LIBRARY_ROOT",
                self.consumer_directory.join("absent-sdk"),
            )
            .env("OMEGA_HOST_PACKAGE_LOCK", &self.lock_path)
            .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", &self.approval_digest)
            .args(arguments);
        command
    }

    fn invoke(&self, arguments: &[&str]) -> Output {
        self.command(arguments).output().unwrap()
    }

    fn run(&self, options: &[&str]) -> Output {
        self.invoke(&[&["run"][..], options, &TARGET_ARGS, &["app.psi"]].concat())
    }

    fn path(&self, relative_path: &str) -> PathBuf {
        self.consumer_directory.join(relative_path)
    }
}

#[test]
fn saved_psi_without_producer_trust_runs_contained() {
    let build_source = linux_syscall_build("contained_print", &[("|app|::Streams::write", 1)]);
    let saved = SavedArtifact::publish("contained-saved-psi", PRINT_SOURCE, &build_source);
    let ran = saved.run(&[]);
    assert!(
        ran.status.success() && ran.stdout == b"H" && ran.stderr.is_empty(),
        "{}",
        format_output(&ran)
    );
    let rejected = saved.run(&["--outputs", "recorded"]);
    assert!(!rejected.status.success(), "{}", format_output(&rejected));

    let compiled = saved.invoke(&[&TARGET_ARGS[..], &["--build-dir", "image", "app.psi"]].concat());
    project::assert_output_refused(
        &compiled,
        &["requires --trusted-artifact"],
        "untrusted native",
    );
    assert!(!saved.path("image").exists());
}

#[test]
fn saved_readers_keep_their_callbacks_and_hidden_state() {
    const MAIN: &str = include_str!("../../fixtures/callables/run/some_reader/main.omg");
    let build_source = build_manifest::hosted_application_manifest(
        "saved_readers",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        "",
    );
    let saved = SavedArtifact::publish("saved-package-readers", MAIN, &build_source);
    let interpreted = saved.run(&[]);
    assert!(
        interpreted.status.success()
            && interpreted.stdout.is_empty()
            && interpreted.stderr.is_empty(),
        "{}",
        format_output(&interpreted)
    );
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let mut command = saved.command(&[
        "--trusted-artifact",
        &saved.manifest,
        "--target",
        "linux_x86_64",
        "app.psi",
    ]);
    let compiled = project::build_and_run_command(&mut command);
    assert!(
        compiled.compiler.status.success(),
        "{}",
        format_output(&compiled.compiler)
    );
    let execution = compiled
        .execution
        .expect("the native producer published an executable");
    assert!(
        execution.status.success() && execution.stdout.is_empty() && execution.stderr.is_empty(),
        "{}",
        format_output(&execution)
    );
}

#[test]
fn a_saved_reader_calls_its_own_state_with_the_output_slice() {
    const MAIN: &str = include_str!("../../fixtures/callables/run/some_reader_output/main.omg");
    const BUILD: &str = include_str!("../../fixtures/callables/run/some_reader_output/build.omg");
    let initialized = "File { byte: 17u8 }";
    assert_eq!(MAIN.matches(initialized).count(), 1);
    let changed = MAIN.replace(initialized, "File { byte: 16u8 }");
    for (case_name, source, expected_success, expected_line) in [
        ("saved-reader-length", MAIN, true, None),
        (
            "saved-reader-empty",
            changed.as_str(),
            false,
            Some("Psi crash: Trap"),
        ),
    ] {
        let saved = SavedArtifact::publish(case_name, source, BUILD);
        let ran = saved.run(&[]);
        assert_eq!(
            ran.status.success(),
            expected_success,
            "{}",
            format_output(&ran)
        );
        assert!(ran.stdout.is_empty(), "{}", format_output(&ran));
        match expected_line {
            Some(expected) => assert!(
                String::from_utf8_lossy(&ran.stderr)
                    .lines()
                    .any(|line| line == expected),
                "{}",
                format_output(&ran)
            ),
            None => assert!(ran.stderr.is_empty(), "{}", format_output(&ran)),
        }
    }
}

#[test]
fn a_contained_run_gets_its_working_directory_or_the_explicit_mappings() {
    let saved = SavedArtifact::publish(
        "contained-saved-files",
        FILES_SOURCE,
        &files_build_manifest(),
    );
    let outside = saved.consumer_directory.parent().unwrap().join("outside");
    std::fs::write(&outside, b"X").unwrap();
    std::fs::write(saved.path("in"), b"R").unwrap();
    std::os::unix::fs::symlink(&outside, saved.path("link")).unwrap();

    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(
        &std::fs::read(saved.path("app.psi")).unwrap(),
    )
    .unwrap();
    let manifest = artifact.manifest().identity().to_string();
    for options in [&[][..], &["--trusted-artifact", manifest.as_str()][..]] {
        let default_run = saved.run(options);
        assert!(
            default_run.status.success() && default_run.stdout == b"R\0",
            "{}",
            format_output(&default_run)
        );
        assert_eq!(std::fs::read(saved.path("out")).unwrap(), b"R");
        assert_eq!(std::fs::read(&outside).unwrap(), b"X");
        std::fs::remove_file(saved.path("out")).unwrap();
    }

    let data_directory = saved.path("data");
    std::fs::create_dir(&data_directory).unwrap();
    std::fs::write(data_directory.join("in"), b"S").unwrap();
    let mapped = saved.run(&["--run-directories-readonly", "data::/"]);
    assert!(
        mapped.status.success() && mapped.stdout == b"S\0",
        "{}",
        format_output(&mapped)
    );
    assert!(!data_directory.join("out").exists() && !saved.path("out").exists());
}

#[cfg(target_arch = "x86_64")]
#[test]
fn a_source_run_gets_its_working_directory_at_the_root() {
    let project_directory = stage(
        "source-run-working-directory",
        &[
            ("tool/main.omg", FILES_SOURCE),
            ("tool/build.omg", &files_build_manifest()),
        ],
    );
    let caller_directory = project_directory.path().join("caller");
    std::fs::create_dir(&caller_directory).unwrap();
    let outside = project_directory.path().join("outside");
    std::fs::write(&outside, b"X").unwrap();
    std::fs::write(caller_directory.join("in"), b"R").unwrap();
    std::os::unix::fs::symlink(&outside, caller_directory.join("link")).unwrap();
    let build_path = project_directory.path().join("tool/build.omg");
    let invoke = |options: &[&str]| {
        omega(
            &caller_directory,
            &[
                &["run"][..],
                &TARGET_ARGS,
                options,
                &[build_path.to_str().unwrap()],
            ]
            .concat(),
        )
    };

    let default_run = invoke(&[]);
    assert!(
        default_run.status.success() && default_run.stdout == b"R\0",
        "{}",
        format_output(&default_run)
    );
    assert_eq!(std::fs::read(caller_directory.join("out")).unwrap(), b"R");
    assert_eq!(std::fs::read(&outside).unwrap(), b"X");

    let data_directory = caller_directory.join("data");
    std::fs::create_dir(&data_directory).unwrap();
    std::fs::write(data_directory.join("in"), b"S").unwrap();
    let mapped = invoke(&["--run-directories-readonly", "data::/"]);
    assert!(
        mapped.status.success() && mapped.stdout == b"S\0",
        "{}",
        format_output(&mapped)
    );
    assert!(!data_directory.join("out").exists());
    assert_eq!(std::fs::read(caller_directory.join("out")).unwrap(), b"R");
}

#[test]
fn a_contained_run_gets_no_network() {
    let build_source = linux_syscall_build("contained_socket", &[("|app|::Net::socket", 41)]);
    let saved = SavedArtifact::publish("contained-saved-socket", SOCKET_SOURCE, &build_source);
    let ran = saved.run(&[]);
    assert!(ran.stdout.is_empty(), "{}", format_output(&ran));
    project::assert_output_refused(
        &ran,
        &["no trusted host implementation matches"],
        "no network",
    );
}

#[test]
fn a_contained_run_launches_no_program() {
    let build_source = linux_syscall_build("contained_launch", &[("|app|::Process::fork", 57)]);
    let saved = SavedArtifact::publish("contained-saved-launch", LAUNCH_SOURCE, &build_source);
    let ran = saved.run(&[]);
    project::assert_output_refused(
        &ran,
        &["no trusted host implementation matches"],
        "no launch",
    );
}
