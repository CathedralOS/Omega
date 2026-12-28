// We test native binding ownership in package locks, custom calling policies across
// Linux and Windows, closed native callbacks, and refusal of forged compiler intrinsics.
use super::support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, process::Command};

#[test]
fn native_callback_keeps_its_own_boundary_dependencies() {
    let repository = support::repository_root();
    let fixture =
        repository.join("source-rust/application/tests/fixtures/native_callback/run/only_provider");
    let scratch = TemporaryDirectory::create("callback-only-provider", false).unwrap();
    let output = scratch.path().join("out");
    for file in ["build.omg", "main.omg"] {
        fs::copy(fixture.join(file), scratch.path().join(file)).unwrap();
    }
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(scratch.path())
            .env("OMEGA_LIBRARY_ROOT", repository.join("source/library"))
            .args(["build", "--build-dir"])
            .arg(&output)
            .arg("build.omg")
            .output()
            .unwrap()
    };
    let built = build();
    assert!(built.status.success(), "{built:?}");
    let run = Command::new(output.join(format!("callback_only{}", std::env::consts::EXE_SUFFIX)))
        .output()
        .unwrap();
    assert!(run.status.success(), "{run:?}");

    // Reaching the callback creates demand, not permission to call an unbound symbol.
    let plan = scratch.path().join("build.omg");
    let missing: String = fs::read_to_string(&plan)
        .unwrap()
        .split_inclusive(");")
        .filter(|statement| !statement.contains("Numbers::magnitude"))
        .collect();
    fs::write(plan, missing).unwrap();
    let rejected = build();
    assert!(!rejected.status.success(), "{rejected:?}");
    let reason = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        reason.contains("has no provider") && reason.contains("Numbers::magnitude"),
        "{reason}"
    );
}

#[test]
fn updating_a_consumer_keeps_each_native_binding_in_its_supplying_package() {
    check_lock("reader", Some(r#"bytes "getppid""#));
}

#[test]
fn updating_a_consumer_keeps_an_unused_native_binding_in_its_supplying_package() {
    check_lock("empty", None);
}

fn check_lock(consumer_name: &str, local_locator: Option<&str>) {
    let scratch = TemporaryDirectory::create("native-binding-ownership", false).unwrap();
    let fixture = support::repository_root()
        .join("source-rust/application/tests/fixtures/packages/pass/native_binding_ownership");
    for package in [consumer_name, "reading"] {
        let directory = scratch.path().join(package);
        fs::create_dir(&directory).unwrap();
        for file in ["build.omg", "main.omg"] {
            fs::copy(fixture.join(package).join(file), directory.join(file)).unwrap();
        }
    }

    let consumer = scratch.path().join(consumer_name);
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(&consumer)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .args([
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let text = fs::read_to_string(consumer.join("omega.lock")).unwrap();
    let packages: Vec<_> = text
        .split("\npackage\nsource\nname \"")
        .skip(1)
        .map(|row| row.split_once('"').unwrap().0)
        .collect();
    let occurrences: Vec<_> = text.split("\noccurrence ").skip(1).collect();
    assert_eq!(occurrences.len(), 2);
    for occurrence in occurrences {
        let index: usize = occurrence
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap();
        let locator = match packages[index] {
            "reading" => Some(r#"bytes "getpid""#),
            name if name == consumer_name => local_locator,
            other => panic!("unexpected package {other}"),
        };
        let policy = occurrence.split_once("\nend_acceptance\n").unwrap().0;
        if let Some(locator) = locator {
            assert!(policy.lines().any(|line| line.trim() == locator));
        }
        let expected_count = usize::from(locator.is_some());
        assert_eq!(
            policy
                .lines()
                .filter(|line| *line == "row native_binding")
                .count(),
            expected_count
        );
        assert_eq!(
            occurrence
                .lines()
                .filter(|line| line.starts_with("native_bindings_v1 "))
                .count(),
            expected_count
        );
    }
}

#[test]
fn review_keeps_each_closed_native_call_with_its_borrowed_array() {
    let scratch = TemporaryDirectory::create("review-borrowed-native-array", false).unwrap();
    let project = scratch.path().join("reader");
    fs::create_dir(&project).unwrap();
    let library = scratch.path().join("probe");
    fs::create_dir(&library).unwrap();
    fs::write(
        project.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "reader" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "../probe" }));
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}"#,
    )
    .unwrap();
    fs::write(project.join("main.omg"), "public machine main() {}").unwrap();
    fs::write(
        library.join("main.omg"),
        r#"boundary trait Probe {
    machine read<const Size: u64>(bytes: @[u8; Size]) -> u32 reaches none;
}"#,
    )
    .unwrap();
    fs::write(
        library.join("build.omg"),
        r#"use main.omg as api;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "probe" };
    Build::bind_native::<|api|::Probe::read<4>>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "probe.dll", export: "ReadFour"
        } });
    Build::bind_native::<|api|::Probe::read<8>>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "probe.dll", export: "ReadEight"
        } });
}"#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .args([
            "packages",
            "audit",
            "--offline",
            "--target",
            "windows_x86_64",
            "--details",
        ])
        .output()
        .unwrap();
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(3), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
    let bindings: Vec<_> = report
        .lines()
        .filter(|line| line.starts_with("  native binding "))
        .collect();
    assert_eq!(bindings.len(), 2, "{report}");
    for (export, extent) in [("ReadFour", 4), ("ReadEight", 8)] {
        let line = bindings
            .iter()
            .find(|line| line.ends_with(&format!(r#" -> DLL "probe.dll" export "{export}""#)))
            .unwrap();
        assert!(
            line.contains(r#""probe"::"#)
                && line.contains(&format!("<index-expression(integer({extent}))>")),
            "{line}"
        );
        let (before_export, _) = report.split_once(&format!("bytes \"{export}\"")).unwrap();
        let (_, binding) = before_export
            .rsplit_once("\n          field application {")
            .unwrap();
        assert!(binding.contains(&format!("literal({extent})")), "{binding}");
    }
}

#[test]
fn package_review_discloses_the_windows_utf8_import_without_any_converter_callers() {
    let scratch = TemporaryDirectory::create("unused-generic-windows-converter", false).unwrap();
    let consumer = scratch.path().join("consumer");
    let library = scratch.path().join("windows");
    fs::create_dir(&consumer).unwrap();
    fs::create_dir(&library).unwrap();
    fs::write(
        consumer.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "consumer" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "../windows" }));
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}"#,
    )
    .unwrap();
    fs::write(consumer.join("main.omg"), "public machine main() {}").unwrap();
    let library_root = support::repository_root().join("source/library");
    // Use the system package's own boundary with both capacity binders and its
    // predicates. None of the path, reparse or directory clients are in this product.
    fs::copy(
        library_root.join("system/filesystem/platforms/windows/raw/path_query_native.omg"),
        library.join("main.omg"),
    )
    .unwrap();
    fs::write(
        library.join("build.omg"),
        r#"use main.omg as api;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "windows" };
    Build::bind_native::<|api|::WindowsFilesystemUtf8Io::utf8>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "WideCharToMultiByte"
        } });
}"#,
    )
    .unwrap();
    let audit = |exit| {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&consumer)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .args([
                "packages",
                "audit",
                "--offline",
                "--target",
                "windows_x86_64",
                "--details",
            ])
            .output()
            .unwrap();
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{report}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        report
    };
    let report = audit(3);
    assert!(report.contains("fresh-analysis complete"), "{report}");
    assert!(
        report
            .lines()
            .any(|line| line.contains("unused generic native import")
                && line.contains("utf8")
                && line.contains("<Units, Bytes>")
                && line.contains(r#"export "WideCharToMultiByte""#)),
        "{report}"
    );
    assert!(
        report.contains(r#"bytes "WideCharToMultiByte""#),
        "{report}"
    );
    assert!(report.contains("tag unused_generic"), "{report}");

    let client = r#"
public machine encode_one(source: @[u16; 1], output: @mutable [u8; 4]) -> i32 {
    let count: i32 = WindowsFilesystemUtf8Io::utf8::<1, 4>(65001, 128, source, 1, output, 4, 0, 0);
    transition { _ -> (count) }
}
public machine encode_two(source: @[u16; 2], output: @mutable [u8; 8]) -> i32 {
    let count: i32 = WindowsFilesystemUtf8Io::utf8::<2, 8>(65001, 128, source, 2, output, 8, 0, 0);
    transition { _ -> (count) }
}
"#;
    let main_path = library.join("main.omg");
    let original = fs::read_to_string(&main_path).unwrap();
    fs::write(&main_path, format!("{original}{client}")).unwrap();
    let used = audit(3);
    assert!(used.contains("fresh-analysis complete"), "{used}");
    assert!(!used.contains("tag unused_generic"), "{used}");
    let applications: Vec<_> = used.split(r#"bytes "WideCharToMultiByte""#).collect();
    assert_eq!(applications.len(), 3, "{used}");
    for buffer in [4, 8] {
        assert!(
            applications[..2].iter().any(|prefix| {
                prefix
                    .rsplit_once("\n          field application {")
                    .is_some_and(|(_, row)| {
                        row.contains(&format!("literal({buffer})"))
                            && row.contains("field calling {")
                    })
            }),
            "{used}"
        );
    }

    fs::write(&main_path, &original).unwrap();
    let update = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(&consumer)
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args([
            "packages",
            "update",
            "--offline",
            "--target",
            "windows_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ])
        .output()
        .unwrap();
    assert!(
        update.status.success(),
        "{}",
        String::from_utf8_lossy(&update.stderr)
    );
    let lock = fs::read_to_string(consumer.join("omega.lock")).unwrap();
    assert!(lock.contains("tag unused_generic"), "{lock}");
    let accepted = audit(0);
    assert!(
        accepted.contains("accepted-policy equal-to-fresh"),
        "{accepted}"
    );

    // The accepted source graph above pins the original package contents.
    fs::remove_file(consumer.join("omega.lock")).unwrap();
    fs::copy(
        library_root.join("system/calling/calling.omg"),
        library.join("calling.omg"),
    )
    .unwrap();
    let boundary = original.replace(
        "boundary trait WindowsFilesystemUtf8Io {",
        "boundary trait WindowsFilesystemUtf8Io: |abi|::Calling<CheckedPolicy> {",
    );
    let with_policy = |body: &str| {
        format!(
            r#"use calling.omg as abi;
public CheckedPolicy satisfies |abi|::CallingPolicy {{
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {{
        {body}
    }}
}}
{boundary}"#
        )
    };
    let custom = with_policy(
        "mutable empty: |abi|::BoundaryEntryPlan;
        transition { _ -> |abi|::BoundaryPlanResult::Accepted { plan: empty } }",
    );
    fs::write(&main_path, &custom).unwrap();
    let unused = audit(3);
    assert!(
        unused.split("tag unused_generic").skip(1).any(|binding| {
            binding
                .split_once("field custom_calling_policy")
                .and_then(|(_, fields)| fields.split_once("field source_occurrence"))
                .is_some_and(|(policy, _)| policy.contains("CheckedPolicy"))
        }),
        "{unused}"
    );
    let predicate_binders = custom
        .replace("[u16; Units]", "[u16; 1]")
        .replace("[u8; Bytes]", "[u8; 4]");
    fs::write(&main_path, predicate_binders).unwrap();
    assert!(audit(3).contains("<Units, Bytes>"));

    fs::write(&main_path, format!("{custom}{client}")).unwrap();
    let rejected = audit(1);
    assert!(
        rejected
            .contains("plan places 0 parameters for a boundary signature with 8 native parameters"),
        "{rejected}"
    );

    let refusal = with_policy(
        r#"transition { _ -> |abi|::BoundaryPlanResult::Rejected {
            reason: |abi|::CallingPolicyRejection { reason: "taille de tampon refusée" as + |abi|::Utf8 }
        } }"#,
    );
    fs::write(&main_path, format!("{refusal}{client}")).unwrap();
    let rejected = audit(1);
    // The audit quotes the diagnostic, whose bounded renderer escapes non-ASCII octets.
    assert!(
        rejected
            .contains(r"calling policy rejected the boundary: taille de tampon refus\\xc3\\xa9e"),
        "{rejected}"
    );
}

#[test]
fn linux_openat_calling_policy_missing_policy_refusal_unannotated_boundary_and_foreign_import() {
    let library_root = support::repository_root().join("source/library");
    let run_build = |directory: &std::path::Path, target: &str| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .args(["build", "--target", target, "build.omg"])
            .output()
            .unwrap()
    };

    // 1. Real {system} Linux filesystem (`openat`) and clock policies on linux_x86_64 and linux_arm64.
    let system_case = TemporaryDirectory::create("linux-system-calling-policies", false).unwrap();
    fs::write(
        system_case.path().join("main.omg"),
        r#"use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {system}/time/clock.omg as clock;
use {system}/filesystem/platforms/posix/filesystem_host.omg as raw_fs;

public machine main()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation + |clock|::Clock
blocks?
{
    let path: [u8; 4] = [47, 116, 109, 112];
    let fd: i32 = |raw_fs|::PosixFilesystemHost::open_at(-100, @path[..], 0);
    let _closed: i32 = |raw_fs|::PosixFilesystemHost::close(fd);
    blocks? |clock|::Clock::sleep(0);
}
"#,
    )
    .unwrap();
    fs::write(
        system_case.path().join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(plan, system);
    plan.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
    )
    .unwrap();
    fs::write(
        system_case.path().join("product.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {system}/time/clock.omg as clock;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "linux_system_probe" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 5] = [
        Build::service::<|authority|::FilesystemContentRead>(plan),
        Build::service::<|authority|::FilesystemContentWrite>(plan),
        Build::service::<|authority|::FilesystemMetadataMutation>(plan),
        Build::service::<|authority|::FilesystemNamespaceMutation>(plan),
        Build::service::<|clock|::Clock>(plan)
    ];
    _ = |dependency|::add(plan, system, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    for target in ["linux_x86_64", "linux_arm64"] {
        let output = run_build(system_case.path(), target);
        assert!(
            output.status.success(),
            "system openat + clock build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // 2. Direct openat with authored Linux syscall policies on x86-64 and arm64,
    //    ordinary unannotated boundary, and explicit foreign import.
    let positive = TemporaryDirectory::create("linux-openat-positive", false).unwrap();
    fs::write(
        positive.path().join("main.omg"),
        r#"use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;

boundary trait LinuxX86OpenAt: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> {
    machine openat(dirfd: i32, path: @[u8; 8], flags: i32, mode: i32) -> i32 reaches none;
}

boundary trait LinuxArm64OpenAt: |abi|::Calling<|byte_views|::LinuxArm64ByteViewCalling> {
    machine openat(dirfd: i32, path: @[u8; 8], flags: i32, mode: i32) -> i32 reaches none;
}

// Ordinary unannotated boundary backed by an Omega provider.
boundary trait OrdinaryBoundary {
    machine compute(value: i32) -> i32 reaches none;
}
OrdinaryImpl satisfies OrdinaryBoundary {
    machine compute(value: i32) -> i32 { value }
}

// Explicit foreign import with an authored System V calling policy.
boundary trait ForeignImportBoundary: |abi|::Calling<|byte_views|::SystemVByteViewCalling> {
    machine c_probe(value: i32) -> i32 reaches none;
}

public machine main_x86() {
    let path: [u8; 8] = [47, 0, 0, 0, 0, 0, 0, 0];
    let _fd: i32 = LinuxX86OpenAt::openat(-100, @path, 0, 0);
    let _ordinary: i32 = OrdinaryBoundary::compute(7);
    let _imported: i32 = ForeignImportBoundary::c_probe(9);
}

public machine main_arm64() {
    let path: [u8; 8] = [47, 0, 0, 0, 0, 0, 0, 0];
    let _fd: i32 = LinuxArm64OpenAt::openat(-100, @path, 0, 0);
    let _ordinary: i32 = OrdinaryBoundary::compute(7);
}
"#,
    )
    .unwrap();
    fs::write(
        positive.path().join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "openat_probe" };
    let _system: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main_x86);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main_arm64);
    Build::select_provider::<|app|::OrdinaryBoundary, |app|::OrdinaryImpl>(plan, linux_x86_64);
    Build::select_provider::<|app|::OrdinaryBoundary, |app|::OrdinaryImpl>(plan, linux_arm64);
    Build::bind_native::<|app|::LinuxX86OpenAt::openat>(plan, linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 257 });
    Build::bind_native::<|app|::LinuxArm64OpenAt::openat>(plan, linux_arm64,
        |native|::ForeignBinding::Syscall { number: 56 });
    Build::bind_native::<|app|::ForeignImportBoundary::c_probe>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "abs", version: "GLIBC_2.2.5"
        } });
}
"#,
    )
    .unwrap();
    for target in ["linux_x86_64", "linux_arm64"] {
        let output = run_build(positive.path(), target);
        assert!(
            output.status.success(),
            "positive openat + ordinary + import build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // 3. Missing-policy refusal: openat bound to Syscall without Calling<Policy> must reject.
    let missing_policy = TemporaryDirectory::create("linux-openat-missing-policy", false).unwrap();
    fs::write(
        missing_policy.path().join("main.omg"),
        r#"boundary trait UnannotatedOpenAt {
    machine openat(dirfd: i32, path: @[u8; 8], flags: i32, mode: i32) -> i32 reaches none;
}

public machine main() {
    let path: [u8; 8] = [47, 0, 0, 0, 0, 0, 0, 0];
    let _fd: i32 = UnannotatedOpenAt::openat(-100, @path, 0, 0);
}
"#,
    )
    .unwrap();
    fs::write(
        missing_policy.path().join("build.omg"),
        r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "openat_missing_policy" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::UnannotatedOpenAt::openat>(plan, linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 257 });
}
"#,
    )
    .unwrap();
    let refused = run_build(missing_policy.path(), "linux_x86_64");
    assert!(
        !refused.status.success(),
        "unannotated syscall openat must be refused"
    );
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        stderr.contains("SupervisorCall"),
        "expected SupervisorCall refusal for unannotated openat syscall, got:\n{stderr}"
    );
}

#[test]
fn independently_authored_x86_64_r10_stack_policy_accepts_and_duplicate_r10_rejects() {
    let library_root = support::repository_root().join("source/library");
    let make_program = |body: &str| {
        format!(
            r#"use {{system}}/calling/calling.omg as abi;

public R10StackPolicy satisfies |abi|::CallingPolicy {{
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {{
{body}
    }}
}}

boundary trait CustomSub: |abi|::Calling<R10StackPolicy> {{
    machine sub_r10_stack(lhs: i64, rhs: i64) -> i64 reaches none;
}}

public machine main() crashes? Trap {{
    let result: i64 = CustomSub::sub_r10_stack(37, 5);
    transition result == 32 {{ true -> done(), false -> bad() }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };
    let plan_body = |second_location: &str| {
        format!(
            r#"        mutable plan: |abi|::BoundaryEntryPlan;
        plan.call.parameter_count = 2;
        plan.call.parameters[0].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[0].location_count = 1;
        plan.call.parameters[0].locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.parameters[1].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[1].location_count = 1;
        plan.call.parameters[1].locations[0] = {second_location};
        plan.call.has_result = true;
        plan.call.result.shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.result.location_count = 1;
        plan.call.result.locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::X86Rax, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.stack_alignment = 16;
        plan.call.shadow_bytes = 0;
        plan.call.entry_control = |abi|::EntryControl::CallReturn;
        plan.call.ordinary_clobbers.registers[0] = |abi|::MachineRegister::X86Rax;
        plan.call.ordinary_clobbers.registers[1] = |abi|::MachineRegister::X86R10;
        plan.call.ordinary_clobbers.registers[2] = |abi|::MachineRegister::X86R11;
        plan.call.ordinary_clobbers.register_count = 3;
        plan.state.initial_regime = |abi|::MachineRegime::X86Long64;
        plan.state.permitted_transitive_use.general_registers = true;
        plan.state.permitted_transitive_use.flags = true;
        plan.state.stack = |abi|::EntryStack::ProviderSelected;
        plan.state.preemption = |abi|::Preemption::NotApplicable;
        |abi|::BoundaryPlanResult::Accepted {{ plan: plan }}"#
        )
    };
    let calling_location = |source: &str| {
        let needle = "|abi|::Calling<R10StackPolicy>";
        let offset = source
            .find(needle)
            .expect("source contains Calling<R10StackPolicy> relationship");
        let prefix = &source[..offset];
        let line = prefix.bytes().filter(|&byte| byte == b'\n').count() + 1;
        let column = prefix
            .rsplit_once('\n')
            .map_or(prefix.len(), |(_, tail)| tail.len())
            + 1;
        format!("at main.omg:{line}:{column}")
    };
    let make_build_omg = |object: &str| {
        format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "r10_stack_probe" }};
    let _system: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled {{ name: "system" }}));
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::CustomSub::sub_r10_stack>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "{object}", symbol: "sub_r10_stack", version: "CUSTOM_1.0"
        }} }});
}}
"#
        )
    };

    // 1. Valid independently authored r10 + stack policy builds (and executes on linux_x86_64).
    let valid = TemporaryDirectory::create("authored-r10-stack-valid", false).unwrap();
    let valid_source = make_program(&plan_body(
        "|abi|::ValueLocation::Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 8, alignment: 8 }",
    ));
    let library_object = if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let assembly_path = valid.path().join("custom_sub.S");
        let map = valid.path().join("custom_sub.map");
        let shared_library = valid.path().join("libcustom.so");
        fs::write(
            &assembly_path,
            ".text\n\
             .p2align 4\n\
             .globl sub_r10_stack\n\
             sub_r10_stack:\n\
             movq 8(%rsp), %rax\n\
             subq %rax, %r10\n\
             movq %r10, %rax\n\
             ret\n\
             .section .note.GNU-stack,\"\",@progbits\n",
        )
        .unwrap();
        fs::write(&map, "CUSTOM_1.0 { global: sub_r10_stack; local: *; };\n").unwrap();
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args(["-shared", "-fPIC"])
            .arg(format!("-Wl,--version-script={}", map.display()))
            .arg(&assembly_path)
            .arg("-o")
            .arg(&shared_library)
            .output()
            .unwrap();
        assert!(
            compiler_output.status.success(),
            "building libcustom.so failed: {}",
            String::from_utf8_lossy(&compiler_output.stderr)
        );
        shared_library.display().to_string()
    } else {
        "libcustom.so".to_owned()
    };
    fs::write(valid.path().join("main.omg"), &valid_source).unwrap();
    fs::write(
        valid.path().join("build.omg"),
        make_build_omg(&library_object),
    )
    .unwrap();
    let build_directory = valid.path().join("out");
    let successful_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(valid.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args([
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        successful_output.status.success(),
        "independently authored r10 + stack policy build failed:\n{}\n{}",
        String::from_utf8_lossy(&successful_output.stdout),
        String::from_utf8_lossy(&successful_output.stderr)
    );
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let run = Command::new(build_directory.join("r10_stack_probe"))
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "native r10 + stack execution (37 - 5 == 32) failed: {run:?}\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
    }

    // 2. Assigning both live arguments to r10 must reject at the Calling<R10StackPolicy> span.
    let duplicate = TemporaryDirectory::create("authored-r10-stack-duplicate", false).unwrap();
    let duplicate_source = make_program(&plan_body(
        "|abi|::ValueLocation::Register { register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8 }",
    ));
    let expected_duplicate_location = calling_location(&duplicate_source);
    fs::write(duplicate.path().join("main.omg"), &duplicate_source).unwrap();
    fs::write(
        duplicate.path().join("build.omg"),
        make_build_omg("libcustom.so"),
    )
    .unwrap();
    let rejected = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(duplicate.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !rejected.status.success(),
        "assigning both live arguments to r10 must reject"
    );
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        stderr.contains("reuses a register occupied by another parameter"),
        "expected duplicate r10 rejection, got:\n{stderr}"
    );
    assert!(
        stderr.contains(&expected_duplicate_location),
        "expected duplicate r10 rejection at `{expected_duplicate_location}`, got:\n{stderr}"
    );

    // 3. Explicit policy rejection must report at the exact Calling<R10StackPolicy> span.
    let explicit_rejection =
        TemporaryDirectory::create("authored-calling-policy-rejection", false).unwrap();
    let rejection_source = make_program(
        r#"        |abi|::BoundaryPlanResult::Rejected {
            reason: |abi|::CallingPolicyRejection {
                reason: "custom policy rejected signature" as + |abi|::Utf8
            }
        }"#,
    );
    let expected_rejection_location = calling_location(&rejection_source);
    fs::write(
        explicit_rejection.path().join("main.omg"),
        &rejection_source,
    )
    .unwrap();
    fs::write(
        explicit_rejection.path().join("build.omg"),
        make_build_omg("libcustom.so"),
    )
    .unwrap();
    let rejected = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(explicit_rejection.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !rejected.status.success(),
        "explicit calling policy rejection must fail the build"
    );
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        stderr.contains("calling policy rejected the boundary: custom policy rejected signature"),
        "expected policy rejection reason, got:\n{stderr}"
    );
    assert!(
        stderr.contains(&expected_rejection_location),
        "expected policy rejection at `{expected_rejection_location}`, got:\n{stderr}"
    );

    // 4. Binding a CallReturn policy to a Syscall locator must reject at the Calling<Policy> span.
    let locator_mismatch =
        TemporaryDirectory::create("authored-calling-locator-mismatch", false).unwrap();
    let expected_mismatch_location = calling_location(&valid_source);
    fs::write(locator_mismatch.path().join("main.omg"), &valid_source).unwrap();
    fs::write(
        locator_mismatch.path().join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "r10_stack_syscall_mismatch" };
    let _system: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::CustomSub::sub_r10_stack>(plan, linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 39 });
}
"#,
    )
    .unwrap();
    let mismatched = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(locator_mismatch.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !mismatched.status.success(),
        "binding a CallReturn policy to a Syscall locator must reject"
    );
    let stderr = String::from_utf8_lossy(&mismatched.stderr);
    assert!(
        stderr.contains("SupervisorCall"),
        "expected SupervisorCall locator mismatch refusal, got:\n{stderr}"
    );
    assert!(
        stderr.contains(&expected_mismatch_location),
        "expected locator mismatch refusal at `{expected_mismatch_location}`, got:\n{stderr}"
    );
}

fn minimal_windows_x64_r10_stack_dll() -> Vec<u8> {
    // Minimal 3-sector PE32+ x86-64 DLL exporting `sub_r10_stack`:
    //   mov rax, [rsp + 8]  ; 48 8b 44 24 08
    //   sub r10, rax        ; 49 29 c2
    //   mov rax, r10        ; 4c 89 d0
    //   ret                 ; c3
    let mut bytes = vec![0u8; 0x600];
    let put_u16 = |buffer: &mut [u8], offset: usize, value: u16| {
        buffer[offset..offset + 2].copy_from_slice(&value.to_le_bytes())
    };
    let put_u32 = |buffer: &mut [u8], offset: usize, value: u32| {
        buffer[offset..offset + 4].copy_from_slice(&value.to_le_bytes())
    };
    let put_u64 = |buffer: &mut [u8], offset: usize, value: u64| {
        buffer[offset..offset + 8].copy_from_slice(&value.to_le_bytes())
    };

    // DOS header
    bytes[0..2].copy_from_slice(b"MZ");
    put_u32(&mut bytes, 0x3c, 0x40); // e_lfanew

    // PE signature + COFF header at 0x40
    let pe_header_offset = 0x40;
    bytes[pe_header_offset..pe_header_offset + 4].copy_from_slice(b"PE\0\0");
    put_u16(&mut bytes, pe_header_offset + 4, 0x8664); // Machine: AMD64
    put_u16(&mut bytes, pe_header_offset + 6, 2); // NumberOfSections (.text, .rdata)
    put_u16(&mut bytes, pe_header_offset + 20, 0xF0); // SizeOfOptionalHeader (PE32+)
    put_u16(&mut bytes, pe_header_offset + 22, 0x2022); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE | DLL

    // Optional header (PE32+) at 0x58
    let optional_header_offset = pe_header_offset + 24;
    put_u16(&mut bytes, optional_header_offset, 0x20B); // Magic: PE32+
    put_u32(&mut bytes, optional_header_offset + 4, 0x200); // SizeOfCode
    put_u32(&mut bytes, optional_header_offset + 8, 0x200); // SizeOfInitializedData
    put_u32(&mut bytes, optional_header_offset + 16, 0); // AddressOfEntryPoint (none needed for data/leaf DLL)
    put_u32(&mut bytes, optional_header_offset + 20, 0x1000); // BaseOfCode
    put_u64(&mut bytes, optional_header_offset + 24, 0x1_8000_0000); // ImageBase
    put_u32(&mut bytes, optional_header_offset + 32, 0x1000); // SectionAlignment
    put_u32(&mut bytes, optional_header_offset + 36, 0x200); // FileAlignment
    put_u16(&mut bytes, optional_header_offset + 40, 6); // MajorOperatingSystemVersion
    put_u16(&mut bytes, optional_header_offset + 48, 6); // MajorSubsystemVersion
    put_u32(&mut bytes, optional_header_offset + 56, 0x3000); // SizeOfImage
    put_u32(&mut bytes, optional_header_offset + 60, 0x200); // SizeOfHeaders
    put_u16(&mut bytes, optional_header_offset + 68, 3); // Subsystem: WINDOWS_CUI
    put_u16(&mut bytes, optional_header_offset + 70, 0x0160); // HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT
    put_u64(&mut bytes, optional_header_offset + 72, 0x10_0000); // SizeOfStackReserve
    put_u64(&mut bytes, optional_header_offset + 80, 0x1000); // SizeOfStackCommit
    put_u64(&mut bytes, optional_header_offset + 88, 0x10_0000); // SizeOfHeapReserve
    put_u64(&mut bytes, optional_header_offset + 96, 0x1000); // SizeOfHeapCommit
    put_u32(&mut bytes, optional_header_offset + 108, 16); // NumberOfRvaAndSizes
    // DataDirectory[0]: Export Table at RVA 0x2000, size 0x4F
    put_u32(&mut bytes, optional_header_offset + 112, 0x2000);
    put_u32(&mut bytes, optional_header_offset + 116, 0x4F);

    // Section headers at 0x148 (2 * 40 bytes = 80 bytes -> ends at 0x198 <= 0x200)
    let text_section = optional_header_offset + 0xF0;
    bytes[text_section..text_section + 5].copy_from_slice(b".text");
    put_u32(&mut bytes, text_section + 8, 12); // VirtualSize
    put_u32(&mut bytes, text_section + 12, 0x1000); // VirtualAddress
    put_u32(&mut bytes, text_section + 16, 0x200); // SizeOfRawData
    put_u32(&mut bytes, text_section + 20, 0x200); // PointerToRawData
    put_u32(&mut bytes, text_section + 36, 0x6000_0020); // CODE | EXECUTE | READ

    let read_only_data_section = text_section + 40;
    bytes[read_only_data_section..read_only_data_section + 6].copy_from_slice(b".rdata");
    put_u32(&mut bytes, read_only_data_section + 8, 0x4F); // VirtualSize
    put_u32(&mut bytes, read_only_data_section + 12, 0x2000); // VirtualAddress
    put_u32(&mut bytes, read_only_data_section + 16, 0x200); // SizeOfRawData
    put_u32(&mut bytes, read_only_data_section + 20, 0x400); // PointerToRawData
    put_u32(&mut bytes, read_only_data_section + 36, 0x4000_0040); // INITIALIZED_DATA | READ

    // .text at 0x200 (RVA 0x1000)
    let code: [u8; 12] = [
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax, [rsp + 8]
        0x49, 0x29, 0xc2, // sub r10, rax
        0x4c, 0x89, 0xd0, // mov rax, r10
        0xc3, // ret
    ];
    bytes[0x200..0x200 + code.len()].copy_from_slice(&code);

    // .rdata at 0x400 (RVA 0x2000): IMAGE_EXPORT_DIRECTORY (40 bytes)
    let export_directory_offset = 0x400;
    put_u32(&mut bytes, export_directory_offset + 12, 0x2032); // Name RVA ("custom_sub.dll")
    put_u32(&mut bytes, export_directory_offset + 16, 1); // Base ordinal
    put_u32(&mut bytes, export_directory_offset + 20, 1); // NumberOfFunctions
    put_u32(&mut bytes, export_directory_offset + 24, 1); // NumberOfNames
    put_u32(&mut bytes, export_directory_offset + 28, 0x2028); // AddressOfFunctions
    put_u32(&mut bytes, export_directory_offset + 32, 0x202C); // AddressOfNames
    put_u32(&mut bytes, export_directory_offset + 36, 0x2030); // AddressOfNameOrdinals
    put_u32(&mut bytes, export_directory_offset + 0x28, 0x1000); // EAT[0] -> sub_r10_stack
    put_u32(&mut bytes, export_directory_offset + 0x2C, 0x2041); // ENT[0] -> "sub_r10_stack"
    put_u16(&mut bytes, export_directory_offset + 0x30, 0); // EOT[0] -> ordinal index 0
    bytes[export_directory_offset + 0x32..export_directory_offset + 0x41]
        .copy_from_slice(b"custom_sub.dll\0");
    bytes[export_directory_offset + 0x41..export_directory_offset + 0x4F]
        .copy_from_slice(b"sub_r10_stack\0");
    bytes
}

#[test]
fn independently_authored_windows_x86_64_r10_stack_policy_executes_and_duplicate_r10_rejects() {
    let library_root = support::repository_root().join("source/library");
    let make_program = |second_location: &str| {
        format!(
            r#"use {{system}}/calling/calling.omg as abi;

public R10StackPolicy satisfies |abi|::CallingPolicy {{
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {{
        mutable plan: |abi|::BoundaryEntryPlan;
        plan.call.parameter_count = 2;
        plan.call.parameters[0].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[0].location_count = 1;
        plan.call.parameters[0].locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.parameters[1].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[1].location_count = 1;
        plan.call.parameters[1].locations[0] = {second_location};
        plan.call.has_result = true;
        plan.call.result.shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.result.location_count = 1;
        plan.call.result.locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::X86Rax, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.stack_alignment = 16;
        plan.call.shadow_bytes = 0;
        plan.call.entry_control = |abi|::EntryControl::CallReturn;
        plan.call.ordinary_clobbers.registers[0] = |abi|::MachineRegister::X86Rax;
        plan.call.ordinary_clobbers.registers[1] = |abi|::MachineRegister::X86R10;
        plan.call.ordinary_clobbers.registers[2] = |abi|::MachineRegister::X86R11;
        plan.call.ordinary_clobbers.register_count = 3;
        plan.state.initial_regime = |abi|::MachineRegime::X86Long64;
        plan.state.permitted_transitive_use.general_registers = true;
        plan.state.permitted_transitive_use.flags = true;
        plan.state.stack = |abi|::EntryStack::ProviderSelected;
        plan.state.preemption = |abi|::Preemption::NotApplicable;
        |abi|::BoundaryPlanResult::Accepted {{ plan: plan }}
    }}
}}

boundary trait CustomSub: |abi|::Calling<R10StackPolicy> {{
    machine sub_r10_stack(lhs: i64, rhs: i64) -> i64 reaches none;
}}

public machine main() crashes? Trap {{
    let result: i64 = CustomSub::sub_r10_stack(37, 5);
    transition result == 32 {{ true -> done(), false -> bad() }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };
    let build_omg = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "r10_stack_win_probe" };
    let _system: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::CustomSub::sub_r10_stack>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "custom_sub.dll", export: "sub_r10_stack"
        } });
}
"#;

    // 1. Valid independently authored r10 + stack policy builds (and executes on windows_x86_64).
    let valid = TemporaryDirectory::create("authored-r10-stack-win-valid", false).unwrap();
    let valid_source = make_program(
        "|abi|::ValueLocation::Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 8, alignment: 8 }",
    );
    fs::write(valid.path().join("main.omg"), &valid_source).unwrap();
    fs::write(valid.path().join("build.omg"), build_omg).unwrap();
    let build_directory = valid.path().join("out");
    let successful_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(valid.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args([
            "build",
            "--target",
            "windows_x86_64",
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        successful_output.status.success(),
        "independently authored windows_x86_64 r10 + stack policy build failed:\n{}\n{}",
        String::from_utf8_lossy(&successful_output.stdout),
        String::from_utf8_lossy(&successful_output.stderr)
    );
    if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        fs::write(
            build_directory.join("custom_sub.dll"),
            minimal_windows_x64_r10_stack_dll(),
        )
        .unwrap();
        let run = Command::new(build_directory.join("r10_stack_win_probe.exe"))
            .current_dir(&build_directory)
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "native windows_x86_64 r10 + stack execution (37 - 5 == 32) failed: {run:?}\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
    }

    // 2. Assigning both live arguments to r10 must reject on windows_x86_64 too.
    let duplicate = TemporaryDirectory::create("authored-r10-stack-win-duplicate", false).unwrap();
    let duplicate_source = make_program(
        "|abi|::ValueLocation::Register { register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8 }",
    );
    fs::write(duplicate.path().join("main.omg"), &duplicate_source).unwrap();
    fs::write(duplicate.path().join("build.omg"), build_omg).unwrap();
    let rejected = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(duplicate.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .args(["build", "--target", "windows_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !rejected.status.success(),
        "assigning both live arguments to r10 must reject on windows_x86_64"
    );
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        stderr.contains("reuses a register occupied by another parameter"),
        "expected duplicate r10 rejection, got:\n{stderr}"
    );
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn closed_callback_registrar_executes_natively_across_package_boundary_and_rejects_substitution() {
    let scratch = TemporaryDirectory::create("closed-callback-registrar", false).unwrap();
    let library_root = support::repository_root().join("source/library");
    let target = target::TargetProfile::host().target_name();

    // Compile a real native C registrar that invokes the callback pointer with `seed`
    // and adds 5 to its return value.
    let c_source = scratch.path().join("registrar.c");
    fs::write(
        &c_source,
        r#"#include <stdint.h>
typedef uint32_t (*timer_callback)(uint32_t);
uint32_t register_timer(timer_callback handler, uint32_t seed) {
    return handler(seed) + 5u;
}
"#,
    )
    .unwrap();
    let (native_library, locator) = if cfg!(target_os = "macos") {
        let dylib = scratch.path().join("libtimer_registrar.dylib");
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-dynamiclib",
            ])
            .arg(&c_source)
            .arg("-o")
            .arg(&dylib)
            .output()
            .unwrap();
        assert!(
            compiler_output.status.success(),
            "cc failed: {}",
            String::from_utf8_lossy(&compiler_output.stderr)
        );
        let locator = format!(
            r#"|native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
                install_name: "{}", symbol: "_register_timer"
            }} }}"#,
            dylib.display()
        );
        (dylib, locator)
    } else {
        let shared_library = scratch.path().join("libtimer_registrar.so");
        let map = scratch.path().join("registrar.map");
        fs::write(&map, "TIMER_1 { global: register_timer; local: *; };\n").unwrap();
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
            ])
            .arg(format!("-Wl,--version-script={}", map.display()))
            .arg(&c_source)
            .arg("-o")
            .arg(&shared_library)
            .output()
            .unwrap();
        assert!(
            compiler_output.status.success(),
            "cc failed: {}",
            String::from_utf8_lossy(&compiler_output.stderr)
        );
        let locator = format!(
            r#"|native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
                object: "{}", symbol: "register_timer", version: "TIMER_1"
            }} }}"#,
            shared_library.display()
        );
        (shared_library, locator)
    };
    let _ = &native_library;

    let provider = scratch.path().join("timer_pkg");
    let consumer = scratch.path().join("app");
    fs::create_dir(&provider).unwrap();
    fs::create_dir(&consumer).unwrap();

    fs::write(
        provider.join("main.omg"),
        r#"public boundary trait TimerCallback {
    machine call(tick: u32) -> u32 reaches none;
}
public TimerHandler satisfies TimerCallback {
    machine call(tick: u32) -> u32 reaches none {
        transition tick <= 1000 { true -> tick + 17, false -> tick }
    }
}
public OtherHandler satisfies TimerCallback {
    machine call(tick: u32) -> u32 reaches none {
        transition tick <= 1000 { true -> tick + 99, false -> tick }
    }
}
public boundary trait Registrar {
    machine register<const Selected: TimerCallback::call>(
        native callback handler from Selected,
        seed: u32
    ) -> u32 reaches none;
}
public machine invoke_timer(seed: u32) -> u32
reaches none invokes Registrar {
    Registrar::register::<TimerHandler::call>(seed)
}
public machine invoke_other(seed: u32) -> u32
reaches none invokes Registrar {
    Registrar::register::<OtherHandler::call>(seed)
}
"#,
    )
    .unwrap();
    fs::write(
        provider.join("build.omg"),
        format!(
            r#"use main.omg as api;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Package {{ name: "timer_pkg" }};
    Build::bind_native::<|api|::Registrar::register<|api|::TimerHandler::call>>(plan, {target},
        {locator});
}}
"#
        ),
    )
    .unwrap();

    fs::write(
        consumer.join("main.omg"),
        r#"use {timer}/main.omg as timer;
public machine main()
reaches none invokes |timer|::Registrar crashes? Trap {
    let observed: u32 = |timer|::invoke_timer(20);
    transition observed == 42 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
    )
    .unwrap();
    fs::write(
        consumer.join("build.omg"),
        format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "timer_app" }};
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../timer_pkg" }});
    |dependency|::with_alias(@mutable dep, "timer");
    _ = Build::dependency(plan, dep);
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}
"#
        ),
    )
    .unwrap();

    let omega = |directory: &std::path::Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(std::process::Stdio::null())
            .args(args)
            .output()
            .unwrap()
    };

    // 1. Native build and execution across the package boundary.
    let build_directory = scratch.path().join("out");
    let built = omega(
        &consumer,
        &[
            "build",
            "--target",
            target,
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        built.status.success(),
        "native build failed:\n{}\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    let run = Command::new(build_directory.join("timer_app"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "native callback execution failed: {run:?}"
    );

    // 2. Native registration grants no portable execution authority.
    let psi_path = scratch.path().join("program.psi");
    let emitted = omega(
        &consumer,
        &[
            "--target",
            target,
            "--emit-psi",
            psi_path.to_str().unwrap(),
            "build.omg",
        ],
    );
    let refusal = String::from_utf8_lossy(&emitted.stderr);
    assert!(!emitted.status.success(), "unexpected portable callback");
    assert!(
        refusal.contains("Psi synchronization admission refused") && refusal.contains("tag 152"),
        "{refusal}"
    );
    assert!(
        !psi_path.exists(),
        "refused callback published a Psi artifact"
    );

    // 3. Calling the unbound handler `OtherHandler::call` must be refused because
    //    only `Registrar::register<TimerHandler::call>` was bound.
    fs::write(
        consumer.join("main.omg"),
        r#"use {timer}/main.omg as timer;
public machine main()
reaches none invokes |timer|::Registrar crashes? Trap {
    let observed: u32 = |timer|::invoke_other(20);
    transition observed == 124 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
    )
    .unwrap();
    let refused = omega(
        &consumer,
        &[
            "build",
            "--target",
            target,
            "--build-dir",
            scratch.path().join("refused").to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        !refused.status.success(),
        "binding Registrar::register<TimerHandler::call> must not supply OtherHandler::call"
    );
}

#[test]
fn ordinary_package_cannot_forge_compiler_intrinsic_backing() {
    let library_root = support::repository_root().join("source/library");
    let target = target::TargetProfile::LinuxX64.target_name();

    // 1. Retired `via ForeignBinding::CompilerIntrinsic` syntax is rejected.
    let via_case = TemporaryDirectory::create("forged-via-compiler-intrinsic", false).unwrap();
    fs::write(
        via_case.path().join("main.omg"),
        r#"public boundary trait FakeIntrinsic {
    machine exit_process(code: i32) reaches none;
}
public FakeProvider satisfies FakeIntrinsic {
    machine exit_process(code: i32) reaches none via ForeignBinding::CompilerIntrinsic;
}
public machine main() {
    FakeIntrinsic::exit_process(0);
}
"#,
    )
    .unwrap();
    fs::write(
        via_case.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "forged_via" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::FakeIntrinsic, |app|::FakeProvider>(plan, linux_x86_64);
}
"#,
    )
    .unwrap();
    let via_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(via_case.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(std::process::Stdio::null())
        .args(["--check", "--target", target, "build.omg"])
        .output()
        .unwrap();
    assert!(
        !via_output.status.success(),
        "retired `via ForeignBinding::CompilerIntrinsic` must be refused"
    );

    // 2. Copying a sealed core intrinsic name and bodyless signature in an ordinary
    //    package grants no compiler backing (neither ProcessExitPrimitive nor
    //    UefiOsHandoffTermination).
    let copy_case = TemporaryDirectory::create("forged-copied-intrinsic-name", false).unwrap();
    fs::write(
        copy_case.path().join("main.omg"),
        r#"public machine ProcessExitPrimitive(code: i32) reaches none;
public machine main() {
    ProcessExitPrimitive(0);
}
"#,
    )
    .unwrap();
    fs::write(
        copy_case.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "forged_copy" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let copy_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(copy_case.path())
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(std::process::Stdio::null())
        .args(["--check", "--target", target, "build.omg"])
        .output()
        .unwrap();
    assert!(
        !copy_output.status.success(),
        "copying a sealed intrinsic name in an ordinary package must not grant compiler backing"
    );
}
