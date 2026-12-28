// We test native binding ownership in package locks, custom calling policies across
// Linux and Windows, closed native callbacks, and refusal of forged compiler intrinsics.
use super::{
    application_manifest_with_dependencies, assert_audit_with_code,
    assert_omega_with_library_fails, assert_omega_with_library_succeeds, project,
    run_omega_with_library,
};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, process::Command};

fn r10_stack_policy_program(body: &str) -> String {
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
}

fn r10_stack_plan_body(second_location: &str) -> String {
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
}

#[test]
fn native_callback_keeps_its_own_boundary_dependencies() {
    let fixture_directory = project::fixture_directory("native_callback/run/only_provider");
    let scratch_directory = TemporaryDirectory::create("callback-only-provider", false).unwrap();
    let output_directory = scratch_directory.path().join("out");
    for file_name in ["build.omg", "main.omg"] {
        fs::copy(
            fixture_directory.join(file_name),
            scratch_directory.path().join(file_name),
        )
        .unwrap();
    }
    let build_arguments = [
        "build",
        "--build-dir",
        output_directory.to_str().unwrap(),
        "build.omg",
    ];
    assert_omega_with_library_succeeds(scratch_directory.path(), &build_arguments);
    project::assert_executable_exit(
        &output_directory.join(format!("callback_only{}", std::env::consts::EXE_SUFFIX)),
        0,
        "callback_only",
    );

    // Reaching the callback creates demand, not permission to call an unbound symbol.
    let manifest_path = scratch_directory.path().join("build.omg");
    let missing_binding: String = fs::read_to_string(&manifest_path)
        .unwrap()
        .split_inclusive(");")
        .filter(|statement| !statement.contains("Numbers::magnitude"))
        .collect();
    fs::write(manifest_path, missing_binding).unwrap();
    let (_, reason) = assert_omega_with_library_fails(
        scratch_directory.path(),
        &build_arguments,
        "unbound callback dependency",
    );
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
    let scratch_directory = TemporaryDirectory::create("native-binding-ownership", false).unwrap();
    let fixture_directory = project::fixture_directory("packages/pass/native_binding_ownership");
    for package_name in [consumer_name, "reading"] {
        let package_directory = scratch_directory.path().join(package_name);
        fs::create_dir(&package_directory).unwrap();
        for file_name in ["build.omg", "main.omg"] {
            fs::copy(
                fixture_directory.join(package_name).join(file_name),
                package_directory.join(file_name),
            )
            .unwrap();
        }
    }

    let consumer_directory = scratch_directory.path().join(consumer_name);
    assert_omega_with_library_succeeds(
        &consumer_directory,
        &[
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
        ],
    );

    let lock_text = fs::read_to_string(consumer_directory.join("omega.lock")).unwrap();
    let packages: Vec<_> = lock_text
        .split("\npackage\nsource\nname \"")
        .skip(1)
        .map(|row| row.split_once('"').unwrap().0)
        .collect();
    let occurrences: Vec<_> = lock_text.split("\noccurrence ").skip(1).collect();
    assert_eq!(occurrences.len(), 2);
    for occurrence in occurrences {
        let package_index: usize = occurrence
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap();
        let locator = match packages[package_index] {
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
    let scratch_directory = project::stage(
        "review-borrowed-native-array",
        &[
            (
                "reader/build.omg",
                r#"use {omega}/build/dependency.omg;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "reader" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "../probe" }));
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
            ("reader/main.omg", "public machine main() {}"),
            (
                "probe/main.omg",
                "boundary trait Probe {\n    machine read<const Size: u64>(bytes: @[u8; Size]) -> u32 reaches none;\n}",
            ),
            (
                "probe/build.omg",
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
            ),
        ],
    );
    let report = assert_audit_with_code(
        &scratch_directory.path().join("reader"),
        "windows_x86_64",
        &["--details"],
        3,
    );
    assert!(report.contains("fresh-analysis complete"), "{report}");
    let bindings: Vec<_> = report
        .lines()
        .filter(|line| line.starts_with("  native binding "))
        .collect();
    assert_eq!(bindings.len(), 2, "{report}");
    for (export_name, extent) in [("ReadFour", 4), ("ReadEight", 8)] {
        let line = bindings
            .iter()
            .find(|line| line.ends_with(&format!(r#" -> DLL "probe.dll" export "{export_name}""#)))
            .unwrap();
        assert!(
            line.contains(r#""probe"::"#)
                && line.contains(&format!("<index-expression(integer({extent}))>")),
            "{line}"
        );
        let (before_export, _) = report
            .split_once(&format!("bytes \"{export_name}\""))
            .unwrap();
        let (_, binding) = before_export
            .rsplit_once("\n          field application {")
            .unwrap();
        assert!(binding.contains(&format!("literal({extent})")), "{binding}");
    }
}

#[test]
fn package_review_discloses_the_windows_utf8_import_without_any_converter_callers() {
    let scratch_directory = project::stage(
        "unused-generic-windows-converter",
        &[
            (
                "consumer/build.omg",
                r#"use {omega}/build/dependency.omg;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "consumer" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "../windows" }));
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
            ("consumer/main.omg", "public machine main() {}"),
            (
                "windows/build.omg",
                r#"use main.omg as api;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "windows" };
    Build::bind_native::<|api|::WindowsFilesystemUtf8Io::utf8>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "WideCharToMultiByte"
        } });
}"#,
            ),
        ],
    );
    let consumer_directory = scratch_directory.path().join("consumer");
    let library_directory = scratch_directory.path().join("windows");
    let library_root = project::library_root_directory();
    // Use the system package's own boundary with both capacity binders and its
    // predicates. None of the path, reparse or directory clients are in this product.
    fs::copy(
        library_root.join("system/filesystem/platforms/windows/raw/path_query_native.omg"),
        library_directory.join("main.omg"),
    )
    .unwrap();

    let audit = |expected_code: i32| {
        assert_audit_with_code(
            &consumer_directory,
            "windows_x86_64",
            &["--details"],
            expected_code,
        )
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

    let client_source = r#"
public machine encode_one(source: @[u16; 1], output: @mutable [u8; 4]) -> i32 {
    let count: i32 = WindowsFilesystemUtf8Io::utf8::<1, 4>(65001, 128, source, 1, output, 4, 0, 0);
    transition { _ -> (count) }
}
public machine encode_two(source: @[u16; 2], output: @mutable [u8; 8]) -> i32 {
    let count: i32 = WindowsFilesystemUtf8Io::utf8::<2, 8>(65001, 128, source, 2, output, 8, 0, 0);
    transition { _ -> (count) }
}
"#;
    let library_main_path = library_directory.join("main.omg");
    let original_library_source = fs::read_to_string(&library_main_path).unwrap();
    fs::write(
        &library_main_path,
        format!("{original_library_source}{client_source}"),
    )
    .unwrap();
    let used_report = audit(3);
    assert!(
        used_report.contains("fresh-analysis complete"),
        "{used_report}"
    );
    assert!(!used_report.contains("tag unused_generic"), "{used_report}");
    let applications: Vec<_> = used_report
        .split(r#"bytes "WideCharToMultiByte""#)
        .collect();
    assert_eq!(applications.len(), 3, "{used_report}");
    for buffer_size in [4, 8] {
        assert!(
            applications[..2].iter().any(|prefix| {
                prefix
                    .rsplit_once("\n          field application {")
                    .is_some_and(|(_, row)| {
                        row.contains(&format!("literal({buffer_size})"))
                            && row.contains("field calling {")
                    })
            }),
            "{used_report}"
        );
    }

    fs::write(&library_main_path, &original_library_source).unwrap();
    assert_omega_with_library_succeeds(
        &consumer_directory,
        &[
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
        ],
    );
    let lock_text = fs::read_to_string(consumer_directory.join("omega.lock")).unwrap();
    assert!(lock_text.contains("tag unused_generic"), "{lock_text}");
    let accepted_report = audit(0);
    assert!(
        accepted_report.contains("accepted-policy equal-to-fresh"),
        "{accepted_report}"
    );

    // The accepted source graph above pins the original package contents.
    fs::remove_file(consumer_directory.join("omega.lock")).unwrap();
    fs::copy(
        library_root.join("system/calling/calling.omg"),
        library_directory.join("calling.omg"),
    )
    .unwrap();
    let boundary = original_library_source.replace(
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
    let custom_policy = with_policy(
        "mutable empty: |abi|::BoundaryEntryPlan;
        transition { _ -> |abi|::BoundaryPlanResult::Accepted { plan: empty } }",
    );
    fs::write(&library_main_path, &custom_policy).unwrap();
    let unused_report = audit(3);
    assert!(
        unused_report
            .split("tag unused_generic")
            .skip(1)
            .any(|binding| {
                binding
                    .split_once("field custom_calling_policy")
                    .and_then(|(_, fields)| fields.split_once("field source_occurrence"))
                    .is_some_and(|(policy, _)| policy.contains("CheckedPolicy"))
            }),
        "{unused_report}"
    );
    let predicate_binders = custom_policy
        .replace("[u16; Units]", "[u16; 1]")
        .replace("[u8; Bytes]", "[u8; 4]");
    fs::write(&library_main_path, predicate_binders).unwrap();
    assert!(audit(3).contains("<Units, Bytes>"));

    fs::write(
        &library_main_path,
        format!("{custom_policy}{client_source}"),
    )
    .unwrap();
    let rejected_report = audit(1);
    assert!(
        rejected_report
            .contains("plan places 0 parameters for a boundary signature with 8 native parameters"),
        "{rejected_report}"
    );

    let refusal_policy = with_policy(
        r#"transition { _ -> |abi|::BoundaryPlanResult::Rejected {
            reason: |abi|::CallingPolicyRejection { reason: "taille de tampon refusée" as + |abi|::Utf8 }
        } }"#,
    );
    fs::write(
        &library_main_path,
        format!("{refusal_policy}{client_source}"),
    )
    .unwrap();
    let rejected_report = audit(1);
    // The audit quotes the diagnostic, whose bounded renderer escapes non-ASCII octets.
    assert!(
        rejected_report
            .contains(r"calling policy rejected the boundary: taille de tampon refus\\xc3\\xa9e"),
        "{rejected_report}"
    );
}

#[test]
fn linux_openat_calling_policy_missing_policy_refusal_unannotated_boundary_and_foreign_import() {
    // 1. Real {system} Linux filesystem (`openat`) and clock policies on linux_x86_64 and linux_arm64.
    let system_case = project::stage(
        "linux-system-calling-policies",
        &[
            (
                "main.omg",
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
            ),
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(plan, system);
    plan.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
            ),
            (
                "product.omg",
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
            ),
        ],
    );
    for target_name in ["linux_x86_64", "linux_arm64"] {
        assert_omega_with_library_succeeds(
            system_case.path(),
            &["build", "--target", target_name, "build.omg"],
        );
    }

    // 2. Direct openat with authored Linux syscall policies on x86-64 and arm64,
    //    ordinary unannotated boundary, and explicit foreign import.
    let positive_case = project::stage(
        "linux-openat-positive",
        &[
            (
                "main.omg",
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
            ),
            (
                "build.omg",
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
            ),
        ],
    );
    for target_name in ["linux_x86_64", "linux_arm64"] {
        assert_omega_with_library_succeeds(
            positive_case.path(),
            &["build", "--target", target_name, "build.omg"],
        );
    }

    // 3. Missing-policy refusal: openat bound to Syscall without Calling<Policy> must reject.
    let missing_policy = project::stage(
        "linux-openat-missing-policy",
        &[
            (
                "main.omg",
                r#"boundary trait UnannotatedOpenAt {
    machine openat(dirfd: i32, path: @[u8; 8], flags: i32, mode: i32) -> i32 reaches none;
}

public machine main() {
    let path: [u8; 8] = [47, 0, 0, 0, 0, 0, 0, 0];
    let _fd: i32 = UnannotatedOpenAt::openat(-100, @path, 0, 0);
}
"#,
            ),
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "openat_missing_policy" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::UnannotatedOpenAt::openat>(plan, linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 257 });
}
"#,
            ),
        ],
    );
    let (_, refusal) = assert_omega_with_library_fails(
        missing_policy.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
        "unannotated syscall openat must be refused",
    );
    assert!(
        refusal.contains("SupervisorCall"),
        "expected SupervisorCall refusal for unannotated openat syscall, got:\n{refusal}"
    );
}

#[test]
fn independently_authored_x86_64_r10_stack_policy_accepts_and_duplicate_r10_rejects() {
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
    let make_build_manifest = |object_path: &str| {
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
            object: "{object_path}", symbol: "sub_r10_stack", version: "CUSTOM_1.0"
        }} }});
}}
"#
        )
    };

    // 1. Valid independently authored r10 + stack policy builds (and executes on linux_x86_64).
    let valid_directory = TemporaryDirectory::create("authored-r10-stack-valid", false).unwrap();
    let valid_source = r10_stack_policy_program(&r10_stack_plan_body(
        "|abi|::ValueLocation::Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 8, alignment: 8 }",
    ));
    let library_object = if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let assembly_path = valid_directory.path().join("custom_sub.S");
        let version_map_path = valid_directory.path().join("custom_sub.map");
        let shared_object_path = valid_directory.path().join("libcustom.so");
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
        fs::write(
            &version_map_path,
            "CUSTOM_1.0 { global: sub_r10_stack; local: *; };\n",
        )
        .unwrap();
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args(["-shared", "-fPIC"])
            .arg(format!(
                "-Wl,--version-script={}",
                version_map_path.display()
            ))
            .arg(&assembly_path)
            .arg("-o")
            .arg(&shared_object_path)
            .output()
            .unwrap();
        assert!(
            compiler_output.status.success(),
            "building libcustom.so failed: {}",
            String::from_utf8_lossy(&compiler_output.stderr)
        );
        shared_object_path.display().to_string()
    } else {
        "libcustom.so".to_owned()
    };
    project::write(
        valid_directory.path(),
        &[
            ("main.omg", &valid_source),
            ("build.omg", &make_build_manifest(&library_object)),
        ],
    );
    let build_directory = valid_directory.path().join("out");
    assert_omega_with_library_succeeds(
        valid_directory.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        project::assert_executable_exit(
            &build_directory.join("r10_stack_probe"),
            0,
            "native r10 + stack execution (37 - 5 == 32)",
        );
    }

    // 2. Assigning both live arguments to r10 must reject at the Calling<R10StackPolicy> span.
    let duplicate_source = r10_stack_policy_program(&r10_stack_plan_body(
        "|abi|::ValueLocation::Register { register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8 }",
    ));
    let expected_duplicate_location = calling_location(&duplicate_source);
    let duplicate_directory = project::stage(
        "authored-r10-stack-duplicate",
        &[
            ("main.omg", &duplicate_source),
            ("build.omg", &make_build_manifest("libcustom.so")),
        ],
    );
    let (_, duplicate_report) = assert_omega_with_library_fails(
        duplicate_directory.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
        "assigning both live arguments to r10 must reject",
    );
    assert!(
        duplicate_report.contains("reuses a register occupied by another parameter"),
        "expected duplicate r10 rejection, got:\n{duplicate_report}"
    );
    assert!(
        duplicate_report.contains(&expected_duplicate_location),
        "expected duplicate r10 rejection at `{expected_duplicate_location}`, got:\n{duplicate_report}"
    );

    // 3. Explicit policy rejection must report at the exact Calling<R10StackPolicy> span.
    let rejection_source = r10_stack_policy_program(
        r#"        |abi|::BoundaryPlanResult::Rejected {
            reason: |abi|::CallingPolicyRejection {
                reason: "custom policy rejected signature" as + |abi|::Utf8
            }
        }"#,
    );
    let expected_rejection_location = calling_location(&rejection_source);
    let explicit_rejection_directory = project::stage(
        "authored-calling-policy-rejection",
        &[
            ("main.omg", &rejection_source),
            ("build.omg", &make_build_manifest("libcustom.so")),
        ],
    );
    let (_, rejection_report) = assert_omega_with_library_fails(
        explicit_rejection_directory.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
        "explicit calling policy rejection must fail the build",
    );
    assert!(
        rejection_report
            .contains("calling policy rejected the boundary: custom policy rejected signature"),
        "expected policy rejection reason, got:\n{rejection_report}"
    );
    assert!(
        rejection_report.contains(&expected_rejection_location),
        "expected policy rejection at `{expected_rejection_location}`, got:\n{rejection_report}"
    );

    // 4. Binding a CallReturn policy to a Syscall locator must reject at the Calling<Policy> span.
    let expected_mismatch_location = calling_location(&valid_source);
    let locator_mismatch_directory = project::stage(
        "authored-calling-locator-mismatch",
        &[
            ("main.omg", &valid_source),
            (
                "build.omg",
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
            ),
        ],
    );
    let (_, mismatch_report) = assert_omega_with_library_fails(
        locator_mismatch_directory.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
        "binding a CallReturn policy to a Syscall locator must reject",
    );
    assert!(
        mismatch_report.contains("SupervisorCall"),
        "expected SupervisorCall locator mismatch refusal, got:\n{mismatch_report}"
    );
    assert!(
        mismatch_report.contains(&expected_mismatch_location),
        "expected locator mismatch refusal at `{expected_mismatch_location}`, got:\n{mismatch_report}"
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
    let pe_offset = 0x40;
    bytes[pe_offset..pe_offset + 4].copy_from_slice(b"PE\0\0");
    put_u16(&mut bytes, pe_offset + 4, 0x8664); // Machine: AMD64
    put_u16(&mut bytes, pe_offset + 6, 2); // NumberOfSections (.text, .rdata)
    put_u16(&mut bytes, pe_offset + 20, 0xF0); // SizeOfOptionalHeader (PE32+)
    put_u16(&mut bytes, pe_offset + 22, 0x2022); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE | DLL

    // Optional header (PE32+) at 0x58
    let optional_offset = pe_offset + 24;
    put_u16(&mut bytes, optional_offset, 0x20B); // Magic: PE32+
    put_u32(&mut bytes, optional_offset + 4, 0x200); // SizeOfCode
    put_u32(&mut bytes, optional_offset + 8, 0x200); // SizeOfInitializedData
    put_u32(&mut bytes, optional_offset + 16, 0); // AddressOfEntryPoint (none needed for data/leaf DLL)
    put_u32(&mut bytes, optional_offset + 20, 0x1000); // BaseOfCode
    put_u64(&mut bytes, optional_offset + 24, 0x1_8000_0000); // ImageBase
    put_u32(&mut bytes, optional_offset + 32, 0x1000); // SectionAlignment
    put_u32(&mut bytes, optional_offset + 36, 0x200); // FileAlignment
    put_u16(&mut bytes, optional_offset + 40, 6); // MajorOperatingSystemVersion
    put_u16(&mut bytes, optional_offset + 48, 6); // MajorSubsystemVersion
    put_u32(&mut bytes, optional_offset + 56, 0x3000); // SizeOfImage
    put_u32(&mut bytes, optional_offset + 60, 0x200); // SizeOfHeaders
    put_u16(&mut bytes, optional_offset + 68, 3); // Subsystem: WINDOWS_CUI
    put_u16(&mut bytes, optional_offset + 70, 0x0160); // HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT
    put_u64(&mut bytes, optional_offset + 72, 0x10_0000); // SizeOfStackReserve
    put_u64(&mut bytes, optional_offset + 80, 0x1000); // SizeOfStackCommit
    put_u64(&mut bytes, optional_offset + 88, 0x10_0000); // SizeOfHeapReserve
    put_u64(&mut bytes, optional_offset + 96, 0x1000); // SizeOfHeapCommit
    put_u32(&mut bytes, optional_offset + 108, 16); // NumberOfRvaAndSizes
    // DataDirectory[0]: Export Table at RVA 0x2000, size 0x4F
    put_u32(&mut bytes, optional_offset + 112, 0x2000);
    put_u32(&mut bytes, optional_offset + 116, 0x4F);

    // Section headers at 0x148 (2 * 40 bytes = 80 bytes -> ends at 0x198 <= 0x200)
    let text_section = optional_offset + 0xF0;
    bytes[text_section..text_section + 5].copy_from_slice(b".text");
    put_u32(&mut bytes, text_section + 8, 12); // VirtualSize
    put_u32(&mut bytes, text_section + 12, 0x1000); // VirtualAddress
    put_u32(&mut bytes, text_section + 16, 0x200); // SizeOfRawData
    put_u32(&mut bytes, text_section + 20, 0x200); // PointerToRawData
    put_u32(&mut bytes, text_section + 36, 0x6000_0020); // CODE | EXECUTE | READ

    let rdata_section = text_section + 40;
    bytes[rdata_section..rdata_section + 6].copy_from_slice(b".rdata");
    put_u32(&mut bytes, rdata_section + 8, 0x4F); // VirtualSize
    put_u32(&mut bytes, rdata_section + 12, 0x2000); // VirtualAddress
    put_u32(&mut bytes, rdata_section + 16, 0x200); // SizeOfRawData
    put_u32(&mut bytes, rdata_section + 20, 0x400); // PointerToRawData
    put_u32(&mut bytes, rdata_section + 36, 0x4000_0040); // INITIALIZED_DATA | READ

    // .text at 0x200 (RVA 0x1000)
    let machine_code: [u8; 12] = [
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax, [rsp + 8]
        0x49, 0x29, 0xc2, // sub r10, rax
        0x4c, 0x89, 0xd0, // mov rax, r10
        0xc3, // ret
    ];
    bytes[0x200..0x200 + machine_code.len()].copy_from_slice(&machine_code);

    // .rdata at 0x400 (RVA 0x2000): IMAGE_EXPORT_DIRECTORY (40 bytes)
    let export_offset = 0x400;
    put_u32(&mut bytes, export_offset + 12, 0x2032); // Name RVA ("custom_sub.dll")
    put_u32(&mut bytes, export_offset + 16, 1); // Base ordinal
    put_u32(&mut bytes, export_offset + 20, 1); // NumberOfFunctions
    put_u32(&mut bytes, export_offset + 24, 1); // NumberOfNames
    put_u32(&mut bytes, export_offset + 28, 0x2028); // AddressOfFunctions
    put_u32(&mut bytes, export_offset + 32, 0x202C); // AddressOfNames
    put_u32(&mut bytes, export_offset + 36, 0x2030); // AddressOfNameOrdinals
    put_u32(&mut bytes, export_offset + 0x28, 0x1000); // EAT[0] -> sub_r10_stack
    put_u32(&mut bytes, export_offset + 0x2C, 0x2041); // ENT[0] -> "sub_r10_stack"
    put_u16(&mut bytes, export_offset + 0x30, 0); // EOT[0] -> ordinal index 0
    bytes[export_offset + 0x32..export_offset + 0x41].copy_from_slice(b"custom_sub.dll\0");
    bytes[export_offset + 0x41..export_offset + 0x4F].copy_from_slice(b"sub_r10_stack\0");
    bytes
}

#[test]
fn independently_authored_windows_x86_64_r10_stack_policy_executes_and_duplicate_r10_rejects() {
    let build_manifest = r#"use main.omg as app;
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
    let valid_source = r10_stack_policy_program(&r10_stack_plan_body(
        "|abi|::ValueLocation::Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 8, alignment: 8 }",
    ));
    let valid_directory = project::stage(
        "authored-r10-stack-win-valid",
        &[("main.omg", &valid_source), ("build.omg", build_manifest)],
    );
    let build_directory = valid_directory.path().join("out");
    assert_omega_with_library_succeeds(
        valid_directory.path(),
        &[
            "build",
            "--target",
            "windows_x86_64",
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        fs::write(
            build_directory.join("custom_sub.dll"),
            minimal_windows_x64_r10_stack_dll(),
        )
        .unwrap();
        let execution = Command::new(build_directory.join("r10_stack_win_probe.exe"))
            .current_dir(&build_directory)
            .output()
            .unwrap();
        assert!(
            execution.status.success(),
            "native windows_x86_64 r10 + stack execution (37 - 5 == 32) failed: {execution:?}\n{}",
            String::from_utf8_lossy(&execution.stderr)
        );
    }

    // 2. Assigning both live arguments to r10 must reject on windows_x86_64 too.
    let duplicate_source = r10_stack_policy_program(&r10_stack_plan_body(
        "|abi|::ValueLocation::Register { register: |abi|::MachineRegister::X86R10, value_byte_offset: 0, byte_size: 8 }",
    ));
    let duplicate_directory = project::stage(
        "authored-r10-stack-win-duplicate",
        &[
            ("main.omg", &duplicate_source),
            ("build.omg", build_manifest),
        ],
    );
    let (_, refusal) = assert_omega_with_library_fails(
        duplicate_directory.path(),
        &["build", "--target", "windows_x86_64", "build.omg"],
        "assigning both live arguments to r10 must reject on windows_x86_64",
    );
    assert!(
        refusal.contains("reuses a register occupied by another parameter"),
        "expected duplicate r10 rejection, got:\n{refusal}"
    );
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn closed_callback_registrar_executes_natively_across_package_boundary_and_rejects_substitution() {
    let scratch_directory = TemporaryDirectory::create("closed-callback-registrar", false).unwrap();
    let library_root = project::library_root_directory();
    let target_name = target::TargetProfile::host().target_name();

    // Compile a real native C registrar that invokes the callback pointer with `seed`
    // and adds 5 to its return value.
    let c_source_path = scratch_directory.path().join("registrar.c");
    fs::write(
        &c_source_path,
        r#"#include <stdint.h>
typedef uint32_t (*timer_callback)(uint32_t);
uint32_t register_timer(timer_callback handler, uint32_t seed) {
    return handler(seed) + 5u;
}
"#,
    )
    .unwrap();
    let (native_library, locator) = if cfg!(target_os = "macos") {
        let dylib_path = scratch_directory.path().join("libtimer_registrar.dylib");
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-dynamiclib",
            ])
            .arg(&c_source_path)
            .arg("-o")
            .arg(&dylib_path)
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
            dylib_path.display()
        );
        (dylib_path, locator)
    } else {
        let shared_object_path = scratch_directory.path().join("libtimer_registrar.so");
        let version_map_path = scratch_directory.path().join("registrar.map");
        fs::write(
            &version_map_path,
            "TIMER_1 { global: register_timer; local: *; };\n",
        )
        .unwrap();
        let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
            ])
            .arg(format!(
                "-Wl,--version-script={}",
                version_map_path.display()
            ))
            .arg(&c_source_path)
            .arg("-o")
            .arg(&shared_object_path)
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
            shared_object_path.display()
        );
        (shared_object_path, locator)
    };
    let _ = &native_library;

    project::write(
        scratch_directory.path(),
        &[
            (
                "timer_pkg/main.omg",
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
            ),
            (
                "timer_pkg/build.omg",
                &format!(
                    r#"use main.omg as api;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Package {{ name: "timer_pkg" }};
    Build::bind_native::<|api|::Registrar::register<|api|::TimerHandler::call>>(plan, {target_name},
        {locator});
}}
"#
                ),
            ),
            (
                "app/main.omg",
                r#"use {timer}/main.omg as timer;
public machine main()
reaches none invokes |timer|::Registrar crashes? Trap {
    let observed: u32 = |timer|::invoke_timer(20);
    transition observed == 42 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
            ),
            (
                "app/build.omg",
                &application_manifest_with_dependencies(
                    "timer_app",
                    target_name,
                    &[("../timer_pkg", "timer")],
                ),
            ),
        ],
    );
    let consumer_directory = scratch_directory.path().join("app");
    let run_isolated_omega = |working_directory: &std::path::Path, arguments: &[&str]| {
        project::omega_command(working_directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .args(arguments)
            .output()
            .unwrap()
    };

    // 1. Native build and execution across the package boundary.
    let build_directory = scratch_directory.path().join("out");
    let built = run_isolated_omega(
        &consumer_directory,
        &[
            "build",
            "--target",
            target_name,
            "--build-dir",
            build_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    project::assert_output_succeeds(&built, "native build failed");
    project::assert_executable_exit(
        &build_directory.join("timer_app"),
        0,
        "native callback execution",
    );

    // 2. Native registration grants no portable execution authority.
    let psi_path = scratch_directory.path().join("program.psi");
    let emitted = run_isolated_omega(
        &consumer_directory,
        &[
            "--target",
            target_name,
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
        consumer_directory.join("main.omg"),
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
    let refused = run_isolated_omega(
        &consumer_directory,
        &[
            "build",
            "--target",
            target_name,
            "--build-dir",
            scratch_directory.path().join("refused").to_str().unwrap(),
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
    let target_name = target::TargetProfile::LinuxX64.target_name();

    // 1. Retired `via ForeignBinding::CompilerIntrinsic` syntax is rejected.
    let via_case = project::stage(
        "forged-via-compiler-intrinsic",
        &[
            (
                "main.omg",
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
            ),
            (
                "build.omg",
                r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "forged_via" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::FakeIntrinsic, |app|::FakeProvider>(plan, linux_x86_64);
}
"#,
            ),
        ],
    );
    assert_omega_with_library_fails(
        via_case.path(),
        &["--check", "--target", target_name, "build.omg"],
        "retired `via ForeignBinding::CompilerIntrinsic` must be refused",
    );

    // 2. Copying a sealed core intrinsic name and bodyless signature in an ordinary
    //    package grants no compiler backing (neither ProcessExitPrimitive nor
    //    UefiOsHandoffTermination).
    let copy_case = project::stage(
        "forged-copied-intrinsic-name",
        &[
            (
                "main.omg",
                "public machine ProcessExitPrimitive(code: i32) reaches none;\npublic machine main() {\n    ProcessExitPrimitive(0);\n}\n",
            ),
            (
                "build.omg",
                &application_manifest_with_dependencies("forged_copy", "linux_x86_64", &[]),
            ),
        ],
    );
    let output = run_omega_with_library(
        copy_case.path(),
        &["--check", "--target", target_name, "build.omg"],
    );
    assert!(
        !output.status.success(),
        "copying a sealed intrinsic name in an ordinary package must not grant compiler backing"
    );
}
