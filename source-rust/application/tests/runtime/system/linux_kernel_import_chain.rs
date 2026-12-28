// Integration tests verifying Linux syscall and `libc.so.6` import result
// chains into `ProcessExit`, plus pre-entry refusal (exit 200) for unavailable
// or cross-host kernel adapters.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use std::fmt::Write;

struct LinuxSyscallOperation {
    method_name: &'static str,
    parameters: &'static str,
    return_type: &'static str,
    arguments: &'static str,
    x86_64_number: u32,
    arm64_number: u32,
}

fn matching_linux_host(target_name: &str) -> bool {
    (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target_name == "linux_x86_64")
        || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target_name == "linux_arm64")
}

fn build_linux_syscall_fixture(
    product_name: &str,
    boundary_trait_name: &str,
    provider_suffix: &str,
    operations: &[LinuxSyscallOperation],
    include_foreign_math: bool,
    entry_machine_source: &str,
) -> (String, String) {
    let mut build_source = format!(
        "use main.omg as app;\n\
         use {{omega}}/build/dependency.omg;\n\
         use {{omega}}/language/core/process/external_binding.omg as native;\n\
         use {{omega}}/language/core/process/process_exit.omg;\n\n\
         machine build(builder: @mutable BuildPlan) {{\n\
         \x20   builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
         \x20   let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});\n\
         \x20   let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];\n\
         \x20   _ = |dependency|::add(builder, system, @allowed[..]);\n\
         \x20   Build::select_provider::<|app|::{boundary_trait_name}, |app|::LinuxX86{provider_suffix}>(builder, linux_x86_64);\n\
         \x20   Build::select_provider::<|app|::{boundary_trait_name}, |app|::LinuxArm64{provider_suffix}>(builder, linux_arm64);\n\
         \x20   Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);\n\
         \x20   Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);\n"
    );
    for operation in operations {
        for (trait_prefix, target_name, syscall_number) in [
            ("LinuxX86Syscalls", "linux_x86_64", operation.x86_64_number),
            ("LinuxArm64Syscalls", "linux_arm64", operation.arm64_number),
        ] {
            writeln!(
                build_source,
                "    Build::bind_native::<|app|::{trait_prefix}::{}>(builder, {target_name}, |native|::ForeignBinding::Syscall {{ number: {syscall_number} }});",
                operation.method_name
            )
            .unwrap();
        }
    }
    if include_foreign_math {
        for (target_name, glibc_version) in [
            ("linux_x86_64", "GLIBC_2.2.5"),
            ("linux_arm64", "GLIBC_2.17"),
        ] {
            writeln!(
                build_source,
                "    Build::bind_native::<|app|::ForeignMath::absolute>(builder, {target_name}, |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{ object: \"libc.so.6\", symbol: \"abs\", version: \"{glibc_version}\" }} }});"
            )
            .unwrap();
        }
    }
    build_source.push_str("}\n");

    let mut main_source = String::from(
        "use {omega}/language/core/process/process_exit.omg;\n\
         use {system}/calling/calling.omg as abi;\n\
         use {system}/calling/platforms/posix/byte_view_calling.omg as syscall_abi;\n\n",
    );
    for trait_header in [
        format!("public boundary trait {boundary_trait_name}"),
        "boundary trait LinuxX86Syscalls: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling>"
            .to_owned(),
        "boundary trait LinuxArm64Syscalls: |abi|::Calling<|syscall_abi|::LinuxArm64ByteViewCalling>"
            .to_owned(),
    ] {
        writeln!(main_source, "{trait_header} {{").unwrap();
        for operation in operations {
            writeln!(
                main_source,
                "    machine {}({}) -> {} reaches {boundary_trait_name};",
                operation.method_name, operation.parameters, operation.return_type
            )
            .unwrap();
        }
        main_source.push_str("}\n\n");
    }
    for (provider_prefix, syscalls_trait) in [
        ("LinuxX86", "LinuxX86Syscalls"),
        ("LinuxArm64", "LinuxArm64Syscalls"),
    ] {
        writeln!(
            main_source,
            "{provider_prefix}{provider_suffix} satisfies {boundary_trait_name} {{"
        )
        .unwrap();
        for operation in operations {
            writeln!(
                main_source,
                "    machine {}({}) -> {} reaches {boundary_trait_name} {{ {syscalls_trait}::{}({}) }}",
                operation.method_name,
                operation.parameters,
                operation.return_type,
                operation.method_name,
                operation.arguments,
            )
            .unwrap();
        }
        main_source.push_str("}\n\n");
    }
    if include_foreign_math {
        main_source.push_str(
            "public boundary trait ForeignMath {\n\
             \x20   machine absolute(value: i32) -> i32\n\
             \x20   reaches ForeignMath\n\
             \x20   requires value > -2147483648;\n\
             }\n\n",
        );
    }
    main_source.push_str(entry_machine_source);
    (build_source, main_source)
}

#[test]
fn linux_kernel_import_result_chain_propagates_to_next_operation_and_process_exit() {
    let (build_source, main_source) = build_linux_syscall_fixture(
        "linux_kernel_import_chain",
        "KernelWrite",
        "Write",
        &[LinuxSyscallOperation {
            method_name: "write_bytes",
            parameters: "descriptor: i32, bytes: @[u8]",
            return_type: "i64",
            arguments: "descriptor, bytes",
            x86_64_number: 1,
            arm64_number: 64,
        }],
        true,
        r#"public machine entry_start()
reaches KernelWrite + ForeignMath + |process_exit|::ProcessExit
{
    let first: [u8; 2] = [111u8, 107u8];
    let written: i64 = KernelWrite::write_bytes(1i32, @first[..]);
    transition written > 0i64 && written <= 10i64 {
        true -> propagate(written as i32),
        false -> fail()
    }
    machine propagate(count: i32)
    requires count > 0i32 && count <= 10i32
    {
        let negated: i32 = 0i32 - count;
        let magnitude: i32 = ForeignMath::absolute(negated);
        let tail: [u8; 1] = [33u8];
        let second: i64 = KernelWrite::write_bytes(1i32, @tail[..]);
        transition magnitude == count && second == 1i64 {
            true -> done(68i32 + magnitude),
            false -> fail()
        }
    }
    machine done(code: i32) { |process_exit|::ProcessExit::exit_process(code); }
    machine fail() { |process_exit|::ProcessExit::exit_process(71i32); }
}
"#,
    );

    let scratch_directory = project::stage(
        "linux-kernel-import-chain",
        &[("build.omg", &build_source), ("main.omg", &main_source)],
    );
    for &target_name in build_manifest::LINUX_PAIR_TARGETS {
        let psi_output = project::observe(
            scratch_directory.path(),
            &["run", "--target", target_name, "build.omg"],
        );
        let psi_stderr = String::from_utf8_lossy(&psi_output.stderr);
        assert_eq!(
            psi_output.status.code(),
            Some(70),
            "{target_name}: {psi_stderr}"
        );
        assert_eq!(psi_output.stdout, b"ok!", "{target_name}: {psi_stderr}");

        if matching_linux_host(target_name) {
            let native_output = project::observe(
                scratch_directory.path(),
                &["build", "--target", target_name, "build.omg"],
            );
            let native_stderr = String::from_utf8_lossy(&native_output.stderr);
            assert_eq!(
                native_output.status.code(),
                Some(70),
                "{target_name} native: {native_stderr}"
            );
            assert_eq!(
                native_output.stdout, b"ok!",
                "{target_name} native: {native_stderr}"
            );
        }
    }
}

#[test]
fn unavailable_linux_syscall_adapter_refuses_before_issuing_any_operation() {
    let (build_source, main_source) = build_linux_syscall_fixture(
        "unavailable_linux_syscall",
        "KernelChain",
        "Chain",
        &[
            LinuxSyscallOperation {
                method_name: "write_bytes",
                parameters: "descriptor: i32, bytes: @[u8]",
                return_type: "i64",
                arguments: "descriptor, bytes",
                x86_64_number: 1,
                arm64_number: 64,
            },
            LinuxSyscallOperation {
                method_name: "unavailable",
                parameters: "",
                return_type: "i32",
                arguments: "",
                x86_64_number: 999999,
                arm64_number: 999999,
            },
        ],
        false,
        r#"public machine entry_start()
reaches KernelChain + |process_exit|::ProcessExit
{
    let marker: [u8; 6] = [77u8, 65u8, 82u8, 75u8, 69u8, 82u8];
    let ignored: i64 = KernelChain::write_bytes(1i32, @marker[..]);
    let value: i32 = KernelChain::unavailable();
    transition value > 0i32 && ignored > 0i64 {
        true -> done(),
        false -> fail()
    }
    machine done() { |process_exit|::ProcessExit::exit_process(70i32); }
    machine fail() { |process_exit|::ProcessExit::exit_process(71i32); }
}
"#,
    );

    let scratch_directory = project::stage(
        "unavailable-linux-syscall",
        &[("build.omg", &build_source), ("main.omg", &main_source)],
    );
    for &target_name in build_manifest::LINUX_PAIR_TARGETS {
        let psi_output = project::observe(
            scratch_directory.path(),
            &["run", "--target", target_name, "build.omg"],
        );
        let psi_stderr = String::from_utf8_lossy(&psi_output.stderr);
        assert_eq!(
            psi_output.status.code(),
            Some(200),
            "{target_name}: {psi_stderr}"
        );
        assert!(
            psi_output.stdout.is_empty(),
            "{target_name}: earlier write must not run before unavailable adapter refusal; got {:?}",
            String::from_utf8_lossy(&psi_output.stdout)
        );
        assert!(
            psi_stderr.contains("runtime-host-import-bindings"),
            "{target_name}: {psi_stderr}"
        );
    }
}

#[test]
fn linux_process_identity_chain_runs_on_matching_linux_and_refuses_before_effects_elsewhere() {
    let (build_source, main_source) = build_linux_syscall_fixture(
        "linux_process_identity_chain",
        "ProcessProbe",
        "Probe",
        &[
            LinuxSyscallOperation {
                method_name: "process_id",
                parameters: "",
                return_type: "i32",
                arguments: "",
                x86_64_number: 39,
                arm64_number: 172,
            },
            LinuxSyscallOperation {
                method_name: "group_id",
                parameters: "process: i32",
                return_type: "i32",
                arguments: "process",
                x86_64_number: 121,
                arm64_number: 155,
            },
        ],
        true,
        r#"public machine entry_start()
reaches ProcessProbe + ForeignMath + |process_exit|::ProcessExit
{
    let process: i32 = ProcessProbe::process_id();
    transition process > 0i32 {
        true -> inspect(process),
        false -> bad()
    }
    machine inspect(process: i32)
    requires process > 0i32
    {
        let copied: i32 = ForeignMath::absolute(process);
        let selected_group: i32 = ProcessProbe::group_id(copied);
        let current_group: i32 = ProcessProbe::group_id(0i32);
        transition copied == process && selected_group > 0i32 && selected_group == current_group {
            true -> good(),
            false -> bad()
        }
    }
    machine good() { |process_exit|::ProcessExit::exit_process(70i32); }
    machine bad() { |process_exit|::ProcessExit::exit_process(71i32); }
}
"#,
    );

    let scratch_directory = project::stage(
        "linux-process-identity-chain",
        &[("build.omg", &build_source), ("main.omg", &main_source)],
    );
    for &target_name in build_manifest::LINUX_PAIR_TARGETS {
        let psi_output = project::observe(
            scratch_directory.path(),
            &["run", "--target", target_name, "build.omg"],
        );
        let psi_stderr = String::from_utf8_lossy(&psi_output.stderr);
        if matching_linux_host(target_name) {
            assert_eq!(
                psi_output.status.code(),
                Some(70),
                "{target_name}: {psi_stderr}"
            );
            let native_output = project::observe(
                scratch_directory.path(),
                &["build", "--target", target_name, "build.omg"],
            );
            let native_stderr = String::from_utf8_lossy(&native_output.stderr);
            assert_eq!(
                native_output.status.code(),
                Some(70),
                "{target_name} native: {native_stderr}"
            );
        } else {
            assert_eq!(
                psi_output.status.code(),
                Some(200),
                "{target_name}: {psi_stderr}"
            );
            assert!(psi_output.stdout.is_empty(), "{target_name}: {psi_stderr}");
            assert!(
                psi_stderr.contains("runtime-linux-process-identity"),
                "{target_name}: {psi_stderr}"
            );
        }
    }
}
