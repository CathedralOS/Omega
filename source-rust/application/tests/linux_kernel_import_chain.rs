//! Exercise Linux kernel-import result chains through the host adapters and
//! canonical `ProcessExit`.
//!
//! 1. A Linux syscall (`write`) returns a byte count that propagates into a
//!    `libc.so.6` `abs` import, a second Linux syscall (`write`), and
//!    `ProcessExit::exit_process(70)` on both `linux_x86_64` and `linux_arm64`.
//! 2. Its negative twin binds an unavailable Linux syscall adapter and is
//!    refused before any guest operation or output is issued (exit 200).
//! 3. The Linux process-identity chain (`getpid` -> `libc.so.6` `abs` ->
//!    `getpgid` -> `ProcessExit::exit_process(70)`) runs natively and in Psi on
//!    a matching Linux host and is refused before guest effects on any other
//!    host.

#[path = "support/project.rs"]
mod project;

fn matching_linux_host(target: &str) -> bool {
    (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64")
        || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target == "linux_arm64")
}

#[test]
fn linux_kernel_import_result_chain_propagates_to_next_operation_and_process_exit() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/external_binding.omg as native;
use {omega}/language/core/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_kernel_import_chain" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::select_provider::<|app|::KernelWrite, |app|::LinuxX86Write>(builder, linux_x86_64);
    Build::select_provider::<|app|::KernelWrite, |app|::LinuxArm64Write>(builder, linux_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind_native::<|app|::LinuxX86Syscalls::write_bytes>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 1 },
    );
    Build::bind_native::<|app|::LinuxArm64Syscalls::write_bytes>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::Syscall { number: 64 },
    );
    Build::bind_native::<|app|::ForeignMath::absolute>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "abs",
                version: "GLIBC_2.2.5",
            },
        },
    );
    Build::bind_native::<|app|::ForeignMath::absolute>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "abs",
                version: "GLIBC_2.17",
            },
        },
    );
}
"#;

    let main = r#"use {omega}/language/core/process_exit.omg;
use {system}/calling.omg as abi;
use {system}/posix_byte_view_calling.omg as syscall_abi;

public boundary trait KernelWrite {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelWrite
    crashes none;
}

boundary trait LinuxX86Syscalls: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling> {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelWrite
    crashes none;
}

boundary trait LinuxArm64Syscalls: |abi|::Calling<|syscall_abi|::LinuxArm64ByteViewCalling> {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelWrite
    crashes none;
}

LinuxX86Write satisfies KernelWrite {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelWrite
    crashes none {
        LinuxX86Syscalls::write_bytes(descriptor, bytes)
    }
}

LinuxArm64Write satisfies KernelWrite {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelWrite
    crashes none {
        LinuxArm64Syscalls::write_bytes(descriptor, bytes)
    }
}

public boundary trait ForeignMath {
    machine absolute(value: i32) -> i32
    reaches ForeignMath
    requires value > -2147483648
    crashes none;
}

public machine entry_start()
reaches KernelWrite + ForeignMath + |process_exit|::ProcessExit
crashes none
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
    machine done(code: i32) {
        |process_exit|::ProcessExit::exit_process(code);
    }
    machine fail() {
        |process_exit|::ProcessExit::exit_process(71i32);
    }
}
"#;

    let scratch = project::stage(
        "linux-kernel-import-chain",
        &[("build.omg", build), ("main.omg", main)],
    );
    for target in ["linux_x86_64", "linux_arm64"] {
        let psi = project::observe(scratch.path(), &["run", "--target", target, "build.omg"]);
        let stderr = String::from_utf8_lossy(&psi.stderr);
        assert_eq!(psi.status.code(), Some(70), "{target}: {stderr}");
        assert_eq!(psi.stdout, b"ok!", "{target}: {stderr}");

        if matching_linux_host(target) {
            let native =
                project::observe(scratch.path(), &["build", "--target", target, "build.omg"]);
            let native_stderr = String::from_utf8_lossy(&native.stderr);
            assert_eq!(
                native.status.code(),
                Some(70),
                "{target} native: {native_stderr}"
            );
            assert_eq!(native.stdout, b"ok!", "{target} native: {native_stderr}");
        }
    }
}

#[test]
fn unavailable_linux_syscall_adapter_refuses_before_issuing_any_operation() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/external_binding.omg as native;
use {omega}/language/core/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "unavailable_linux_syscall" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::select_provider::<|app|::KernelChain, |app|::LinuxX86Chain>(builder, linux_x86_64);
    Build::select_provider::<|app|::KernelChain, |app|::LinuxArm64Chain>(builder, linux_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind_native::<|app|::LinuxX86Syscalls::write_bytes>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 1 },
    );
    Build::bind_native::<|app|::LinuxArm64Syscalls::write_bytes>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::Syscall { number: 64 },
    );
    Build::bind_native::<|app|::LinuxX86Syscalls::unavailable>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 999999 },
    );
    Build::bind_native::<|app|::LinuxArm64Syscalls::unavailable>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::Syscall { number: 999999 },
    );
}
"#;

    let main = r#"use {omega}/language/core/process_exit.omg;
use {system}/calling.omg as abi;
use {system}/posix_byte_view_calling.omg as syscall_abi;

public boundary trait KernelChain {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelChain
    crashes none;
    machine unavailable() -> i32
    reaches KernelChain
    crashes none;
}

boundary trait LinuxX86Syscalls: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling> {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelChain
    crashes none;
    machine unavailable() -> i32
    reaches KernelChain
    crashes none;
}

boundary trait LinuxArm64Syscalls: |abi|::Calling<|syscall_abi|::LinuxArm64ByteViewCalling> {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelChain
    crashes none;
    machine unavailable() -> i32
    reaches KernelChain
    crashes none;
}

LinuxX86Chain satisfies KernelChain {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelChain
    crashes none {
        LinuxX86Syscalls::write_bytes(descriptor, bytes)
    }
    machine unavailable() -> i32
    reaches KernelChain
    crashes none {
        LinuxX86Syscalls::unavailable()
    }
}

LinuxArm64Chain satisfies KernelChain {
    machine write_bytes(descriptor: i32, bytes: @[u8]) -> i64
    reaches KernelChain
    crashes none {
        LinuxArm64Syscalls::write_bytes(descriptor, bytes)
    }
    machine unavailable() -> i32
    reaches KernelChain
    crashes none {
        LinuxArm64Syscalls::unavailable()
    }
}

public machine entry_start()
reaches KernelChain + |process_exit|::ProcessExit
crashes none
{
    let marker: [u8; 6] = [77u8, 65u8, 82u8, 75u8, 69u8, 82u8];
    let ignored: i64 = KernelChain::write_bytes(1i32, @marker[..]);
    let value: i32 = KernelChain::unavailable();
    transition value > 0i32 && ignored > 0i64 {
        true -> done(),
        false -> fail()
    }
    machine done() {
        |process_exit|::ProcessExit::exit_process(70i32);
    }
    machine fail() {
        |process_exit|::ProcessExit::exit_process(71i32);
    }
}
"#;

    let scratch = project::stage(
        "unavailable-linux-syscall",
        &[("build.omg", build), ("main.omg", main)],
    );
    for target in ["linux_x86_64", "linux_arm64"] {
        let psi = project::observe(scratch.path(), &["run", "--target", target, "build.omg"]);
        let stderr = String::from_utf8_lossy(&psi.stderr);
        assert_eq!(psi.status.code(), Some(200), "{target}: {stderr}");
        assert!(
            psi.stdout.is_empty(),
            "{target}: earlier write must not run before unavailable adapter refusal; got {:?}",
            String::from_utf8_lossy(&psi.stdout)
        );
        assert!(
            stderr.contains("runtime-host-import-bindings"),
            "{target}: {stderr}"
        );
    }
}

#[test]
fn linux_process_identity_chain_runs_on_matching_linux_and_refuses_before_effects_elsewhere() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/external_binding.omg as native;
use {omega}/language/core/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_process_identity_chain" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::select_provider::<|app|::ProcessProbe, |app|::LinuxX86Probe>(builder, linux_x86_64);
    Build::select_provider::<|app|::ProcessProbe, |app|::LinuxArm64Probe>(builder, linux_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind_native::<|app|::LinuxX86Syscalls::process_id>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 39 },
    );
    Build::bind_native::<|app|::LinuxArm64Syscalls::process_id>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::Syscall { number: 172 },
    );
    Build::bind_native::<|app|::LinuxX86Syscalls::group_id>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 121 },
    );
    Build::bind_native::<|app|::LinuxArm64Syscalls::group_id>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::Syscall { number: 155 },
    );
    Build::bind_native::<|app|::ForeignMath::absolute>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "abs",
                version: "GLIBC_2.2.5",
            },
        },
    );
    Build::bind_native::<|app|::ForeignMath::absolute>(
        builder,
        linux_arm64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "abs",
                version: "GLIBC_2.17",
            },
        },
    );
}
"#;

    let main = r#"use {omega}/language/core/process_exit.omg;
use {system}/calling.omg as abi;
use {system}/posix_byte_view_calling.omg as syscall_abi;

public boundary trait ProcessProbe {
    machine process_id() -> i32
    reaches ProcessProbe
    crashes none;
    machine group_id(process: i32) -> i32
    reaches ProcessProbe
    crashes none;
}

boundary trait LinuxX86Syscalls: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling> {
    machine process_id() -> i32
    reaches ProcessProbe
    crashes none;
    machine group_id(process: i32) -> i32
    reaches ProcessProbe
    crashes none;
}

boundary trait LinuxArm64Syscalls: |abi|::Calling<|syscall_abi|::LinuxArm64ByteViewCalling> {
    machine process_id() -> i32
    reaches ProcessProbe
    crashes none;
    machine group_id(process: i32) -> i32
    reaches ProcessProbe
    crashes none;
}

LinuxX86Probe satisfies ProcessProbe {
    machine process_id() -> i32
    reaches ProcessProbe
    crashes none {
        LinuxX86Syscalls::process_id()
    }
    machine group_id(process: i32) -> i32
    reaches ProcessProbe
    crashes none {
        LinuxX86Syscalls::group_id(process)
    }
}

LinuxArm64Probe satisfies ProcessProbe {
    machine process_id() -> i32
    reaches ProcessProbe
    crashes none {
        LinuxArm64Syscalls::process_id()
    }
    machine group_id(process: i32) -> i32
    reaches ProcessProbe
    crashes none {
        LinuxArm64Syscalls::group_id(process)
    }
}

public boundary trait ForeignMath {
    machine absolute(value: i32) -> i32
    reaches ForeignMath
    requires value > -2147483648
    crashes none;
}

public machine entry_start()
reaches ProcessProbe + ForeignMath + |process_exit|::ProcessExit
crashes none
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
    machine good() {
        |process_exit|::ProcessExit::exit_process(70i32);
    }
    machine bad() {
        |process_exit|::ProcessExit::exit_process(71i32);
    }
}
"#;

    let scratch = project::stage(
        "linux-process-identity-chain",
        &[("build.omg", build), ("main.omg", main)],
    );
    for target in ["linux_x86_64", "linux_arm64"] {
        let psi = project::observe(scratch.path(), &["run", "--target", target, "build.omg"]);
        let stderr = String::from_utf8_lossy(&psi.stderr);
        if matching_linux_host(target) {
            assert_eq!(psi.status.code(), Some(70), "{target}: {stderr}");
            let native =
                project::observe(scratch.path(), &["build", "--target", target, "build.omg"]);
            let native_stderr = String::from_utf8_lossy(&native.stderr);
            assert_eq!(
                native.status.code(),
                Some(70),
                "{target} native: {native_stderr}"
            );
        } else {
            assert_eq!(psi.status.code(), Some(200), "{target}: {stderr}");
            assert!(psi.stdout.is_empty(), "{target}: {stderr}");
            assert!(
                stderr.contains("runtime-linux-process-identity"),
                "{target}: {stderr}"
            );
        }
    }
}
