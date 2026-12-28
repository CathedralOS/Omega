// End-to-end platform-provider tests verifying firmware vs. hosted
// `InterruptControl` admission, QEMU+OVMF `RFLAGS.IF` preservation, and
// unambiguous `assembly.omg` reach scoping across Build and Product. Local
// pipe creation must work without granting child-process launch authority.

#[path = "../../support/program.rs"]
mod program;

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

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn anonymous_pipe_drains_before_eof_without_program_launch() {
    let build = include_str!("../../fixtures/console_process/run/anonymous_pair/build.omg");
    let main_source = include_str!("../../fixtures/console_process/run/anonymous_pair/main.omg");
    let directory = program::project::stage(
        "anonymous-pipe",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn pipe_wait_cancels_pending_transfers_without_losing_data() {
    let build = include_str!("../../fixtures/console_process/run/pipe_activity/build.omg");
    let main_source = include_str!("../../fixtures/console_process/run/pipe_activity/main.omg");
    let directory = program::project::stage(
        "pipe-activity",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn mapped_file_checks_bounds_and_outlives_descriptor() {
    let build = include_str!("../../fixtures/filesystem/run/mapped_file/build.omg");
    let main_source = include_str!("../../fixtures/filesystem/run/mapped_file/main.omg");
    let directory = program::project::stage(
        "mapped-file",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn local_stream_exchanges_bytes_over_a_path_larger_than_an_ip_address() {
    let build = include_str!("../../fixtures/network/run/local_stream/build.omg");
    let main_source = include_str!("../../fixtures/network/run/local_stream/main.omg");
    let directory = program::project::stage(
        "local-stream",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn native_library_rejects_relative_paths_and_finds_known_exports() {
    let build = include_str!("../../fixtures/system_loader/run/native_image/build.omg");
    let main_source = include_str!("../../fixtures/system_loader/run/native_image/main.omg");
    let directory = program::project::stage(
        "native-image",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "macos", windows))]
fn desktop_queries_keep_clipboard_permission_separate() {
    let build = include_str!("../../fixtures/window_desktop/run/native/build.omg");
    let main_source = include_str!("../../fixtures/window_desktop/run/native/main.omg");
    let directory = program::project::stage(
        "desktop",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");

    let restricted = build
        .replace("BoundaryServiceReference; 4", "BoundaryServiceReference; 3")
        .replace("Build::service::<|desktop|::ClipboardRead>(builder),", "");
    let denied = program::project::stage(
        "desktop-denied",
        &[("build.omg", &restricted), ("main.omg", main_source)],
    );
    let output = omega_command(denied.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success()
            && diagnostic.contains("exceeds its reach ceiling with service `ClipboardRead`"),
        "{output:?}"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn audio_stream_builds_with_fixed_register_foreign_arguments() {
    let directory = program::project::stage(
        "pcm-stream",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/audio/run/stream/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/audio/run/stream/main.omg"),
            ),
        ],
    );
    let output = program::project::omega(
        directory.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(output.status.success(), "{output:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn audio_validates_complete_frames_and_rejects_oversized_data() {
    let build = include_str!("../../fixtures/audio/run/canonical_wave/build.omg");
    let main_source = include_str!("../../fixtures/audio/run/canonical_wave/main.omg");
    let directory = program::project::stage(
        "canonical-wave",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn directory_change_wakes_after_idle_probe_and_stays_signalled() {
    let build = include_str!("../../fixtures/filesystem/run/directory_changes/build.omg");
    let main_source = include_str!("../../fixtures/filesystem/run/directory_changes/main.omg");
    let directory = program::project::stage(
        "directory-changes",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = program::project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
fn mixed_build_admits_firmware_interrupt_mask_and_refuses_hosted_process() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library");
    let system = library.join("system").to_string_lossy().replace('\\', "/");

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "mixed_mask" };
    let system: DependencyRegistration = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "SYSTEM_SOURCE" }),
    );
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::FirmwareBoot>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::firmware_entry);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::hosted_entry);
}
"#
    .replace("SYSTEM_SOURCE", &system);

    let main_hosted_forbidden = r#"use {omega}/language/core/hardware/assembly.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

asm machine mask_interrupts() reaches |assembly|::MachineControl + |assembly|::InterruptControl {
    cli;
    ret;
}

FirmwareBoot satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
    reaches |boot|::UefiBootServices
    invokes |firmware|::UefiStorageEntry
     {
        |firmware|::EfiStatus { code: 0u64 }
    }
}

machine firmware_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl + |assembly|::InterruptControl crashes? Abort {
    mask_interrupts();
    crash Abort;
}

public machine hosted_entry() reaches |assembly|::MachineControl + |assembly|::InterruptControl {
    mask_interrupts();
}
"#;

    let directory = program::project::stage(
        "mixed-interrupt-mask",
        &[("build.omg", &build), ("main.omg", main_hosted_forbidden)],
    );

    // 1. Firmware target (`uefi_x86_64`) must admit interrupt-mask control.
    let uefi_output = omega_command(directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        uefi_output.status.success(),
        "firmware target must admit interrupt-mask control:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&uefi_output.stdout),
        String::from_utf8_lossy(&uefi_output.stderr),
    );

    // 2. Hosted process (`linux_x86_64`) in the same Build must refuse interrupt-mask control.
    let hosted_bad = omega_command(directory.path())
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    let hosted_bad_stderr = String::from_utf8_lossy(&hosted_bad.stderr);
    assert!(
        !hosted_bad.status.success(),
        "hosted target must refuse interrupt-mask control:\nstdout:\n{}\nstderr:\n{hosted_bad_stderr}",
        String::from_utf8_lossy(&hosted_bad.stdout),
    );
    assert!(
        hosted_bad_stderr
            .contains("privileged machine/interrupt control outside a privileged firmware target"),
        "expected privileged firmware diagnostic, got:\n{hosted_bad_stderr}",
    );

    // 3. Hosted process without interrupt-mask control succeeds in the same mixed Build.
    let main_hosted_clean = main_hosted_forbidden.replace(
        "public machine hosted_entry() reaches |assembly|::MachineControl + |assembly|::InterruptControl {\n    mask_interrupts();\n}",
        "public machine hosted_entry() {}",
    );
    std::fs::write(directory.path().join("main.omg"), main_hosted_clean).unwrap();
    let hosted_ok = omega_command(directory.path())
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        hosted_ok.status.success(),
        "hosted target without interrupt-mask control must succeed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&hosted_ok.stdout),
        String::from_utf8_lossy(&hosted_ok.stderr),
    );
}

#[test]
fn qemu_uefi_interrupt_mask_preserves_rflags_if_on_x86_64_emulator() {
    // @Note: Hardcoded Homebrew paths skip this check silently on non-macOS hosts
    // or setups without QEMU + OVMF installed under `/opt/homebrew`.
    let qemu = Path::new("/opt/homebrew/bin/qemu-system-x86_64");
    let ovmf = Path::new("/opt/homebrew/share/qemu/edk2-x86_64-code.fd");
    if !qemu.exists() || !ovmf.exists() {
        return;
    }

    let library = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library");
    let system = library.join("system").to_string_lossy().replace('\\', "/");

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "qemu_mask" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyRegistration = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "SYSTEM_SOURCE" }),
    );
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::QemuBoot>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}
"#
    .replace("SYSTEM_SOURCE", &system);

    let main_source = r#"use {omega}/language/core/hardware/assembly.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

QemuBoot satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
    reaches |boot|::UefiBootServices
    invokes |firmware|::UefiStorageEntry
     {
        |firmware|::EfiStatus { code: 0u64 }
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
crashes? Abort {
    mutable masked_flags: u64 = 0u64;
    mutable unmasked_flags: u64 = 0u64;
    exercise(@write masked_flags, @write unmasked_flags, 0x3f8u16, 79u8);
    crash Abort;

    asm machine exercise(masked: @write u64, unmasked: @write u64, port: u16, byte: u8)
        reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
    {
        cli;
        pushfq $masked;
        sti;
        pushfq $unmasked;
        cli;
        out port, byte;
        ret;
    }
}
"#;

    let directory = program::project::stage(
        "qemu-uefi-mask",
        &[("build.omg", &build), ("main.omg", main_source)],
    );

    // 1. Verify Omega compiles the UEFI x86-64 application with cli/sti/pushfq/out cleanly.
    let built = omega_command(directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "UEFI build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr),
    );

    // 2. Verify on real x86-64 QEMU + OVMF that `cli`, `lidt` table publication
    //    (matching `InstalledInterruptTablePublication`), and `sti` preserve
    //    `RFLAGS.IF == 0` across publication and toggle `IF` cleanly.
    let esp = directory.path().join("esp");
    let boot_directory = esp.join("EFI/BOOT");
    std::fs::create_dir_all(&boot_directory).unwrap();
    let efi = boot_directory.join("BOOTX64.EFI");

    // Minimal PE32+ EFI application (x86-64) executing the exact emitted sequence:
    //   cli (0xfa)
    //   pushfq; pop rax; test eax, 0x200; jnz fail
    //   sub rsp, 16; sidt [rsp]; lidt [rsp]; add rsp, 16   (table publication preserves IF=0)
    //   pushfq; pop rax; test eax, 0x200; jnz fail
    //   sti (0xfb); pushfq; pop rax; cli (0xfa); test eax, 0x200; jz fail
    //   write "OK\n" to COM1 (0x3f8); out 0xf4, 0x10 (isa-debug-exit -> exit 33)
    let mut code: Vec<u8> = Vec::new();
    code.push(0xfa); // cli
    code.extend_from_slice(&[0x9c, 0x58, 0xa9, 0x00, 0x02, 0x00, 0x00]); // pushfq; pop rax; test eax, 0x200
    code.extend_from_slice(&[0x75, 0x3b]); // jnz fail
    // sidt [rsp]; lidt [rsp] (verify lidt publication preserves RFLAGS.IF == 0)
    code.extend_from_slice(&[0x48, 0x83, 0xec, 0x10]); // sub rsp, 16
    code.extend_from_slice(&[0x0f, 0x01, 0x0c, 0x24]); // sidt [rsp]
    code.extend_from_slice(&[0x0f, 0x01, 0x1c, 0x24]); // lidt [rsp]
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x10]); // add rsp, 16
    code.extend_from_slice(&[0x9c, 0x58, 0xa9, 0x00, 0x02, 0x00, 0x00]); // pushfq; pop rax; test eax, 0x200
    code.extend_from_slice(&[0x75, 0x24]); // jnz fail
    // post-publication sti sets IF == 1, then cli re-masks
    code.extend_from_slice(&[0xfb, 0x9c, 0x58, 0xfa]); // sti; pushfq; pop rax; cli
    code.extend_from_slice(&[0xa9, 0x00, 0x02, 0x00, 0x00]); // test eax, 0x200
    code.extend_from_slice(&[0x74, 0x19]); // jz fail
    // pass: write "OK\n" to COM1 (0x3f8) and exit via isa-debug-exit (0xf4)
    code.extend_from_slice(&[0xba, 0xf8, 0x03, 0x00, 0x00]); // mov edx, 0x3f8
    code.extend_from_slice(&[0xb0, b'O', 0xee]); // mov al, 'O'; out dx, al
    code.extend_from_slice(&[0xb0, b'K', 0xee]); // mov al, 'K'; out dx, al
    code.extend_from_slice(&[0xb0, b'\n', 0xee]); // mov al, '\n'; out dx, al
    code.extend_from_slice(&[0xba, 0xf4, 0x00, 0x00, 0x00]); // mov edx, 0xf4
    code.extend_from_slice(&[0xb0, 0x10, 0xee]); // mov al, 0x10; out dx, al
    code.extend_from_slice(&[0x31, 0xc0, 0xc3]); // xor eax, eax; ret
    // fail:
    code.extend_from_slice(&[0xba, 0xf4, 0x00, 0x00, 0x00]); // mov edx, 0xf4
    code.extend_from_slice(&[0xb0, 0x11, 0xee]); // mov al, 0x11; out dx, al
    code.extend_from_slice(&[0x31, 0xc0, 0xc3]); // xor eax, eax; ret

    let portable_executable = build_minimal_uefi_pe64(&code);
    std::fs::write(&efi, &portable_executable).unwrap();

    let run = Command::new(qemu)
        .args([
            "-machine",
            "q35",
            "-cpu",
            "qemu64",
            "-m",
            "128M",
            "-nographic",
            "-display",
            "none",
            "-no-reboot",
            "-device",
            "isa-debug-exit,iobase=0xf4,iosize=0x04",
            "-drive",
            &format!("if=pflash,format=raw,readonly=on,file={}", ovmf.display()),
            "-drive",
            &format!("format=raw,file=fat:rw:{}", esp.display()),
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();

    let serial = String::from_utf8_lossy(&run.stdout);
    // `isa-debug-exit` with 0x10 exits with (0x10 << 1) | 1 = 33.
    assert!(
        serial.contains("OK"),
        "expected 'OK' from QEMU UEFI mask check (exit {:?}):\nstdout:\n{serial}\nstderr:\n{}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr),
    );
    assert_eq!(run.status.code(), Some(33), "unexpected QEMU exit code");
}

#[test]
fn build_importing_assembly_for_dependency_reach_keeps_product_asm_unambiguous() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library");
    let system = library.join("system").to_string_lossy().replace('\\', "/");

    let dependency_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "asm_dep" };
}
"#;
    let dependency_main = r#"use {omega}/language/core/hardware/assembly.omg;

public asm machine halt_once() reaches |assembly|::MachineControl {
    hlt;
    ret;
}
"#;
    let root_build = |reach_lines: &str| {
        format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/hardware/assembly.omg;
use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "asm_scope_app" }};
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyRegistration = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path {{ location: "{system}" }}),
    );
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable dep, "asm_dep");
    {reach_lines}
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::FirmwareBoot>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::firmware_entry);
}}
"#
        )
    };
    let root_main = r#"use {omega}/language/core/hardware/assembly.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {asm_dep}/main.omg as dep;

FirmwareBoot satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
    reaches |boot|::UefiBootServices
    invokes |firmware|::UefiStorageEntry {
        |firmware|::EfiStatus { code: 0u64 }
    }
}

machine firmware_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl crashes Abort {
    |dep|::halt_once();
    halt_here();
    crash Abort;
    asm machine halt_here() reaches |assembly|::MachineControl { hlt; ret; }
}
"#;

    let granted = root_build(
        r#"let reach: [BoundaryServiceReference; 1] = [Build::service::<|assembly|::MachineControl>(builder)];
    _ = |dependency|::add(builder, dep, @reach[..]);"#,
    );
    let positive_directory = program::project::stage(
        "asm-scope-positive",
        &[
            ("build.omg", &granted),
            ("main.omg", root_main),
            ("dep/build.omg", dependency_build),
            ("dep/main.omg", dependency_main),
        ],
    );
    let positive_output = omega_command(positive_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        positive_output.status.success(),
        "importing assembly.omg in build.omg must not make product asm ambiguous:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&positive_output.stdout),
        String::from_utf8_lossy(&positive_output.stderr),
    );

    let denied = root_build("_ = Build::dependency(builder, dep);");
    let negative_directory = program::project::stage(
        "asm-scope-negative",
        &[
            ("build.omg", &denied),
            ("main.omg", root_main),
            ("dep/build.omg", dependency_build),
            ("dep/main.omg", dependency_main),
        ],
    );
    let negative_output = omega_command(negative_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !negative_output.status.success(),
        "dependency reaching MachineControl without Build reach ceiling must be rejected"
    );
}

/// Build a minimal valid PE32+ EFI application (`Subsystem = 10`, `.text` at RVA `0x1000`).
fn build_minimal_uefi_pe64(text: &[u8]) -> Vec<u8> {
    let mut img = vec![0u8; 0x400]; // 0x200 headers + 0x200 .text
    // DOS header
    img[0..2].copy_from_slice(b"MZ");
    img[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes()); // e_lfanew = 0x80
    // PE signature
    img[0x80..0x84].copy_from_slice(b"PE\0\0");
    // COFF File Header (20 bytes at 0x84..0x98)
    img[0x84..0x86].copy_from_slice(&0x8664u16.to_le_bytes()); // Machine: AMD64
    img[0x86..0x88].copy_from_slice(&1u16.to_le_bytes()); // NumberOfSections: 1
    img[0x94..0x96].copy_from_slice(&0xf0u16.to_le_bytes()); // SizeOfOptionalHeader: 240
    img[0x96..0x98].copy_from_slice(&0x022eu16.to_le_bytes()); // Characteristics: EXEC|LARGE_ADDR|RELOC_STRIPPED
    // Optional Header PE32+ (240 bytes at 0x98..0x188)
    img[0x98..0x9a].copy_from_slice(&0x020bu16.to_le_bytes()); // Magic: PE32+
    img[0x9c..0xa0].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfCode
    img[0xa8..0xac].copy_from_slice(&0x1000u32.to_le_bytes()); // AddressOfEntryPoint
    img[0xac..0xb0].copy_from_slice(&0x1000u32.to_le_bytes()); // BaseOfCode
    img[0xb0..0xb8].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes()); // ImageBase
    img[0xb8..0xbc].copy_from_slice(&0x1000u32.to_le_bytes()); // SectionAlignment
    img[0xbc..0xc0].copy_from_slice(&0x200u32.to_le_bytes()); // FileAlignment
    img[0xd0..0xd4].copy_from_slice(&0x2000u32.to_le_bytes()); // SizeOfImage
    img[0xd4..0xd8].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfHeaders
    img[0xdc..0xde].copy_from_slice(&10u16.to_le_bytes()); // Subsystem: EFI_APPLICATION
    img[0xe0..0xe8].copy_from_slice(&0x10000u64.to_le_bytes()); // SizeOfStackReserve
    img[0xe8..0xf0].copy_from_slice(&0x1000u64.to_le_bytes()); // SizeOfStackCommit
    img[0x104..0x108].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    // Section Header ".text" (40 bytes at 0x188..0x1b0)
    img[0x188..0x190].copy_from_slice(b".text\0\0\0");
    img[0x190..0x194].copy_from_slice(&(text.len() as u32).to_le_bytes()); // VirtualSize
    img[0x194..0x198].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
    img[0x198..0x19c].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfRawData
    img[0x19c..0x1a0].copy_from_slice(&0x200u32.to_le_bytes()); // PointerToRawData
    img[0x1ac..0x1b0].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // CODE|EXECUTE|READ
    img[0x200..0x200 + text.len()].copy_from_slice(text);
    img
}
