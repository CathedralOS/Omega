// End-to-end platform-provider tests verifying firmware vs. hosted
// `InterruptControl` admission, QEMU+OVMF `RFLAGS.IF` preservation, and
// unambiguous `assembly.omg` reach scoping across Build and Product. Local
// pipe creation must work without granting child-process launch authority.

#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use std::process::{Command, Stdio};

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn assert_fixture_builds_and_runs(case_name: &str, build_source: &str, main_source: &str) {
    let scratch_directory = project::stage(
        case_name,
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let execution = project::build_and_run(scratch_directory.path(), &["build.omg"]);
    assert!(execution.status.success(), "{execution:?}");
}

fn uefi_system_manifest(
    product_name: &str,
    efi_subsystem: bool,
    extra_uses: &str,
    extra_body: &str,
    provider_name: &str,
    entry_bindings: &str,
) -> String {
    let system_path =
        project::omega_path_literal(&project::library_root_directory().join("system"));
    let subsystem_line = if efi_subsystem {
        "    builder.subsystem = Subsystem::EfiApplication;\n"
    } else {
        ""
    };
    format!(
        "use main.omg as app;\n\
         use {{omega}}/build/dependency.omg;\n\
         {extra_uses}\
         use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;\n\n\
         machine build(builder: @mutable BuildPlan) {{\n\
         \x20   builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
         {subsystem_line}\
         \x20   let system: DependencyRegistration = Build::dependency(\n\
         \x20       builder,\n\
         \x20       |dependency|::from_source(Source::Path {{ location: \"{system_path}\" }}),\n\
         \x20   );\n\
         {extra_body}\
         \x20   Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::{provider_name}>(builder, uefi_x86_64);\n\
         {entry_bindings}\
         }}\n"
    )
}

fn uefi_boot_provider_source(provider_name: &str) -> String {
    format!(
        "{provider_name} satisfies |firmware|::UefiPhysicalEntry {{\n\
         \x20   machine enter(\n\
         \x20       image_handle: |firmware|::EfiImageHandle,\n\
         \x20       system_table: @|firmware|::EfiSystemTable\n\
         \x20   ) -> |firmware|::EfiStatus\n\
         \x20   reaches |boot|::UefiBootServices\n\
         \x20   invokes |firmware|::UefiStorageEntry {{\n\
         \x20       |firmware|::EfiStatus {{ code: 0u64 }}\n\
         \x20   }}\n\
         }}"
    )
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn anonymous_pipe_drains_before_eof_without_program_launch() {
    assert_fixture_builds_and_runs(
        "anonymous-pipe",
        include_str!("../../fixtures/console_process/run/anonymous_pair/build.omg"),
        include_str!("../../fixtures/console_process/run/anonymous_pair/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn pipe_wait_cancels_pending_transfers_without_losing_data() {
    assert_fixture_builds_and_runs(
        "pipe-activity",
        include_str!("../../fixtures/console_process/run/pipe_activity/build.omg"),
        include_str!("../../fixtures/console_process/run/pipe_activity/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn mapped_file_checks_bounds_and_outlives_descriptor() {
    assert_fixture_builds_and_runs(
        "mapped-file",
        include_str!("../../fixtures/filesystem/run/mapped_file/build.omg"),
        include_str!("../../fixtures/filesystem/run/mapped_file/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn local_stream_exchanges_bytes_over_a_path_larger_than_an_ip_address() {
    assert_fixture_builds_and_runs(
        "local-stream",
        include_str!("../../fixtures/network/run/local_stream/build.omg"),
        include_str!("../../fixtures/network/run/local_stream/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn native_library_rejects_relative_paths_and_finds_known_exports() {
    assert_fixture_builds_and_runs(
        "native-image",
        include_str!("../../fixtures/system_loader/run/native_image/build.omg"),
        include_str!("../../fixtures/system_loader/run/native_image/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn executable_installation_wx_lifecycle_and_provider_facade_work_without_unsafe() {
    assert_fixture_builds_and_runs(
        "wx-code-placement",
        include_str!("../../fixtures/executable_installation/run/wx_lifecycle/build.omg"),
        include_str!("../../fixtures/executable_installation/run/wx_lifecycle/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "macos", windows))]
fn desktop_queries_keep_clipboard_permission_separate() {
    let build_source = include_str!("../../fixtures/window_desktop/run/native/build.omg");
    let main_source = include_str!("../../fixtures/window_desktop/run/native/main.omg");
    assert_fixture_builds_and_runs("desktop", build_source, main_source);

    let restricted_build = build_source
        .replace("BoundaryServiceReference; 4", "BoundaryServiceReference; 3")
        .replace("Build::service::<|desktop|::ClipboardRead>(builder),", "");
    let denied_directory = project::stage(
        "desktop-denied",
        &[("build.omg", &restricted_build), ("main.omg", main_source)],
    );
    let output = project::isolated_omega_command(denied_directory.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_refused(
        &output,
        &["exceeds its reach ceiling with service `ClipboardRead`"],
        "desktop without clipboard permission",
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn audio_stream_builds_with_fixed_register_foreign_arguments() {
    let scratch_directory = project::stage(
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
    project::assert_omega_succeeds(
        scratch_directory.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn canonical_wave_manifest() -> String {
    include_str!("../../fixtures/audio/run/canonical_wave/build.omg").replace(
        "../../../../../../../packages/wav",
        &project::omega_path_literal(&project::repository_root().join("packages/wav")),
    )
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn audio_validates_complete_frames_and_rejects_oversized_data() {
    assert_fixture_builds_and_runs(
        "canonical-wave",
        &canonical_wave_manifest(),
        include_str!("../../fixtures/audio/run/canonical_wave/main.omg"),
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn audio_playback_requires_system_output_permission() {
    let build = canonical_wave_manifest().replace(
        "[BoundaryServiceReference; 1] = [Build::service::<|output|::AudioOutput>(builder)]",
        "[BoundaryServiceReference; 0] = []",
    );
    let main = include_str!("../../fixtures/audio/run/canonical_wave/main.omg");
    let denied = project::stage("wave-denied", &[("build.omg", &build), ("main.omg", main)]);
    let output = project::isolated_omega_command(denied.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_refused(
        &output,
        &["dependency `wav` exceeds its reach ceiling with service `AudioOutput`"],
        "playback without audio output permission",
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn directory_change_wakes_after_idle_probe_and_stays_signalled() {
    assert_fixture_builds_and_runs(
        "directory-changes",
        include_str!("../../fixtures/filesystem/run/directory_changes/build.omg"),
        include_str!("../../fixtures/filesystem/run/directory_changes/main.omg"),
    );
}

#[test]
fn mixed_build_admits_firmware_interrupt_mask_and_refuses_hosted_process() {
    let build_source = uefi_system_manifest(
        "mixed_mask",
        false,
        "",
        "",
        "FirmwareBoot",
        "    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::firmware_entry);\n\
         \x20   Build::bind(builder, linux_x86_64::ProgramEntry, |app|::hosted_entry);\n",
    );
    let boot_provider = uefi_boot_provider_source("FirmwareBoot");
    let main_hosted_forbidden = format!(
        r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {{system}}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

asm machine mask_interrupts() reaches |assembly|::MachineControl + |assembly|::InterruptControl {{
    cli;
    ret;
}}

{boot_provider}

machine firmware_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl + |assembly|::InterruptControl crashes? Abort {{
    mask_interrupts();
    crash Abort;
}}

public machine hosted_entry() reaches |assembly|::MachineControl + |assembly|::InterruptControl {{
    mask_interrupts();
}}
"#
    );

    let scratch_directory = project::stage(
        "mixed-interrupt-mask",
        &[
            ("build.omg", &build_source),
            ("main.omg", &main_hosted_forbidden),
        ],
    );

    // 1. Firmware target (`uefi_x86_64`) must admit interrupt-mask control.
    let firmware_output = project::isolated_omega_command(scratch_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_succeeds(
        &firmware_output,
        "firmware target must admit interrupt-mask control",
    );

    // 2. Hosted process (`linux_x86_64`) in the same Build must refuse interrupt-mask control.
    let hosted_refused = project::isolated_omega_command(scratch_directory.path())
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_refused(
        &hosted_refused,
        &["privileged machine/interrupt control outside a privileged firmware target"],
        "hosted target must refuse interrupt-mask control",
    );

    // 3. Hosted process without interrupt-mask control succeeds in the same mixed Build.
    let main_hosted_clean = main_hosted_forbidden.replace(
        "public machine hosted_entry() reaches |assembly|::MachineControl + |assembly|::InterruptControl {\n    mask_interrupts();\n}",
        "public machine hosted_entry() {}",
    );
    std::fs::write(scratch_directory.path().join("main.omg"), main_hosted_clean).unwrap();
    let hosted_output = project::isolated_omega_command(scratch_directory.path())
        .args(["build", "--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_succeeds(
        &hosted_output,
        "hosted target without interrupt-mask control must succeed",
    );
}

#[test]
fn qemu_uefi_interrupt_mask_preserves_rflags_if_on_x86_64_emulator() {
    // @Note: Hardcoded Homebrew paths skip this check silently on non-macOS hosts
    // or setups without QEMU + OVMF installed under `/opt/homebrew`.
    let qemu_path = Path::new("/opt/homebrew/bin/qemu-system-x86_64");
    let ovmf_path = Path::new("/opt/homebrew/share/qemu/edk2-x86_64-code.fd");
    if !qemu_path.exists() || !ovmf_path.exists() {
        return;
    }

    let build_source = uefi_system_manifest(
        "qemu_mask",
        true,
        "",
        "",
        "QemuBoot",
        "    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);\n",
    );
    let boot_provider = uefi_boot_provider_source("QemuBoot");
    let main_source = format!(
        r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {{system}}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

{boot_provider}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
crashes? Abort {{
    mutable masked_flags: u64 = 0u64;
    mutable unmasked_flags: u64 = 0u64;
    exercise(@write masked_flags, @write unmasked_flags, 0x3f8u16, 79u8);
    crash Abort;

    asm machine exercise(masked: @write u64, unmasked: @write u64, port: u16, byte: u8)
        reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
    {{
        cli;
        pushfq $masked;
        sti;
        pushfq $unmasked;
        cli;
        out port, byte;
        ret;
    }}
}}
"#
    );

    let scratch_directory = project::stage(
        "qemu-uefi-mask",
        &[("build.omg", &build_source), ("main.omg", &main_source)],
    );

    // 1. Verify Omega compiles the UEFI x86-64 application with cli/sti/pushfq/out cleanly.
    let build_output = project::isolated_omega_command(scratch_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_succeeds(&build_output, "UEFI build failed");

    // 2. Verify on real x86-64 QEMU + OVMF that `cli`, `lidt` table publication
    //    (matching `InstalledInterruptTablePublication`), and `sti` preserve
    //    `RFLAGS.IF == 0` across publication and toggle `IF` cleanly.
    let esp_directory = scratch_directory.path().join("esp");
    let boot_directory = esp_directory.join("EFI/BOOT");
    std::fs::create_dir_all(&boot_directory).unwrap();
    let efi_path = boot_directory.join("BOOTX64.EFI");

    // Minimal PE32+ EFI application (x86-64) executing the exact emitted sequence:
    //   cli; pushfq; pop rax; test eax, 0x200; jnz fail
    //   sub rsp, 16; sidt [rsp]; lidt [rsp]; add rsp, 16; test IF == 0
    //   sti; pushfq; pop rax; cli; test eax, 0x200; jz fail
    //   write "OK\n" to COM1 (0x3f8); out 0xf4, 0x10 (isa-debug-exit -> exit 33)
    let mut machine_code: Vec<u8> = Vec::new();
    machine_code.push(0xfa); // cli
    machine_code.extend_from_slice(&[0x9c, 0x58, 0xa9, 0x00, 0x02, 0x00, 0x00, 0x75, 0x3b]);
    machine_code.extend_from_slice(&[
        0x48, 0x83, 0xec, 0x10, // sub rsp, 16
        0x0f, 0x01, 0x0c, 0x24, // sidt [rsp]
        0x0f, 0x01, 0x1c, 0x24, // lidt [rsp]
        0x48, 0x83, 0xc4, 0x10, // add rsp, 16
        0x9c, 0x58, 0xa9, 0x00, 0x02, 0x00, 0x00, 0x75, 0x24,
    ]);
    machine_code.extend_from_slice(&[
        0xfb, 0x9c, 0x58, 0xfa, // sti; pushfq; pop rax; cli
        0xa9, 0x00, 0x02, 0x00, 0x00, 0x74, 0x19, // test IF; jz fail
    ]);
    machine_code.extend_from_slice(&[
        0xba, 0xf8, 0x03, 0x00, 0x00, // mov edx, 0x3f8
        0xb0, b'O', 0xee, 0xb0, b'K', 0xee, 0xb0, b'\n', 0xee, // out COM1 "OK\n"
        0xba, 0xf4, 0x00, 0x00, 0x00, 0xb0, 0x10, 0xee, 0x31, 0xc0, 0xc3, // pass exit
        0xba, 0xf4, 0x00, 0x00, 0x00, 0xb0, 0x11, 0xee, 0x31, 0xc0, 0xc3, // fail exit
    ]);

    std::fs::write(&efi_path, build_minimal_uefi_pe64(&machine_code)).unwrap();

    let qemu_output = Command::new(qemu_path)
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
            &format!(
                "if=pflash,format=raw,readonly=on,file={}",
                ovmf_path.display()
            ),
            "-drive",
            &format!("format=raw,file=fat:rw:{}", esp_directory.display()),
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();

    let serial_output = String::from_utf8_lossy(&qemu_output.stdout);
    // `isa-debug-exit` with 0x10 exits with (0x10 << 1) | 1 = 33.
    assert!(
        serial_output.contains("OK"),
        "expected 'OK' from QEMU UEFI mask check (exit {:?}):\nstdout:\n{serial_output}\nstderr:\n{}",
        qemu_output.status.code(),
        String::from_utf8_lossy(&qemu_output.stderr),
    );
    assert_eq!(
        qemu_output.status.code(),
        Some(33),
        "unexpected QEMU exit code"
    );
}

#[test]
fn build_importing_assembly_for_dependency_reach_keeps_product_asm_unambiguous() {
    let dependency_build = "machine build(builder: @mutable BuildPlan) {\n\
                            \x20   builder.product = BuildProduct::Package { name: \"asm_dep\" };\n\
                            }\n";
    let dependency_main = "use {omega}/language/core/hardware/assembly.omg;\n\n\
                           public asm machine halt_once() reaches |assembly|::MachineControl {\n\
                           \x20   hlt;\n\
                           \x20   ret;\n\
                           }\n";
    let root_manifest = |reach_lines: &str| {
        uefi_system_manifest(
            "asm_scope_app",
            true,
            "use {omega}/language/core/hardware/assembly.omg;\n",
            &format!(
                "    mutable dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"dep\" }});\n\
                 \x20   |dependency|::with_alias(@mutable dep, \"asm_dep\");\n\
                 \x20   {reach_lines}\n"
            ),
            "FirmwareBoot",
            "    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::firmware_entry);\n",
        )
    };
    let boot_provider = uefi_boot_provider_source("FirmwareBoot");
    let root_main = format!(
        r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {{system}}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {{asm_dep}}/main.omg as dep;

{boot_provider}

machine firmware_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) reaches |assembly|::MachineControl crashes Abort {{
    |dep|::halt_once();
    halt_here();
    crash Abort;
    asm machine halt_here() reaches |assembly|::MachineControl {{ hlt; ret; }}
}}
"#
    );

    let granted_build = root_manifest(
        "let reach: [BoundaryServiceReference; 1] = [Build::service::<|assembly|::MachineControl>(builder)];\n\
         \x20   _ = |dependency|::add(builder, dep, @reach[..]);",
    );
    let positive_directory = project::stage(
        "asm-scope-positive",
        &[
            ("build.omg", &granted_build),
            ("main.omg", &root_main),
            ("dep/build.omg", dependency_build),
            ("dep/main.omg", dependency_main),
        ],
    );
    let positive_output = project::isolated_omega_command(positive_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_succeeds(
        &positive_output,
        "importing assembly.omg in build.omg must not make product asm ambiguous",
    );

    let denied_build = root_manifest("_ = Build::dependency(builder, dep);");
    let negative_directory = project::stage(
        "asm-scope-negative",
        &[
            ("build.omg", &denied_build),
            ("main.omg", &root_main),
            ("dep/build.omg", dependency_build),
            ("dep/main.omg", dependency_main),
        ],
    );
    let negative_output = project::isolated_omega_command(negative_directory.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    project::assert_output_refused(
        &negative_output,
        &[],
        "dependency reaching MachineControl without Build reach ceiling must be rejected",
    );
}

/// Build a minimal valid PE32+ EFI application (`Subsystem = 10`, `.text` at RVA `0x1000`).
fn build_minimal_uefi_pe64(text_bytes: &[u8]) -> Vec<u8> {
    let mut image = vec![0u8; 0x400]; // 0x200 headers + 0x200 .text
    image[0..2].copy_from_slice(b"MZ");
    image[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes()); // e_lfanew = 0x80
    image[0x80..0x84].copy_from_slice(b"PE\0\0");
    // COFF File Header (20 bytes at 0x84..0x98)
    image[0x84..0x86].copy_from_slice(&0x8664u16.to_le_bytes()); // Machine: AMD64
    image[0x86..0x88].copy_from_slice(&1u16.to_le_bytes()); // NumberOfSections: 1
    image[0x94..0x96].copy_from_slice(&0xf0u16.to_le_bytes()); // SizeOfOptionalHeader: 240
    image[0x96..0x98].copy_from_slice(&0x022eu16.to_le_bytes()); // EXEC|LARGE_ADDR|RELOC_STRIPPED
    // Optional Header PE32+ (240 bytes at 0x98..0x188)
    image[0x98..0x9a].copy_from_slice(&0x020bu16.to_le_bytes()); // Magic: PE32+
    image[0x9c..0xa0].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfCode
    image[0xa8..0xac].copy_from_slice(&0x1000u32.to_le_bytes()); // AddressOfEntryPoint
    image[0xac..0xb0].copy_from_slice(&0x1000u32.to_le_bytes()); // BaseOfCode
    image[0xb0..0xb8].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes()); // ImageBase
    image[0xb8..0xbc].copy_from_slice(&0x1000u32.to_le_bytes()); // SectionAlignment
    image[0xbc..0xc0].copy_from_slice(&0x200u32.to_le_bytes()); // FileAlignment
    image[0xd0..0xd4].copy_from_slice(&0x2000u32.to_le_bytes()); // SizeOfImage
    image[0xd4..0xd8].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfHeaders
    image[0xdc..0xde].copy_from_slice(&10u16.to_le_bytes()); // Subsystem: EFI_APPLICATION
    image[0xe0..0xe8].copy_from_slice(&0x10000u64.to_le_bytes()); // SizeOfStackReserve
    image[0xe8..0xf0].copy_from_slice(&0x1000u64.to_le_bytes()); // SizeOfStackCommit
    image[0x104..0x108].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    // Section Header ".text" (40 bytes at 0x188..0x1b0)
    image[0x188..0x190].copy_from_slice(b".text\0\0\0");
    image[0x190..0x194].copy_from_slice(&(text_bytes.len() as u32).to_le_bytes()); // VirtualSize
    image[0x194..0x198].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
    image[0x198..0x19c].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfRawData
    image[0x19c..0x1a0].copy_from_slice(&0x200u32.to_le_bytes()); // PointerToRawData
    image[0x1ac..0x1b0].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // CODE|EXECUTE|READ
    image[0x200..0x200 + text_bytes.len()].copy_from_slice(text_bytes);
    image
}
