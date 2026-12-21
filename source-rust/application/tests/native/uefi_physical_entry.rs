// We verify `uefi_x86_64::PhysicalEntry`, freestanding table views
// (`wiki/spec/build/foreign_storage.md#freestanding-table-views`), session-gated
// UEFI handoff (`wiki/spec/build/uefi_entry.md`), extended-state and full-context
// exit assembly, and compile-time negative twins.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use terminal_codec::CanonicalTerminalArtifact;

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("omega-{prefix}-{}-{id}", std::process::id(),));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library")
}

fn omega_cmd(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_omega"));
    cmd.current_dir(dir)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null());
    cmd
}

fn write_project(dir: &Path, build: &str, main: &str) {
    std::fs::write(dir.join("build.omg"), build).unwrap();
    std::fs::write(dir.join("main.omg"), main).unwrap();
}

fn write_staged_project(dir: &Path, configure: &str, main: &str) {
    let stage_build = r#"use {omega}/build/dependency.omg;

machine build(plan: @mutable BuildPlan) {
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
"#;
    std::fs::write(dir.join("build.omg"), stage_build).unwrap();
    std::fs::write(dir.join("configure.omg"), configure).unwrap();
    std::fs::write(dir.join("main.omg"), main).unwrap();
}

fn check_pe32_plus_efi_image(bytes: &[u8]) {
    assert!(bytes.len() > 0x200, "PE32+ image is unexpectedly small");
    assert_eq!(&bytes[0..2], b"MZ", "missing DOS header");
    let pe_offset = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(
        &bytes[pe_offset..pe_offset + 6],
        b"PE\0\0\x64\x86",
        "missing PE32+ x86_64 header"
    );
    let opt = pe_offset + 24;
    let magic = u16::from_le_bytes(bytes[opt..opt + 2].try_into().unwrap());
    assert_eq!(magic, 0x20b, "expected PE32+ optional header magic 0x20b");
    let subsystem = u16::from_le_bytes(bytes[opt + 68..opt + 70].try_into().unwrap());
    assert_eq!(
        subsystem, 10,
        "expected IMAGE_SUBSYSTEM_EFI_APPLICATION (10)"
    );
}

fn shared_handoff_configure(app_name: &str, with_console_provider: bool) -> String {
    let console_provider = if with_console_provider {
        "    Build::select_provider::<|app|::BootConsoleProtocol, |app|::NoopBootConsole>(builder, uefi_x86_64);\n"
    } else {
        ""
    };
    format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/memory/extent.omg as extent;
use {{omega}}/language/core/memory/layout.omg as layout;
use {{system}}/firmware/platforms/uefi/x86_64/handoff_session.omg as handoff;
use {{system}}/firmware/platforms/uefi/x86_64/table_views.omg as table_views;
use {{system}}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{app_name}" }};
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let system_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|boot|::UefiBootServices>(builder),
        Build::service::<|boot|::UefiRuntimeServices>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestExtentRoots>(builder, uefi_x86_64);
    Build::select_provider::<|table_views|::EfiSystemTableExtents, |app|::TestSystemTableExtents>(builder, uefi_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>, |table_views|::EfiFirmwareTableProfileSupply>(builder, uefi_x86_64);
    Build::select_provider::<|handoff|::EfiPostExitRamProvider, |app|::TestPostExitRamProvider>(builder, uefi_x86_64);
    Build::select_provider::<|handoff|::EfiPostExitRuntimeExtents, |app|::TestPostExitRuntimeExtents>(builder, uefi_x86_64);
{console_provider}    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}}
"#
    )
}

const SHARED_PROVIDERS: &str = r#"use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/layout.omg as layout;
use {system}/firmware/platforms/uefi/x86_64/handoff_session.omg as handoff;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/firmware/platforms/uefi/x86_64/tables.omg as tables;
use {system}/firmware/platforms/uefi/x86_64/table_views.omg as table_views;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {system}/firmware/platforms/uefi/x86_64/integrity.omg as integrity;

public TestExtentRoots satisfies |extent|::ExtentRootProvider {
    machine grant(root: |extent|::Extent) -> |extent|::Extent
    reaches none
    ensures |extent|::no_wrap(result.base, result.length)
    crashes? Trap
    {
        transition root.length <= 1048576 && root.base <= 18446744073708503039 {
            true -> ok(root),
            false -> reject_wrap(root)
        }
        machine ok(root: |extent|::Extent) -> |extent|::Extent
        requires root.length <= 1048576, root.base <= 18446744073708503039
        ensures |extent|::no_wrap(result.base, result.length)
        { root }
        machine reject_wrap(root: |extent|::Extent) -> |extent|::Extent crashes Trap { crash Trap; }
    }
}

public TestSystemTableExtents satisfies |table_views|::EfiSystemTableExtents {
    machine boot_services_extent<'s, 'st>(
        session: @'s |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @'st |tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.boot_services != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.boot_services),
            result.length >= |tables|::EFI_BOOT_SERVICES_TABLE_BYTES
        reaches none
        crashes? Trap crashes? Abort
    {
        let _h: u64 = session.image_handle;
        let ptr: u64 = system_table.boot_services;
        let expected_base: address = ptr as address;
        let granted: |extent|::Extent =
            |extent|::ExtentRootProvider::grant(|extent|::Extent {
                base: expected_base,
                length: |tables|::EFI_BOOT_SERVICES_TABLE_BYTES,
            });
        match granted.base == expected_base && granted.length >= |tables|::EFI_BOOT_SERVICES_TABLE_BYTES {
            true -> granted,
            false -> bad(granted),
        }
        machine bad(granted: |extent|::Extent) -> |extent|::Extent
        crashes Trap {
            let { base, length } = granted;
            let _b: address = base;
            let _l: u64 = length;
            crash Trap;
        }
    }

    machine console_out_extent<'s, 'st>(
        session: @'s |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @'st |tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.console_out != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.console_out),
            result.length >= |tables|::EFI_TEXT_OUTPUT_PROTOCOL_BYTES
        reaches none
        crashes? Trap crashes? Abort
    {
        let _h: u64 = session.image_handle;
        let ptr: u64 = system_table.console_out;
        let expected_base: address = ptr as address;
        let granted: |extent|::Extent =
            |extent|::ExtentRootProvider::grant(|extent|::Extent {
                base: expected_base,
                length: |tables|::EFI_TEXT_OUTPUT_PROTOCOL_BYTES,
            });
        match granted.base == expected_base && granted.length >= |tables|::EFI_TEXT_OUTPUT_PROTOCOL_BYTES {
            true -> granted,
            false -> bad(granted),
        }
        machine bad(granted: |extent|::Extent) -> |extent|::Extent
        crashes Trap {
            let { base, length } = granted;
            let _b: address = base;
            let _l: u64 = length;
            crash Trap;
        }
    }

    machine runtime_services_extent<'s, 'st>(
        session: @'s |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @'st |tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.runtime_services != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.runtime_services),
            result.length >= |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES
        reaches none
        crashes? Trap crashes? Abort
    {
        let _h: u64 = session.image_handle;
        let ptr: u64 = system_table.runtime_services;
        let expected_base: address = ptr as address;
        let granted: |extent|::Extent =
            |extent|::ExtentRootProvider::grant(|extent|::Extent {
                base: expected_base,
                length: |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES,
            });
        match granted.base == expected_base && granted.length >= |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES {
            true -> granted,
            false -> bad(granted),
        }
        machine bad(granted: |extent|::Extent) -> |extent|::Extent
        crashes Trap {
            let { base, length } = granted;
            let _b: address = base;
            let _l: u64 = length;
            crash Trap;
        }
    }

    machine release_boot_services_extent(
        storage: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent
    ) reaches none {
        let raw: |extent|::Extent =
            storage as - |extent|::Extent::Granted - |table_views|::EfiBootServicesTableExtent;
        let { base, length } = raw;
        let _b: address = base;
        let _l: u64 = length;
    }

    machine release_console_out_extent(
        storage: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent
    ) reaches none {
        let raw: |extent|::Extent =
            storage as - |extent|::Extent::Granted - |table_views|::EfiConsoleOutTableExtent;
        let { base, length } = raw;
        let _b: address = base;
        let _l: u64 = length;
    }

    machine release_runtime_services_extent(
        storage: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiRuntimeServicesTableExtent
    ) reaches none {
        let raw: |extent|::Extent =
            storage as - |extent|::Extent::Granted - |table_views|::EfiRuntimeServicesTableExtent;
        let { base, length } = raw;
        let _b: address = base;
        let _l: u64 = length;
    }
}

public TestPostExitRamProvider satisfies |handoff|::EfiPostExitRamProvider {
    machine claim_ram_extent<'e, 'm>(
        exited: @'e |session|::BootServicesExited in |handoff|::Exited,
        snapshot: @'m |handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Finalized,
        descriptor_index: u64
    ) -> |extent|::Extent
        requires descriptor_index < snapshot.map_size / snapshot.descriptor_size
        ensures result in |extent|::Extent::Granted
        reaches none
        crashes? Trap crashes? Abort
    {
        let _h: u64 = exited.image_handle;
        let _offset: u64 = |handoff|::memory_map_descriptor_offset(snapshot, descriptor_index);
        |extent|::ExtentRootProvider::grant(|extent|::Extent {
            base: 0x200000 as address,
            length: 4096u64,
        })
    }

    machine release_ram_extent(
        ram: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRam
    ) reaches none {
        let raw: |extent|::Extent =
            ram as - |extent|::Extent::Granted - |handoff|::EfiPostExitRam;
        let { base, length } = raw;
        let _b: address = base;
        let _l: u64 = length;
    }
}

public TestPostExitRuntimeExtents satisfies |handoff|::EfiPostExitRuntimeExtents {
    machine runtime_services_extent<'r, 'st>(
        runtime: @'r |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode,
        system_table: @'st |tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.runtime_services != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.runtime_services),
            result.length >= |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES
        reaches none
        crashes? Trap crashes? Abort
    {
        let _h: u64 = runtime.image_handle;
        let ptr: u64 = system_table.runtime_services;
        let expected_base: address = ptr as address;
        let granted: |extent|::Extent =
            |extent|::ExtentRootProvider::grant(|extent|::Extent {
                base: expected_base,
                length: |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES,
            });
        match granted.base == expected_base && granted.length >= |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES {
            true -> granted,
            false -> bad(granted),
        }
        machine bad(granted: |extent|::Extent) -> |extent|::Extent
        crashes Trap {
            let { base, length } = granted;
            let _b: address = base;
            let _l: u64 = length;
            crash Trap;
        }
    }

    machine release_runtime_services_extent(
        storage: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent
    ) reaches none {
        let raw: |extent|::Extent =
            storage as - |extent|::Extent::Granted - |handoff|::EfiPostExitRuntimeServicesTableExtent;
        let { base, length } = raw;
        let _b: address = base;
        let _l: u64 = length;
    }
}
"#;

#[test]
fn uefi_physical_entry_emits_pe32_plus_allows_ordinary_reaches_and_replays_from_saved_psi() {
    let temp = TempDir::new("uefi-phys-direct");
    let dir = temp.path();

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/program_image.omg as program_image;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_direct_loader" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::select_provider::<|program_image|::ProgramImage, |program_image|::ProgramImageNativeProvider>(builder, uefi_x86_64);
    Build::select_provider::<|app|::LoaderTelemetry, |app|::NoopTelemetry>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {omega}/language/core/process/program_image.omg as program_image;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {system}/firmware/platforms/uefi/x86_64/integrity.omg as integrity;

// App-defined reach outside `UefiPhysicalEntry`'s closed ceiling in `system`.
public boundary trait LoaderTelemetry {
    machine record(marker: address) reaches LoaderTelemetry;
}

public NoopTelemetry satisfies LoaderTelemetry {
    machine record(marker: address) reaches LoaderTelemetry {
        let _m: address = marker;
    }
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |program_image|::ProgramImage + LoaderTelemetry
invokes |program_image|::ProgramImage
invokes LoaderTelemetry
terminates?
{
    let suffix: address = |program_image|::ProgramImage::retained_suffix_start();
    LoaderTelemetry::record(suffix);
    match |integrity|::validate_system_table(system_table as - |session|::FirmwareArrival, 0x00020000u32)
        && system_table.boot_services != 0u64 {
        true -> |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }
}
"#;

    write_project(dir, build, main);

    // 1. Direct build to PE32+ image.
    let direct_dir = dir.join("direct");
    let direct = omega_cmd(dir)
        .args([
            "build",
            "--every-validator",
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&direct_dir)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        direct.status.success(),
        "uefi_x86_64::PhysicalEntry build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&direct.stdout),
        String::from_utf8_lossy(&direct.stderr),
    );
    let direct_bytes = std::fs::read(direct_dir.join("omega-program.exe")).unwrap();
    check_pe32_plus_efi_image(&direct_bytes);

    // 2. Emit saved Psi artifact.
    let psi_path = dir.join("loader.psi");
    let emitted = omega_cmd(dir)
        .args(["--target", "uefi_x86_64", "--emit-psi"])
        .arg(&psi_path)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        emitted.status.success(),
        "uefi_x86_64::PhysicalEntry --emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emitted.stdout),
        String::from_utf8_lossy(&emitted.stderr),
    );
    let stdout = String::from_utf8(emitted.stdout).unwrap();
    let manifest = stdout
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("emit-psi must report manifest digest");

    // 3. Replay from saved Psi with an absent library root.
    let replay_dir = dir.join("replayed");
    let replay = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(dir)
        .env("OMEGA_LIBRARY_ROOT", dir.join("absent-library"))
        .stdin(Stdio::null())
        .args([
            "--trusted-artifact",
            manifest,
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&replay_dir)
        .arg(&psi_path)
        .output()
        .unwrap();
    assert!(
        replay.status.success(),
        "saved-Psi replay failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&replay.stdout),
        String::from_utf8_lossy(&replay.stderr),
    );
    let replay_bytes = std::fs::read(replay_dir.join("omega-program.exe")).unwrap();
    assert_eq!(
        direct_bytes, replay_bytes,
        "saved-Psi replay must emit byte-identical PE32+ image"
    );
}

#[test]
fn uefi_physical_entry_real_function_fields_full_handoff_emits_pe32_plus_and_replays_from_saved_psi()
 {
    let temp = TempDir::new("uefi-phys-full");
    let dir = temp.path();

    let configure = shared_handoff_configure("uefi_full_handoff", true);
    let main = format!(
        r#"{SHARED_PROVIDERS}

// Ordinary package-authored boot-phase protocol gated on `@'p EfiBootSession in Active`.
public boundary trait BootConsoleProtocol {{
    machine write_marker<'p>(
        session: @'p |session|::EfiBootSession in |session|::EfiBootSession::Active,
        code: u64
    ) reaches |boot|::UefiBootServices;
}}

public NoopBootConsole satisfies BootConsoleProtocol {{
    machine write_marker<'p>(
        session: @'p |session|::EfiBootSession in |session|::EfiBootSession::Active,
        code: u64
    ) reaches |boot|::UefiBootServices {{
        let _h: u64 = session.image_handle;
        let _c: u64 = code;
    }}
}}

machine inspect_console_out(
    con_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent
) -> bool8 {{
    transition |table_views|::view_console_out_table(con_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> (view.output_string != 0),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false)
    }}
}}

machine inspect_runtime_services(
    rt_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiRuntimeServicesTableExtent
) -> bool8 {{
    transition |table_views|::view_runtime_services_table(rt_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> (view.set_virtual_address_map != 0),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false)
    }}
}}

machine inspect_post_exit_runtime_services(
    rt_extent: @|extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent
) -> bool8 {{
    transition |handoff|::view_post_exit_runtime_services_table(rt_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> (view.set_virtual_address_map != 0),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false)
    }}
}}

data BootPhaseResult [linear] {{
    case Exited(
        exited: |session|::BootServicesExited in |handoff|::Exited,
        snapshot: |handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Finalized,
        runtime: |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode
    );
    case EarlyReturn(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        status: u64
    );
    case RetryExhausted(
        session: |session|::EfiBootSession in |handoff|::ExitRetry
    );
}}

machine kernel_main(
    exited: |session|::BootServicesExited in |handoff|::Exited,
    snapshot: |handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Finalized,
    runtime: |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode,
    system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
requires system_table.runtime_services != 0u64
reaches |boot|::UefiRuntimeServices
invokes |handoff|::EfiPostExitRamProvider
invokes |handoff|::EfiPostExitRuntimeExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
terminates?
{{
    // Post-exit physical RAM grant chain from the finalized memory map snapshot.
    let count: u64 = |handoff|::memory_map_descriptor_count(@snapshot);
    match count > 0u64 {{
        true -> {{
            let _off: u64 = |handoff|::memory_map_descriptor_offset(@snapshot, 0u64);
            let ram: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRam =
                |handoff|::claim_post_exit_ram_extent(@exited, @snapshot, 0u64);
            |handoff|::EfiPostExitRamProvider::release_ram_extent(ram);
        }},
        false -> {{}},
    }};

    // Post-exit physical-mode survival of EfiSystemTable and EfiRuntimeServicesTable
    // up to one-shot linear SetVirtualAddressMap.
    let post_rt_extent: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent =
        extract_post_exit_rt(@runtime, system_table);
    let _post_rt_ok: bool8 = inspect_post_exit_runtime_services(@post_rt_extent);
    let map_size: u64 = snapshot.map_size;
    let desc_size: u64 = snapshot.descriptor_size;
    let desc_ver: u32 = snapshot.descriptor_version;
    let map_base: u64 = snapshot.buffer_base as u64;
    |handoff|::retire_finalized_memory_map_snapshot(snapshot);

    // One-shot linear SetVirtualAddressMap consumes `runtime` and `post_rt_extent`
    // and invokes the package-private `UefiRuntimeServicesLeaf` FunctionFieldBinding.
    let relocate: |handoff|::SetVirtualAddressMapOutcome =
        |handoff|::set_virtual_address_map(
            runtime,
            post_rt_extent,
            map_size,
            desc_size,
            desc_ver,
            map_base
        );
    match relocate {{
        |handoff|::SetVirtualAddressMapOutcome::VirtualMapped {{ virtual_session }} -> {{
            |handoff|::retire_virtual_runtime_session(virtual_session);
        }},
        |handoff|::SetVirtualAddressMapOutcome::Failed {{ status }} -> {{
            let _st: u64 = status;
        }},
    }};
    transition {{ _ -> halt(exited) }}

    machine extract_post_exit_rt<'r>(
        runtime: @'r |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode,
        system_table: @'r |tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent
    requires system_table.runtime_services != 0u64
    crashes? Trap crashes? Abort
    {{
        let anchored: |handoff|::EfiPostExitSystemTable<'r> =
            |handoff|::post_exit_system_table(runtime, system_table);
        let _rt_addr: u64 = |handoff|::post_exit_system_table_runtime_services(@anchored);
        |handoff|::post_exit_runtime_services_extent(runtime, anchored.system_table)
    }}

    machine halt(exited: |session|::BootServicesExited in |handoff|::Exited)
        -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    terminates?
    {{
        transition {{ _ -> halt(exited) }}
    }}
}}

machine halt_retry(session: |session|::EfiBootSession in |handoff|::ExitRetry)
    -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
terminates?
{{
    transition {{ _ -> halt_retry(session) }}
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices + |boot|::UefiRuntimeServices
invokes BootConsoleProtocol
invokes |table_views|::EfiSystemTableExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
invokes |handoff|::EfiPostExitRamProvider
invokes |handoff|::EfiPostExitRuntimeExtents
crashes? Trap crashes? Abort
terminates?
{{
    match |integrity|::validate_system_table(system_table as - |session|::FirmwareArrival, 0x00020000u32)
        && system_table.boot_services != 0u64
        && system_table.console_out != 0u64
        && system_table.runtime_services != 0u64 {{
        true -> run_handoff(session, system_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}

    machine run_handoff(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    requires
        system_table.boot_services != 0u64,
        system_table.console_out != 0u64,
        system_table.runtime_services != 0u64
    crashes? Trap crashes? Abort
    terminates?
    {{
        // Active phase: boot-phase protocol + checked freestanding table views.
        BootConsoleProtocol::write_marker(@session, 1u64);
        let con_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent =
            |table_views|::console_out_extent(@session, system_table);
        let rt_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiRuntimeServicesTableExtent =
            |table_views|::runtime_services_extent(@session, system_table);
        let _con_ok: bool8 = inspect_console_out(@con_extent);
        let _rt_ok: bool8 = inspect_runtime_services(@rt_extent);
        |table_views|::EfiSystemTableExtents::release_console_out_extent(con_extent);
        |table_views|::EfiSystemTableExtents::release_runtime_services_extent(rt_extent);

        let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
            |table_views|::boot_services_extent(@session, system_table);
        let phase: BootPhaseResult = execute_boot_services(session, @bs_extent);
        |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);

        match phase {{
            BootPhaseResult::Exited {{ exited, snapshot, runtime }} ->
                kernel_main(exited, snapshot, runtime, system_table),
            BootPhaseResult::EarlyReturn {{ session as active_session, status }} ->
                |firmware|::return_to_firmware(active_session, status),
            BootPhaseResult::RetryExhausted {{ session as exhausted }} ->
                halt_retry(exhausted),
        }}
    }}

    machine execute_boot_services(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        bs_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent
    ) -> BootPhaseResult
    {{
        transition |table_views|::view_boot_services_table(bs_extent) {{
            |layout|::AccessOutcome::Ready {{ view }} -> drive_exit(session, view),
            |layout|::AccessOutcome::Rejected {{ returned, reason }} -> BootPhaseResult::EarlyReturn {{
                session: session,
                status: |boot|::EFI_INVALID_PARAMETER,
            }},
        }}
    }}

    machine drive_exit(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        bs: @|tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable & |table_views|::EfiBootServicesTableProvenance
    ) -> BootPhaseResult
    {{
        let first_map: |handoff|::MemoryMapAcquireOutcome = |handoff|::acquire_memory_map(
            |handoff|::active_memory_allocation(@session),
            bs,
            0x100000 as address,
            4096u64
        );
        match first_map {{
            |handoff|::MemoryMapAcquireOutcome::Ready {{ snapshot }} -> {{
                let outcome: |handoff|::ExitBootServicesOutcome =
                    |handoff|::exit_boot_services(session, bs, snapshot);
                match outcome {{
                    |handoff|::ExitBootServicesOutcome::Exited {{ exited, snapshot as finalized, runtime }} ->
                        BootPhaseResult::Exited {{
                            exited: exited,
                            snapshot: finalized,
                            runtime: runtime,
                        }},
                    |handoff|::ExitBootServicesOutcome::Retry {{ session as retry_session, status }} -> {{
                        let _st: u64 = status;
                        // ExitRetry phase: all five Memory Allocation Services + fresh snapshot + retry_exit_boot_services.
                        mutable page_addr: u64 = 0u64;
                        mutable pool_addr: u64 = 0u64;
                        mutable map_size: u64 = 0u64;
                        mutable key: u64 = 0u64;
                        mutable desc_size: u64 = 0u64;
                        mutable desc_ver: u32 = 0u32;
                        let _a: u64 = |handoff|::allocate_pages(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            0u32,
                            2u32,
                            1u64,
                            @mutable page_addr
                        );
                        let _f: u64 = |handoff|::free_pages(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            page_addr,
                            1u64
                        );
                        let _ap: u64 = |handoff|::allocate_pool(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            2u32,
                            64u64,
                            @mutable pool_addr
                        );
                        let _fp: u64 = |handoff|::free_pool(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            pool_addr
                        );
                        let _m2: u64 = |handoff|::get_memory_map(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            @mutable map_size,
                            0u64,
                            @mutable key,
                            @mutable desc_size,
                            @mutable desc_ver
                        );
                        let retry_map: |handoff|::MemoryMapAcquireOutcome = |handoff|::acquire_memory_map(
                            |handoff|::retry_memory_allocation(@retry_session),
                            bs,
                            0x100000 as address,
                            4096u64
                        );
                        match retry_map {{
                            |handoff|::MemoryMapAcquireOutcome::Ready {{ snapshot as retry_snapshot }} -> {{
                                let retry_outcome: |handoff|::ExitBootServicesOutcome =
                                    |handoff|::retry_exit_boot_services(retry_session, bs, retry_snapshot);
                                match retry_outcome {{
                                    |handoff|::ExitBootServicesOutcome::Exited {{ exited, snapshot as finalized, runtime }} ->
                                        BootPhaseResult::Exited {{
                                            exited: exited,
                                            snapshot: finalized,
                                            runtime: runtime,
                                        }},
                                    |handoff|::ExitBootServicesOutcome::Retry {{ session as exhausted, status as _err }} ->
                                        BootPhaseResult::RetryExhausted {{ session: exhausted }},
                                }}
                            }},
                            |handoff|::MemoryMapAcquireOutcome::BufferTooSmall {{ required_size }} -> {{
                                let _req: u64 = required_size;
                                BootPhaseResult::RetryExhausted {{ session: retry_session }}
                            }},
                            |handoff|::MemoryMapAcquireOutcome::Failed {{ status as _err }} ->
                                BootPhaseResult::RetryExhausted {{ session: retry_session }},
                        }}
                    }},
                }}
            }},
            |handoff|::MemoryMapAcquireOutcome::BufferTooSmall {{ required_size }} -> {{
                let _req: u64 = required_size;
                BootPhaseResult::EarlyReturn {{
                    session: session,
                    status: |boot|::EFI_BUFFER_TOO_SMALL,
                }}
            }},
            |handoff|::MemoryMapAcquireOutcome::Failed {{ status }} ->
                BootPhaseResult::EarlyReturn {{
                    session: session,
                    status: status,
                }},
        }}
    }}
}}
"#
    );

    write_staged_project(dir, &configure, &main);

    // 1. Direct build to PE32+ image using real FunctionFieldBindings.
    let direct_dir = dir.join("direct");
    let direct = omega_cmd(dir)
        .args([
            "build",
            "--every-validator",
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&direct_dir)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        direct.status.success(),
        "real-FunctionFieldBinding UEFI handoff PE32+ build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&direct.stdout),
        String::from_utf8_lossy(&direct.stderr),
    );
    let direct_bytes = std::fs::read(direct_dir.join("omega-program.exe")).unwrap();
    check_pe32_plus_efi_image(&direct_bytes);

    // 2. Emit checked saved Psi artifact and verify retained UEFI boundary declarations.
    let psi_path = dir.join("handoff.psi");
    let emitted = omega_cmd(dir)
        .args(["--target", "uefi_x86_64", "--emit-psi"])
        .arg(&psi_path)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        emitted.status.success(),
        "UEFI handoff --emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emitted.stdout),
        String::from_utf8_lossy(&emitted.stderr),
    );
    let stdout = String::from_utf8(emitted.stdout).unwrap();
    let manifest = stdout
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("emit-psi must report manifest digest");
    let artifact = CanonicalTerminalArtifact::from_bytes(&std::fs::read(&psi_path).unwrap())
        .expect("saved UEFI handoff Psi artifact must reopen cleanly");
    let module = artifact.semantic_module();
    let runtime_domain = module
        .types
        .structural_domains
        .iter()
        .find(|domain| {
            module
                .identities
                .text(domain.identity)
                .is_some_and(|name| name.contains("EfiRuntimeServicesFirmwareTable"))
        })
        .expect("runtime table domain");
    let runtime_policy = runtime_domain
        .access_policy
        .as_ref()
        .expect("runtime field rules");
    assert_eq!(runtime_policy.observations.len(), 14);
    for ((_, path), demand) in &runtime_policy.observations {
        assert!(matches!(
            path.as_deref(),
            Some([terminal_psi::StructuralPathSegment::Field(_)])
        ));
        let (observation, _) = demand.expect("read-only runtime field");
        assert_eq!(
            observation,
            access_vocabulary::ObservationDemand::Stable {
                read: true,
                take: false,
                write: false,
                swap: false,
            }
        );
    }
    // A boundary taking the whole shared table cannot assume that every
    // field remains readable after narrowing even one observation.
    terminal_semantics::structural_qualifications::validate(module).unwrap();
    let mut narrowed = module.clone();
    let restricted = narrowed
        .types
        .structural_domains
        .iter_mut()
        .find(|domain| domain.id == runtime_domain.id)
        .unwrap();
    restricted.access_policy.as_mut().unwrap().observations[0].1 = None;
    assert!(terminal_semantics::structural_qualifications::validate(&narrowed).is_err());
    // An access-only domain may narrow the borrowed Ready referent. It
    // cannot also issue an authority seal or assert facts about the bytes.
    let (plan, policy) = module
        .access
        .access_lifecycle_plans
        .iter()
        .find_map(|plan| {
            let terminal_semantics::AccessResultContract::View { result, .. } =
                terminal_semantics::access_result_contract(module, plan).ok()?
            else {
                return None;
            };
            Some((plan, result.projected_qualifications.first()?.domain))
        })
        .expect("firmware handoff must retain the table view's access policy");
    for restrict_issuance in [true, false] {
        let mut changed = module.clone();
        let domain = changed
            .types
            .structural_domains
            .iter_mut()
            .find(|domain| domain.id == policy)
            .unwrap();
        if restrict_issuance {
            domain.establishment_routes = Some(Vec::new());
        } else {
            domain.predicate.as_mut().unwrap().proposition =
                semantic_vocabulary::Proposition::Falsehood;
        }
        assert!(matches!(
            terminal_semantics::access_result_contract(&changed, plan),
            Err("borrowed placement must not manufacture returned storage or qualifications")
        ));
    }
    let boundary_names: Vec<&str> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|boundary| module.identities.text(boundary.identity))
        .collect();
    for expected_slot in [
        "UefiBootServices::get_memory_map",
        "UefiBootServices::allocate_pages",
        "UefiBootServices::free_pages",
        "UefiBootServices::allocate_pool",
        "UefiBootServices::free_pool",
        "UefiExitBootServicesLeaf::exit_boot_services",
        "UefiRuntimeServicesLeaf::set_virtual_address_map",
    ] {
        assert!(
            boundary_names
                .iter()
                .any(|name| name.contains(expected_slot)),
            "saved Psi artifact missing UEFI boundary `{expected_slot}`: {boundary_names:?}"
        );
    }

    // 3. Replaying saved Psi without a reviewed host package lock must refuse
    //    because target-neutral Psi does not forge native FunctionFieldBindings.
    let unapproved_dir = dir.join("unapproved");
    let unapproved = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(dir)
        .env("OMEGA_LIBRARY_ROOT", dir.join("absent-library"))
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null())
        .args([
            "--trusted-artifact",
            manifest,
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&unapproved_dir)
        .arg(&psi_path)
        .output()
        .unwrap();
    assert!(
        !unapproved.status.success(),
        "saved-Psi replay without reviewed host lock must refuse missing FunctionFieldBindings"
    );
    assert!(
        String::from_utf8_lossy(&unapproved.stderr).contains("has no provider on target"),
        "expected missing-provider refusal without host lock:\n{}",
        String::from_utf8_lossy(&unapproved.stderr)
    );

    // 4. Confirm deterministic PE32+ emission across a fresh direct build.
    let repeat_dir = dir.join("repeat");
    let repeat = omega_cmd(dir)
        .args([
            "build",
            "--every-validator",
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&repeat_dir)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        repeat.status.success(),
        "repeat UEFI handoff PE32+ build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&repeat.stdout),
        String::from_utf8_lossy(&repeat.stderr),
    );
    let repeat_bytes = std::fs::read(repeat_dir.join("omega-program.exe")).unwrap();
    assert_eq!(
        direct_bytes, repeat_bytes,
        "UEFI handoff PE32+ build must be byte-identical across repeated builds"
    );
}

#[test]
fn uefi_physical_entry_rejects_binding_both_program_entry_and_physical_entry() {
    let temp = TempDir::new("uefi-phys");
    let dir = temp.path();

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_both_slots" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {omega}/language/core/memory/extent.omg as storage;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

public machine semantic_entry(
    image: |storage|::Extent in |storage|::Extent::Granted,
    initial_storage: |storage|::Extent in |storage|::Extent::Granted
) terminates? {
    transition { _ -> retain(image, initial_storage) }
    machine retain(
        image: |storage|::Extent in |storage|::Extent::Granted,
        initial_storage: |storage|::Extent in |storage|::Extent::Granted
    ) terminates? {
        transition { _ -> retain(image, initial_storage) }
    }
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, 0u64)
}
"#;

    write_project(dir, build, main);

    let output = omega_cmd(dir)
        .args(["--check", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "binding both ProgramEntry and PhysicalEntry must be refused"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("mutually exclusive"),
        "expected mutual-exclusivity diagnostic, got:\n{stderr}"
    );
}

#[test]
fn uefi_physical_entry_negative_twins_enforce_session_phases_provenance_and_closed_issuance() {
    let single_stage_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_neg" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let staged_configure = shared_handoff_configure("uefi_neg", false);

    // (name, needs_staged_configure, expected_diagnostic_fragment, main_source)
    let cases: &[(&str, bool, &str, String)] = &[
        (
            "forge_efi_return_pre_exit_return",
            false,
            "PreExitReturn",
            r#"use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let raw_session: |session|::EfiBootSession = session as - |session|::EfiBootSession::Active;
    let { image_handle } = raw_session;
    let _h: u64 = image_handle;
    |session|::EfiReturn { status: 0u64 } as + |session|::EfiReturn::PreExitReturn
}
"#
            .to_string(),
        ),
        (
            "forge_efi_boot_session_active",
            false,
            "Active",
            r#"use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let fake: |session|::EfiBootSession in |session|::EfiBootSession::Active =
        |session|::EfiBootSession { image_handle: 0x1000u64 } as + |session|::EfiBootSession::Active;
    let _r: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn =
        |firmware|::return_to_firmware(fake, 0u64);
    |firmware|::return_to_firmware(session, 0u64)
}
"#
            .to_string(),
        ),
        (
            "leak_linear_efi_boot_session",
            false,
            "linear",
            r#"use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let _h: u64 = session.image_handle;
    |session|::EfiReturn { status: 0u64 } as + |session|::EfiReturn::PreExitReturn
}
"#
            .to_string(),
        ),
        (
            "wrong_signature_returns_unit",
            false,
            "uefi_x86_64::PhysicalEntry",
            r#"use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) {
    let _bs: u64 = system_table.boot_services;
    let _r: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn =
        |firmware|::return_to_firmware(session, 0u64);
}
"#
            .to_string(),
        ),
        (
            "direct_call_package_private_exit_boot_services_leaf",
            true,
            "private machine of another package",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |table_views|::EfiSystemTableExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    match system_table.boot_services != 0u64 {{
        true -> bypass(session, system_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}
    machine bypass(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    requires system_table.boot_services != 0u64
    crashes? Trap crashes? Abort
    {{
        let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
            |table_views|::boot_services_extent(@session, system_table);
        let _status: u64 = call_private(@bs_extent, session.image_handle);
        |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);
        |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
    }}
    machine call_private(
        bs_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent,
        handle: u64
    ) -> u64 {{
        transition |table_views|::view_boot_services_table(bs_extent) {{
            |layout|::AccessOutcome::Ready {{ view }} ->
                |handoff|::UefiExitBootServicesLeaf::exit_boot_services(view, handle, 0u64),
            |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (|boot|::EFI_INVALID_PARAMETER),
        }}
    }}
}}
"#
            ),
        ),
        (
            "direct_call_package_private_runtime_services_leaf",
            true,
            "private machine of another package",
            format!(
                r#"{SHARED_PROVIDERS}
machine call_private_rt(
    rt_extent: @|extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent
) -> u64
reaches |boot|::UefiRuntimeServices
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
{{
    transition |handoff|::view_post_exit_runtime_services_table(rt_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} ->
            |handoff|::UefiRuntimeServicesLeaf::set_virtual_address_map(view, 40u64, 40u64, 1u32, 0x100000u64),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (|boot|::EFI_INVALID_PARAMETER),
    }}
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "unprovenanced_view_extent_rejected_by_boot_services",
            true,
            "EfiBootServicesTableProvenance",
            format!(
                r#"use {{omega}}/language/core/memory/access.omg as access;
{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |extent|::ExtentRootProvider
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    let raw_extent: |extent|::Extent in |extent|::Extent::Granted =
        |extent|::ExtentRootProvider::grant(|extent|::Extent {{
            base: system_table.boot_services as address,
            length: |tables|::EFI_BOOT_SERVICES_TABLE_BYTES,
        }}) as + |extent|::Extent::Granted;
    let _s: u64 = call_unprovenanced(@raw_extent);
    let raw: |extent|::Extent = raw_extent as - |extent|::Extent::Granted;
    let {{ base, length }} = raw;
    let _b: address = base;
    let _l: u64 = length;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)

    machine call_unprovenanced(
        raw_extent: @|extent|::Extent in |extent|::Extent::Granted
    ) -> u64 {{
        transition |access|::view_extent::<
            |tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable,
            |table_views|::EfiFirmwareTableRole
        >(raw_extent) {{
            |layout|::AccessOutcome::Ready {{ view }} -> {{
                mutable map_size: u64 = 0u64;
                mutable key: u64 = 0u64;
                mutable desc_size: u64 = 0u64;
                mutable desc_ver: u32 = 0u32;
                |boot|::UefiBootServices::get_memory_map(
                    view,
                    @mutable map_size,
                    0u64,
                    @mutable key,
                    @mutable desc_size,
                    @mutable desc_ver
                )
            }},
            |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (|boot|::EFI_INVALID_PARAMETER),
        }}
    }}
}}
"#
            ),
        ),
        (
            "forge_boot_services_table_provenance",
            true,
            "EfiBootServicesTableProvenance",
            format!(
                r#"use {{omega}}/language/core/memory/access.omg as access;
{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
invokes |extent|::ExtentRootProvider
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    let raw_extent: |extent|::Extent in |extent|::Extent::Granted =
        |extent|::ExtentRootProvider::grant(|extent|::Extent {{
            base: system_table.boot_services as address,
            length: |tables|::EFI_BOOT_SERVICES_TABLE_BYTES,
        }}) as + |extent|::Extent::Granted;
    let _ok: bool8 = forge_view(@raw_extent);
    let raw: |extent|::Extent = raw_extent as - |extent|::Extent::Granted;
    let {{ base, length }} = raw;
    let _b: address = base;
    let _l: u64 = length;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)

    machine forge_view(
        raw_extent: @|extent|::Extent in |extent|::Extent::Granted
    ) -> bool8 {{
        transition |access|::view_extent::<
            |tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable,
            |table_views|::EfiFirmwareTableRole
        >(raw_extent) {{
            |layout|::AccessOutcome::Ready {{ view }} -> {{
                let _forged: @|tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable & |table_views|::EfiBootServicesTableProvenance =
                    view as = |table_views|::EfiBootServicesFirmwareTable + |table_views|::EfiBootServicesTableProvenance;
                true
            }},
            |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false),
        }}
    }}
}}
"#
            ),
        ),
        (
            "forge_memory_map_snapshot_acquired",
            true,
            "Acquired",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    let fake: |handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Acquired =
        |handoff|::EfiMemoryMapSnapshot {{
            buffer_base: 0x100000 as address,
            buffer_capacity: 4096u64,
            map_size: 40u64,
            map_key: 7u64,
            descriptor_size: 40u64,
            descriptor_version: 1u32,
        }} as + |handoff|::EfiMemoryMapSnapshot::Acquired;
    |handoff|::retire_memory_map_snapshot(fake);
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "forge_memory_map_snapshot_finalized",
            true,
            "Finalized",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    let fake: |handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Finalized =
        |handoff|::EfiMemoryMapSnapshot {{
            buffer_base: 0x100000 as address,
            buffer_capacity: 4096u64,
            map_size: 40u64,
            map_key: 7u64,
            descriptor_size: 40u64,
            descriptor_version: 1u32,
        }} as + |handoff|::EfiMemoryMapSnapshot::Finalized;
    |handoff|::retire_finalized_memory_map_snapshot(fake);
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "forge_boot_services_table_extent",
            true,
            "EfiBootServicesTableExtent",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
invokes |extent|::ExtentRootProvider
crashes? Trap crashes? Abort
{{
    let granted: |extent|::Extent in |extent|::Extent::Granted =
        |extent|::ExtentRootProvider::grant(|extent|::Extent {{
            base: system_table.boot_services as address,
            length: |tables|::EFI_BOOT_SERVICES_TABLE_BYTES,
        }}) as + |extent|::Extent::Granted;
    let forged: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
        granted as = |extent|::Extent::Granted + |table_views|::EfiBootServicesTableExtent;
    |table_views|::EfiSystemTableExtents::release_boot_services_extent(forged);
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "missing_nonzero_guard_boot_services_extent",
            true,
            "boot_services",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
invokes |table_views|::EfiSystemTableExtents
crashes? Trap crashes? Abort
{{
    let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
        |table_views|::boot_services_extent(@session, system_table);
    |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "wrong_table_extent_domain_for_view",
            true,
            "EfiBootServicesTableExtent",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
invokes |table_views|::EfiSystemTableExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    match system_table.console_out != 0u64 {{
        true -> bad_view(session, system_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}
    machine bad_view(
        session: |session|::EfiBootSession in |session|::EfiBootSession::Active,
        system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
    ) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    requires system_table.console_out != 0u64
    crashes? Trap crashes? Abort
    {{
        let con_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent =
            |table_views|::console_out_extent(@session, system_table);
        let _outcome: |layout|::AccessOutcome<
            @|tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable & |table_views|::EfiBootServicesTableProvenance,
            |layout|::AccessBorrowReturn,
            |layout|::AccessInitializationFailure
        > = |table_views|::view_boot_services_table(@con_extent);
        |table_views|::EfiSystemTableExtents::release_console_out_extent(con_extent);
        |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
    }}
}}
"#
            ),
        ),
        (
            "return_to_firmware_in_exit_retry",
            true,
            "Active",
            format!(
                r#"{SHARED_PROVIDERS}
machine bad_return(
    retry_session: |session|::EfiBootSession in |handoff|::ExitRetry,
    status: u64
) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    |firmware|::return_to_firmware(retry_session, status)
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "active_only_protocol_in_exit_retry",
            true,
            "Active",
            format!(
                r#"{SHARED_PROVIDERS}
machine active_only<'p>(session: @'p |session|::EfiBootSession in |session|::EfiBootSession::Active) {{
    let _h: u64 = session.image_handle;
}}

machine bad_active_call(
    retry_session: |session|::EfiBootSession in |handoff|::ExitRetry
) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
terminates?
{{
    active_only(@retry_session);
    transition {{ _ -> halt_retry(retry_session) }}
    machine halt_retry(session: |session|::EfiBootSession in |handoff|::ExitRetry)
        -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    terminates? {{
        transition {{ _ -> halt_retry(session) }}
    }}
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "boot_services_extent_in_exit_retry",
            true,
            "Active",
            format!(
                r#"{SHARED_PROVIDERS}
machine bad_bs_extent(
    retry_session: |session|::EfiBootSession in |handoff|::ExitRetry,
    system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
) -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
requires system_table.boot_services != 0u64
invokes |table_views|::EfiSystemTableExtents
crashes? Trap crashes? Abort
terminates?
{{
    let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
        |table_views|::boot_services_extent(@retry_session, system_table);
    |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);
    transition {{ _ -> halt_retry(retry_session) }}
    machine halt_retry(session: |session|::EfiBootSession in |handoff|::ExitRetry)
        -> |session|::EfiReturn in |session|::EfiReturn::PreExitReturn
    terminates? {{
        transition {{ _ -> halt_retry(session) }}
    }}
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "claim_post_exit_ram_with_unfinalized_snapshot",
            true,
            "Finalized",
            format!(
                r#"{SHARED_PROVIDERS}
machine bad_ram_claim(
    exited: @|session|::BootServicesExited in |handoff|::Exited,
    snapshot: @|handoff|::EfiMemoryMapSnapshot in |handoff|::EfiMemoryMapSnapshot::Acquired
)
requires 0u64 < snapshot.map_size / snapshot.descriptor_size
invokes |handoff|::EfiPostExitRamProvider
crashes? Trap crashes? Abort
{{
    let ram: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRam =
        |handoff|::claim_post_exit_ram_extent(exited, snapshot, 0u64);
    |handoff|::EfiPostExitRamProvider::release_ram_extent(ram);
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "forge_post_exit_ram_extent",
            true,
            "EfiPostExitRam",
            format!(
                r#"{SHARED_PROVIDERS}
public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
invokes |extent|::ExtentRootProvider
invokes |handoff|::EfiPostExitRamProvider
crashes? Trap crashes? Abort
{{
    let _bs: u64 = system_table.boot_services;
    let granted: |extent|::Extent in |extent|::Extent::Granted =
        |extent|::ExtentRootProvider::grant(|extent|::Extent {{
            base: 0x200000 as address,
            length: 4096u64,
        }}) as + |extent|::Extent::Granted;
    let forged: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRam =
        granted as = |extent|::Extent::Granted + |handoff|::EfiPostExitRam;
    |handoff|::EfiPostExitRamProvider::release_ram_extent(forged);
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "double_set_virtual_address_map_linear_consumed",
            true,
            "transferred or consumed",
            format!(
                r#"{SHARED_PROVIDERS}
machine bad_double_relocate(
    runtime: |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode,
    system_table: @|tables|::EfiSystemTable in |session|::FirmwareArrival
)
requires system_table.runtime_services != 0u64
reaches |boot|::UefiRuntimeServices
invokes |handoff|::EfiPostExitRuntimeExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    let rt1: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent =
        |handoff|::post_exit_runtime_services_extent(@runtime, system_table);
    let rt2: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent =
        |handoff|::post_exit_runtime_services_extent(@runtime, system_table);
    match |handoff|::set_virtual_address_map(runtime, rt1, 40u64, 40u64, 1u32, 0x100000u64) {{
        |handoff|::SetVirtualAddressMapOutcome::VirtualMapped {{ virtual_session }} ->
            |handoff|::retire_virtual_runtime_session(virtual_session),
        |handoff|::SetVirtualAddressMapOutcome::Failed {{ status }} -> {{ let _s: u64 = status; }},
    }};
    match |handoff|::set_virtual_address_map(runtime, rt2, 40u64, 40u64, 1u32, 0x100000u64) {{
        |handoff|::SetVirtualAddressMapOutcome::VirtualMapped {{ virtual_session }} ->
            |handoff|::retire_virtual_runtime_session(virtual_session),
        |handoff|::SetVirtualAddressMapOutcome::Failed {{ status }} -> {{ let _s: u64 = status; }},
    }};
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
        (
            "post_exit_system_table_borrow_across_set_virtual_address_map",
            true,
            "borrow",
            format!(
                r#"{SHARED_PROVIDERS}
machine bad_borrow_across_relocate<'st>(
    runtime: |session|::EfiRuntimeServicesSession in |handoff|::PhysicalMode,
    system_table: @'st |tables|::EfiSystemTable in |session|::FirmwareArrival
)
requires system_table.runtime_services != 0u64
reaches |boot|::UefiRuntimeServices
invokes |handoff|::EfiPostExitRuntimeExtents
invokes |layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>
crashes? Trap crashes? Abort
{{
    let anchored: |handoff|::EfiPostExitSystemTable =
        |handoff|::post_exit_system_table(@runtime, system_table);
    let rt_extent: |extent|::Extent in |extent|::Extent::Granted & |handoff|::EfiPostExitRuntimeServicesTableExtent =
        |handoff|::post_exit_runtime_services_extent(@runtime, anchored.system_table);
    match |handoff|::set_virtual_address_map(runtime, rt_extent, 40u64, 40u64, 1u32, 0x100000u64) {{
        |handoff|::SetVirtualAddressMapOutcome::VirtualMapped {{ virtual_session }} ->
            |handoff|::retire_virtual_runtime_session(virtual_session),
        |handoff|::SetVirtualAddressMapOutcome::Failed {{ status }} -> {{ let _s: u64 = status; }},
    }};
    let _stale_ptr: u64 = |handoff|::post_exit_system_table_runtime_services(@anchored);
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
{{
    let _bs: u64 = system_table.boot_services;
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
}}
"#
            ),
        ),
    ];

    for (name, staged, expected, main) in cases {
        let temp = TempDir::new("uefi-phys-neg");
        if *staged {
            write_staged_project(temp.path(), &staged_configure, main);
        } else {
            write_project(temp.path(), single_stage_build, main);
        }
        let output = omega_cmd(temp.path())
            .args(["--check", "--target", "uefi_x86_64", "build.omg"])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "negative twin `{name}` unexpectedly passed:\nstdout:\n{}\nstderr:\n{stderr}",
            String::from_utf8_lossy(&output.stdout),
        );
        assert!(
            !stderr.contains("CallableFormationDefect")
                && !stderr.contains("has no supplied source"),
            "negative twin `{name}` failed for an unintended harness/internal reason:\n{stderr}",
        );
        assert!(
            stderr.contains(expected),
            "negative twin `{name}` did not report expected `{expected}` refusal:\n{stderr}",
        );
    }
}

#[test]
fn uefi_physical_entry_admits_fxsave64_fxrstor64_extended_state() {
    let temp = TempDir::new("uefi-phys-fx");
    let dir = temp.path();

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_fx_state" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {omega}/language/core/memory/layout.omg;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

data FxSaveArea {
    bytes: [u8; 512];
}

data FxSaveStorage = |layout|::LayoutStorage<FxSaveArea, FxSaveAreaLayout>;

FxSaveAreaLayout satisfies |layout|::Layout<FxSaveArea> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        |layout|::LayoutPlan {
            entries: entries,
            entry_count: 1,
            size_fixed: 512,
            size_is_dynamic: false,
            align: 16,
        }
    }
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    mutable saved: FxSaveStorage;
    round_trip(@mutable saved);
    let status: u64 = match saved.bytes[0] != 0u8 || saved.bytes[1] != 0u8 {
        true -> 0u64,
        false -> 1u64,
    };
    |firmware|::return_to_firmware(session, status)
    asm machine round_trip(saved: @mutable FxSaveStorage) {
        fxsave64 @mutable saved.bytes;
        fxrstor64 @saved.bytes;
        ret;
    }
}
"#;

    write_project(dir, build, main);
    let out_dir = dir.join("out");
    let output = omega_cmd(dir)
        .args([
            "build",
            "--every-validator",
            "--target",
            "uefi_x86_64",
            "--build-dir",
            out_dir.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "UEFI PhysicalEntry with fxsave64/fxrstor64 failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let exe = std::fs::read(out_dir.join("omega-program.exe")).unwrap();
    check_pe32_plus_efi_image(&exe);
    for (from, to, expected) in [
        ("align: 16", "align: 8", "16-byte"),
        ("fxsave64 @mutable", "fxsave64 @", "fxsave64 requires"),
        ("fxrstor64 @", "fxrstor64 @write ", "fxrstor64 requires"),
    ] {
        write_project(dir, build, &main.replace(from, to));
        let output = omega_cmd(dir)
            .args([
                "build",
                "--every-validator",
                "--target",
                "uefi_x86_64",
                "--build-dir",
                "invalid",
                "build.omg",
            ])
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && report.contains(expected),
            "{to}: {report}"
        );
        assert!(!dir.join("invalid/omega-program.exe").exists());
    }
}

#[test]
fn uefi_physical_entry_emits_full_context_iretq_and_sysretq_with_checked_terminator_custody() {
    let temp = TempDir::new("uefi-phys-full-context-exit");
    let dir = temp.path();

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_full_context_exits" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/types/never.omg;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

asm machine syscall_entry_stub(user_rip: u64, user_flags: u64, user_rsp: u64)
requires user_rip <= 140737488355327u64
    && user_flags == 514u64
    && user_rsp <= 140737488355327u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    swapgs;
    wrmsr 3221225601, 5348058917240832;
    wrmsr 3221225602, 18446603336221196288;
    swapgs;
    sysretq user_rip, user_flags;
}

machine exit_trap_full_context()
ensures false
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let gprs: [u64; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    resume(@gprs);
    asm machine resume(values: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false {
        iretq 4096u64, 27u64, 514u64, 65536u64, 35u64, @values;
    }
}

machine exit_syscall_full_context()
ensures false
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let gprs: [u64; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    resume(@gprs);
    asm machine resume(values: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry_stub;
        sysretq 4096u64, 514u64, 65536u64, @values;
    }
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let bs: u64 = system_table.boot_services;
    let ret: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn =
        |firmware|::return_to_firmware(session, 0u64);
    transition bs == 1u64 {
        true -> do_trap(ret),
        false -> check_sys(ret, bs),
    }

    machine do_trap(
        ret: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
    ) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    {
        exit_trap_full_context();
        ret
    }

    machine check_sys(
        ret: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn,
        bs: u64
    ) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    {
        transition bs == 2u64 {
            true -> do_sys(ret),
            false -> finish(ret),
        }

        machine do_sys(
            ret: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
        ) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
        reaches |assembly|::MachineControl + |assembly|::InterruptControl
        {
            exit_syscall_full_context();
            ret
        }

        machine finish(
            ret: |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
        ) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
        {
            ret
        }
    }
}
"#;

    write_project(dir, build, main);
    let out_dir = dir.join("out");
    let output = omega_cmd(dir)
        .args([
            "build",
            "--every-validator",
            "--target",
            "uefi_x86_64",
            "--build-dir",
            out_dir.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "UEFI PhysicalEntry with reachable full-context iretq/sysretq failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let exe = std::fs::read(out_dir.join("omega-program.exe")).unwrap();
    check_pe32_plus_efi_image(&exe);

    // Follow every direct `CALL rel32` (`0xe8`) in the PE32+ image to confirm
    // the full-context `iretq` (`48 CF`), `sysretq` (`48 0F 07`), and `swapgs`
    // (`0F 01 F8`) bodies remain reachable rather than being dead-stripped.
    let called_bodies: Vec<&[u8]> = exe
        .windows(5)
        .enumerate()
        .filter_map(|(offset, call)| {
            if call[0] != 0xe8 {
                return None;
            }
            let displacement = i32::from_le_bytes(call[1..].try_into().unwrap());
            let start = (offset + 5).checked_add_signed(displacement as isize)?;
            exe.get(start..)
        })
        .collect();
    assert!(
        called_bodies.iter().any(|body| {
            body.get(..1024)
                .unwrap_or(body)
                .windows(2)
                .any(|w| w == [0x48, 0xcf])
        }),
        "expected a direct CALL target emitting full-context `iretq` (`48 CF`)"
    );
    assert!(
        called_bodies.iter().any(|body| {
            body.get(..1024)
                .unwrap_or(body)
                .windows(3)
                .any(|w| w == [0x48, 0x0f, 0x07])
        }),
        "expected a direct CALL target emitting full-context `sysretq` (`48 0F 07`)"
    );
    assert!(
        exe.windows(3).any(|w| w == [0x0f, 0x01, 0xf8]),
        "expected emitted PE32+ image to retain exact-control `swapgs` (`0F 01 F8`) in `syscall_entry_stub`"
    );
}
