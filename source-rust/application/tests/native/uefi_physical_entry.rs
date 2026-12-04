//! End-to-end tests for `uefi_x86_64::PhysicalEntry` and the three-state linear
//! `EfiBootSession` (`Active`, `ExitRetry`, `Exited`) + `EfiReturn::PreExitReturn`
//! contract (`source/library/system/uefi_x86_64_entry.omg`).
//!
//! Verifies:
//! 1. Direct freestanding `Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main)`
//!    without any `UefiPhysicalEntry` adapter or `ProgramStorageEntry`, allowing
//!    ordinary `reaches` and `terminates?`, emitting valid PE32+ (subsystem 10),
//!    and replaying byte-identically from saved Psi without source.
//! 2. Full three-state linear session lifecycle (`Active` -> `ExitRetry` -> `Exited`)
//!    with `ExitRetry`-permitted Memory Allocation Services (`get_memory_map`,
//!    `allocate_pages`, `free_pages`, `allocate_pool`, `free_pool`) and
//!    `SystemTable.boot_services` projection under provider-owned views.
//! 3. Compile-time negative twins: mutually exclusive `ProgramEntry` + `PhysicalEntry`,
//!    `return_to_firmware` in `ExitRetry`, `Active`-only protocol in `ExitRetry`,
//!    forging `EfiBootSession::Active` / `EfiReturn::PreExitReturn`, leaking linear
//!    `EfiBootSession`, and wrong `efi_main` signature.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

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

#[test]
fn uefi_physical_entry_emits_pe32_plus_allows_ordinary_reaches_and_replays_from_saved_psi() {
    let temp = TempDir::new("uefi-phys-direct");
    let dir = temp.path();

    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/program_image.omg as program_image;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_direct_loader" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::select_provider::<|program_image|::ProgramImage, |program_image|::ProgramImageNativeProvider>(builder, uefi_x86_64);
    Build::select_provider::<|app|::LoaderTelemetry, |app|::NoopTelemetry>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {omega}/language/core/program_image.omg as program_image;
use {system}/uefi_x86_64_entry.omg as firmware;
use {system}/uefi_x86_64_handoff.omg as boot;
use {system}/uefi_x86_64_integrity.omg as integrity;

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
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |program_image|::ProgramImage + LoaderTelemetry
invokes |program_image|::ProgramImage
invokes LoaderTelemetry
terminates?
{
    let suffix: address = |program_image|::ProgramImage::retained_suffix_start();
    LoaderTelemetry::record(suffix);
    match |integrity|::validate_system_table(system_table as - |firmware|::FirmwareArrival, 0x00020000u32)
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
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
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
fn uefi_physical_entry_three_state_session_and_boot_services_view_projection() {
    let temp = TempDir::new("uefi-phys");
    let dir = temp.path();

    let configure = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/uefi_x86_64_handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_session_lifecycle" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 1] = [
        Build::service::<|boot|::UefiBootServices>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::select_provider::<|app|::EfiSystemTableBootServices, |app|::MockBootServicesView>(builder, uefi_x86_64);
    Build::select_provider::<|app|::BootConsoleProtocol, |app|::MockBootConsole>(builder, uefi_x86_64);
    Build::select_provider::<|boot|::UefiBootServices, |app|::MockBootServices>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let main = r#"use {system}/uefi_x86_64_entry.omg as firmware;
use {system}/uefi_x86_64_handoff.omg as boot;
use {system}/uefi_x86_64_integrity.omg as integrity;

// Concrete test of `SystemTable.boot_services` projection under
// `foreign_storage.md#provider-owned-views-and-completion`: a Build-admitted
// boundary trait gated on `@'s EfiBootSession in Active` turns the inert
// `system_table.boot_services` field into a checked `@'st EfiBootServicesTable`
// tied to the `system_table` borrow so `session` can move into `exit_boot_services`
// and `bs` remains usable across `ExitRetry`.
public boundary trait EfiSystemTableBootServices {
    machine boot_services<'s, 'st>(
        session: @'s |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @'st |firmware|::EfiSystemTable in |firmware|::FirmwareArrival,
        backing: @'st |firmware|::EfiBootServicesTable
    ) -> @'st |firmware|::EfiBootServicesTable
        requires system_table.boot_services != 0u64
        reaches |boot|::UefiBootServices;
}

// Ordinary package-authored boot-phase protocol gated on `@'p EfiBootSession in Active`.
public boundary trait BootConsoleProtocol {
    machine write_marker<'p>(
        session: @'p |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        code: u64
    ) reaches |boot|::UefiBootServices;
}

public MockBootServicesView satisfies EfiSystemTableBootServices {
    machine boot_services<'s, 'st>(
        session: @'s |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @'st |firmware|::EfiSystemTable in |firmware|::FirmwareArrival,
        backing: @'st |firmware|::EfiBootServicesTable
    ) -> @'st |firmware|::EfiBootServicesTable
        requires system_table.boot_services != 0u64
        reaches |boot|::UefiBootServices
    {
        let _h: u64 = session.image_handle;
        let _bs: u64 = system_table.boot_services;
        backing
    }
}

public MockBootConsole satisfies BootConsoleProtocol {
    machine write_marker<'p>(
        session: @'p |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        code: u64
    ) reaches |boot|::UefiBootServices {
        let _h: u64 = session.image_handle;
        let _c: u64 = code;
    }
}

public MockBootServices satisfies |boot|::UefiBootServices {
    machine allocate_pages(this: @|firmware|::EfiBootServicesTable, allocate_type: u32, memory_type: u32, pages: u64, memory: @mutable u64) -> u64 reaches |boot|::UefiBootServices {
        let _a: u32 = allocate_type;
        let _m: u32 = memory_type;
        let _p: u64 = pages;
        let _t: address = this.allocate_pages;
        $memory = 0x100000u64;
        |boot|::EFI_SUCCESS
    }
    machine free_pages(this: @|firmware|::EfiBootServicesTable, memory: u64, pages: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.free_pages;
        let _m: u64 = memory;
        let _p: u64 = pages;
        |boot|::EFI_SUCCESS
    }
    machine get_memory_map(this: @|firmware|::EfiBootServicesTable, map_size: @mutable u64, map: u64, key: @mutable u64, descriptor_size: @mutable u64, descriptor_version: @mutable u32) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.get_memory_map;
        let _m: u64 = map;
        $map_size = 40u64;
        $key = 7u64;
        $descriptor_size = 40u64;
        $descriptor_version = 1u32;
        |boot|::EFI_SUCCESS
    }
    machine allocate_pool(this: @|firmware|::EfiBootServicesTable, pool_type: u32, size: u64, buffer: @mutable u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.allocate_pool;
        let _pt: u32 = pool_type;
        let _s: u64 = size;
        $buffer = 0x200000u64;
        |boot|::EFI_SUCCESS
    }
    machine free_pool(this: @|firmware|::EfiBootServicesTable, buffer: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.free_pool;
        let _b: u64 = buffer;
        |boot|::EFI_SUCCESS
    }
    machine exit_boot_services(this: @|firmware|::EfiBootServicesTable, image: u64, map_key: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.exit_boot_services;
        let _i: u64 = image;
        match map_key == 7u64 {
            true -> |boot|::EFI_SUCCESS,
            false -> |boot|::EFI_INVALID_PARAMETER,
        }
    }
}

machine kernel_main(exited: |firmware|::BootServicesExited in |firmware|::BootServicesExited::Exited)
    -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
terminates?
{
    transition { _ -> halt(exited) }
    machine halt(exited: |firmware|::BootServicesExited in |firmware|::BootServicesExited::Exited)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates?
    {
        transition { _ -> halt(exited) }
    }
}

machine halt_retry(session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry)
    -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
terminates?
{
    transition { _ -> halt_retry(session) }
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes EfiSystemTableBootServices
invokes BootConsoleProtocol
invokes |boot|::UefiBootServices
terminates?
{
    let mutable mock_table: |firmware|::EfiBootServicesTable;
    match |integrity|::validate_system_table(system_table as - |firmware|::FirmwareArrival, 0x00020000u32)
        && system_table.boot_services != 0u64 {
        true -> {
            let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                run_handoff(session, system_table, @mock_table);
            res
        },
        false -> {
            let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER);
            res
        },
    }

    machine run_handoff(
        session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival,
        backing: @|firmware|::EfiBootServicesTable
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    requires system_table.boot_services != 0u64
    terminates?
    {
        // Active phase: boot-phase protocol + Boot Services projection + Memory Allocation Services.
        BootConsoleProtocol::write_marker(@session, 1u64);
        let bs: @|firmware|::EfiBootServicesTable =
            EfiSystemTableBootServices::boot_services(@session, system_table, backing);
        let mutable map_size: u64 = 0u64;
        let mutable key: u64 = 0u64;
        let mutable desc_size: u64 = 0u64;
        let mutable desc_ver: u32 = 0u32;
        let _s1: u64 = |firmware|::get_memory_map(
            |firmware|::active_memory_allocation(@session),
            bs,
            @mutable map_size,
            0u64,
            @mutable key,
            @mutable desc_size,
            @mutable desc_ver
        );
        let outcome: |firmware|::ExitBootServicesOutcome =
            |firmware|::exit_boot_services(session, bs, key);
        match outcome {
            |firmware|::ExitBootServicesOutcome::Exited { exited } -> {
                let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                    kernel_main(exited);
                res
            },
            |firmware|::ExitBootServicesOutcome::Retry { session as retry_session, status } -> {
                let _st: u64 = status;
                // ExitRetry phase: all five Memory Allocation Services + retry_exit_boot_services permitted.
                let mutable page_addr: u64 = 0u64;
                let mutable pool_addr: u64 = 0u64;
                let _a: u64 = |firmware|::allocate_pages(
                    |firmware|::retry_memory_allocation(@retry_session),
                    bs,
                    0u32,
                    2u32,
                    1u64,
                    @mutable page_addr
                );
                let _f: u64 = |firmware|::free_pages(
                    |firmware|::retry_memory_allocation(@retry_session),
                    bs,
                    page_addr,
                    1u64
                );
                let _ap: u64 = |firmware|::allocate_pool(
                    |firmware|::retry_memory_allocation(@retry_session),
                    bs,
                    2u32,
                    64u64,
                    @mutable pool_addr
                );
                let _fp: u64 = |firmware|::free_pool(
                    |firmware|::retry_memory_allocation(@retry_session),
                    bs,
                    pool_addr
                );
                let _m2: u64 = |firmware|::get_memory_map(
                    |firmware|::retry_memory_allocation(@retry_session),
                    bs,
                    @mutable map_size,
                    0u64,
                    @mutable key,
                    @mutable desc_size,
                    @mutable desc_ver
                );
                let retry_outcome: |firmware|::ExitBootServicesOutcome =
                    |firmware|::retry_exit_boot_services(retry_session, bs, key);
                match retry_outcome {
                    |firmware|::ExitBootServicesOutcome::Exited { exited } -> {
                        let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                            kernel_main(exited);
                        res
                    },
                    |firmware|::ExitBootServicesOutcome::Retry { session as exhausted, status as _err } -> {
                        let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                            halt_retry(exhausted);
                        res
                    },
                }
            },
        }
    }
}
"#;

    write_staged_project(dir, configure, main);

    let output = omega_cmd(dir)
        .args(["--check", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "three-state EfiBootSession lifecycle check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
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

    let main = r#"use {omega}/language/core/extent.omg as storage;
use {system}/uefi_x86_64_entry.omg as firmware;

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
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn {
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
fn uefi_physical_entry_negative_twins_enforce_session_phases_and_closed_issuance() {
    let single_stage_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_neg" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let staged_configure = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/uefi_x86_64_handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_neg" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 1] = [
        Build::service::<|boot|::UefiBootServices>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    // (name, needs_staged_boot_services, expected_diagnostic_fragment, main_source)
    let cases: &[(&str, bool, &str, &str)] = &[
        (
            "return_to_firmware_in_exit_retry",
            true,
            "EfiBootSession::Active",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;
use {system}/uefi_x86_64_handoff.omg as boot;

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |boot|::UefiBootServices
terminates?
{
    let _bs: u64 = system_table.boot_services;
    let mutable mock_table: |firmware|::EfiBootServicesTable;
    let outcome: |firmware|::ExitBootServicesOutcome =
        |firmware|::exit_boot_services(session, @mock_table, 1u64);
    transition outcome {
        |firmware|::ExitBootServicesOutcome::Exited { exited } -> halt_exited(exited),
        |firmware|::ExitBootServicesOutcome::Retry { session as retry_session, status } ->
            bad_return(retry_session, status)
    }
    machine bad_return(
        retry_session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry,
        status: u64
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    {
        |firmware|::return_to_firmware(retry_session, status)
    }
    machine halt_exited(exited: |firmware|::BootServicesExited in |firmware|::BootServicesExited::Exited)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates? {
        transition { _ -> halt_exited(exited) }
    }
}
"#,
        ),
        (
            "active_only_protocol_in_exit_retry",
            true,
            "EfiBootSession::Active",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;
use {system}/uefi_x86_64_handoff.omg as boot;

machine active_only<'p>(session: @'p |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active) {
    let _h: u64 = session.image_handle;
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |boot|::UefiBootServices
terminates?
{
    let _bs: u64 = system_table.boot_services;
    let mutable mock_table: |firmware|::EfiBootServicesTable;
    let outcome: |firmware|::ExitBootServicesOutcome =
        |firmware|::exit_boot_services(session, @mock_table, 1u64);
    transition outcome {
        |firmware|::ExitBootServicesOutcome::Exited { exited } -> halt_exited(exited),
        |firmware|::ExitBootServicesOutcome::Retry { session as retry_session, status as _ } ->
            bad_active_call(retry_session)
    }
    machine bad_active_call(
        retry_session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates? {
        active_only(@retry_session);
        transition { _ -> halt_retry(retry_session) }
    }
    machine halt_exited(exited: |firmware|::BootServicesExited in |firmware|::BootServicesExited::Exited)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates? {
        transition { _ -> halt_exited(exited) }
    }
    machine halt_retry(session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates? {
        transition { _ -> halt_retry(session) }
    }
}
"#,
        ),
        (
            "forge_efi_return_pre_exit_return",
            false,
            "PreExitReturn",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let raw_session: |firmware|::EfiBootSession = session as - |firmware|::EfiBootSession::Active;
    let { image_handle } = raw_session;
    let _h: u64 = image_handle;
    |firmware|::EfiReturn { status: 0u64 } as + |firmware|::EfiReturn::PreExitReturn
}
"#,
        ),
        (
            "forge_efi_boot_session_active",
            false,
            "Active",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let fake: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active =
        |firmware|::EfiBootSession { image_handle: 0x1000u64 } as + |firmware|::EfiBootSession::Active;
    let _r: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
        |firmware|::return_to_firmware(fake, 0u64);
    |firmware|::return_to_firmware(session, 0u64)
}
"#,
        ),
        (
            "leak_linear_efi_boot_session",
            false,
            "linear",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn {
    let _bs: u64 = system_table.boot_services;
    let _h: u64 = session.image_handle;
    |firmware|::EfiReturn { status: 0u64 } as + |firmware|::EfiReturn::PreExitReturn
}
"#,
        ),
        (
            "wrong_signature_returns_unit",
            false,
            "uefi_x86_64::PhysicalEntry",
            r#"use {system}/uefi_x86_64_entry.omg as firmware;

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) {
    let _bs: u64 = system_table.boot_services;
    let _r: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
        |firmware|::return_to_firmware(session, 0u64);
}
"#,
        ),
    ];

    for (name, staged, expected, main) in cases {
        let temp = TempDir::new("uefi-phys");
        if *staged {
            write_staged_project(temp.path(), staged_configure, main);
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
fn uefi_physical_entry_table_views_project_boot_console_and_runtime_extents_and_reject_forged_extents()
 {
    let configure = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/extent.omg as extent;
use {omega}/language/core/layout.omg as layout;
use {system}/targets/uefi_x86_64/table_views.omg as table_views;
use {system}/uefi_x86_64_handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_table_views" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 1] = [
        Build::service::<|boot|::UefiBootServices>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestExtentRoots>(builder, uefi_x86_64);
    Build::select_provider::<|table_views|::EfiSystemTableExtents, |app|::TestSystemTableExtents>(builder, uefi_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|table_views|::EfiFirmwareTableRole>, |table_views|::EfiFirmwareTableProfileSupply>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;

    let shared_providers = r#"use {omega}/language/core/extent.omg as extent;
use {omega}/language/core/layout.omg as layout;
use {system}/targets/uefi_x86_64/tables.omg as tables;
use {system}/targets/uefi_x86_64/table_views.omg as table_views;
use {system}/uefi_x86_64_entry.omg as firmware;
use {system}/uefi_x86_64_handoff.omg as boot;
use {system}/uefi_x86_64_integrity.omg as integrity;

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
        session: @'s |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @'st |tables|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.boot_services != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.boot_services),
            result.length >= |tables|::EFI_BOOT_SERVICES_TABLE_BYTES
        reaches |boot|::UefiBootServices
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
        session: @'s |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @'st |tables|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.console_out != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.console_out),
            result.length >= |tables|::EFI_TEXT_OUTPUT_PROTOCOL_BYTES
        reaches |boot|::UefiBootServices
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

    machine runtime_services_extent<'st>(
        system_table: @'st |tables|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |extent|::Extent
        requires system_table.runtime_services != 0u64
        ensures
            result in |extent|::Extent::Granted,
            embed(result.base) == embed(system_table.runtime_services),
            result.length >= |tables|::EFI_RUNTIME_SERVICES_TABLE_BYTES
        reaches none
        crashes? Trap crashes? Abort
    {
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

public MockBootServices satisfies |boot|::UefiBootServices {
    machine allocate_pages(this: @|firmware|::EfiBootServicesTable, allocate_type: u32, memory_type: u32, pages: u64, memory: @mutable u64) -> u64 reaches |boot|::UefiBootServices {
        let _a: u32 = allocate_type;
        let _m: u32 = memory_type;
        let _p: u64 = pages;
        let _t: address = this.allocate_pages;
        $memory = 0x100000u64;
        |boot|::EFI_SUCCESS
    }
    machine free_pages(this: @|firmware|::EfiBootServicesTable, memory: u64, pages: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.free_pages;
        let _m: u64 = memory;
        let _p: u64 = pages;
        |boot|::EFI_SUCCESS
    }
    machine get_memory_map(this: @|firmware|::EfiBootServicesTable, map_size: @mutable u64, map: u64, key: @mutable u64, descriptor_size: @mutable u64, descriptor_version: @mutable u32) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.get_memory_map;
        let _m: u64 = map;
        $map_size = 40u64;
        $key = 7u64;
        $descriptor_size = 40u64;
        $descriptor_version = 1u32;
        |boot|::EFI_SUCCESS
    }
    machine allocate_pool(this: @|firmware|::EfiBootServicesTable, pool_type: u32, size: u64, buffer: @mutable u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.allocate_pool;
        let _pt: u32 = pool_type;
        let _s: u64 = size;
        $buffer = 0x200000u64;
        |boot|::EFI_SUCCESS
    }
    machine free_pool(this: @|firmware|::EfiBootServicesTable, buffer: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.free_pool;
        let _b: u64 = buffer;
        |boot|::EFI_SUCCESS
    }
    machine exit_boot_services(this: @|firmware|::EfiBootServicesTable, image: u64, map_key: u64) -> u64 reaches |boot|::UefiBootServices {
        let _t: address = this.exit_boot_services;
        let _i: u64 = image;
        let _k: u64 = map_key;
        |boot|::EFI_SUCCESS
    }
}
"#;

    // Positive: project boot_services, console_out, and runtime_services through
    // `EfiSystemTableExtents` + `|access|::view_extent` and emit a PE32+ image.
    let positive_main = format!(
        r#"{shared_providers}
machine inspect_boot_services(
    bs_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent
) -> u64
{{
    transition |table_views|::view_boot_services_table(bs_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> read_entries(view),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (|boot|::EFI_INVALID_PARAMETER)
    }}
    machine read_entries(
        view: @|tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable
    ) -> u64
    {{
        match view.allocate_pages != 0 && view.get_memory_map != 0 && view.exit_boot_services != 0 {{
            true -> |boot|::EFI_SUCCESS,
            false -> |boot|::EFI_INVALID_PARAMETER,
        }}
    }}
}}

machine inspect_console_out(
    con_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent
) -> bool {{
    transition |table_views|::view_console_out_table(con_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> (view.output_string != 0),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false)
    }}
}}

machine inspect_runtime_services(
    rt_extent: @|extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiRuntimeServicesTableExtent
) -> bool {{
    transition |table_views|::view_runtime_services_table(rt_extent) {{
        |layout|::AccessOutcome::Ready {{ view }} -> (view.set_virtual_address_map != 0),
        |layout|::AccessOutcome::Rejected {{ returned, reason }} -> (false)
    }}
}}

public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |table_views|::EfiSystemTableExtents
crashes? Trap crashes? Abort
{{
    match |integrity|::validate_system_table(system_table as - |firmware|::FirmwareArrival, 0x00020000u32)
        && system_table.boot_services != 0u64
        && system_table.console_out != 0u64
        && system_table.runtime_services != 0u64 {{
        true -> use_tables(session, system_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}

    machine use_tables(
        session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    requires
        system_table.boot_services != 0u64,
        system_table.console_out != 0u64,
        system_table.runtime_services != 0u64
    crashes? Trap crashes? Abort
    {{
        let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
            |table_views|::boot_services_extent(@session, system_table);
        let con_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent =
            |table_views|::console_out_extent(@session, system_table);
        let rt_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiRuntimeServicesTableExtent =
            |table_views|::runtime_services_extent(system_table);
        let bs_status: u64 = inspect_boot_services(@bs_extent);
        let _con_ok: bool = inspect_console_out(@con_extent);
        let _rt_ok: bool = inspect_runtime_services(@rt_extent);
        |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);
        |table_views|::EfiSystemTableExtents::release_console_out_extent(con_extent);
        |table_views|::EfiSystemTableExtents::release_runtime_services_extent(rt_extent);
        |firmware|::return_to_firmware(session, bs_status)
    }}
}}
"#
    );

    let temp = TempDir::new("uefi-table-views-pos");
    write_staged_project(temp.path(), configure, &positive_main);
    let build_dir = temp.path().join("out");
    let built = omega_cmd(temp.path())
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
        .arg(&build_dir)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "positive uefi table_views build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr),
    );
    let bytes = std::fs::read(build_dir.join("omega-program.exe")).unwrap();
    check_pe32_plus_efi_image(&bytes);

    // Negative twins: forging sealed table extent, omitting non-null guard,
    // mixing table extent domains, and requesting Boot Services in ExitRetry.
    let negative_cases: &[(&str, &str, String)] = &[
        (
            "forge_boot_services_table_extent",
            "EfiBootServicesTableExtent",
            format!(
                r#"{shared_providers}
public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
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
            "boot_services",
            format!(
                r#"{shared_providers}
public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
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
            "EfiBootServicesTableExtent",
            format!(
                r#"{shared_providers}
public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |table_views|::EfiSystemTableExtents
crashes? Trap crashes? Abort
{{
    match system_table.console_out != 0u64 {{
        true -> bad_view(session, system_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}
    machine bad_view(
        session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    requires system_table.console_out != 0u64
    crashes? Trap crashes? Abort
    {{
        let con_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiConsoleOutTableExtent =
            |table_views|::console_out_extent(@session, system_table);
        let _outcome: |layout|::AccessOutcome<
            @|tables|::EfiBootServicesTable in |table_views|::EfiBootServicesFirmwareTable,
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
            "boot_services_extent_in_exit_retry",
            "Active",
            format!(
                r#"{shared_providers}
public machine efi_main(
    session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
reaches |boot|::UefiBootServices
invokes |table_views|::EfiSystemTableExtents
invokes |boot|::UefiBootServices
crashes? Trap crashes? Abort
terminates?
{{
    let mutable mock_table: |firmware|::EfiBootServicesTable;
    match system_table.boot_services != 0u64 {{
        true -> try_after_retry(session, system_table, @mock_table),
        false -> |firmware|::return_to_firmware(session, |boot|::EFI_INVALID_PARAMETER),
    }}
    machine try_after_retry(
        session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::Active,
        system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival,
        table: @|firmware|::EfiBootServicesTable
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    requires system_table.boot_services != 0u64
    crashes? Trap crashes? Abort
    terminates?
    {{
        match |firmware|::exit_boot_services(session, table, 0u64) {{
            |firmware|::ExitBootServicesOutcome::Exited {{ exited }} -> {{
                let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                    halt_exited(exited);
                res
            }},
            |firmware|::ExitBootServicesOutcome::Retry {{ session as retry_session, status }} -> {{
                let _s: u64 = status;
                let res: |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn =
                    in_retry(retry_session, system_table);
                res
            }},
        }}
    }}
    machine in_retry(
        retry_session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry,
        system_table: @|firmware|::EfiSystemTable in |firmware|::FirmwareArrival
    ) -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    requires system_table.boot_services != 0u64
    crashes? Trap crashes? Abort
    terminates?
    {{
        let bs_extent: |extent|::Extent in |extent|::Extent::Granted & |table_views|::EfiBootServicesTableExtent =
            |table_views|::boot_services_extent(@retry_session, system_table);
        |table_views|::EfiSystemTableExtents::release_boot_services_extent(bs_extent);
        halt_retry(retry_session)
    }}
    machine halt_exited(exited: |firmware|::BootServicesExited in |firmware|::BootServicesExited::Exited)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates?
    {{
        transition {{ _ -> halt_exited(exited) }}
    }}
    machine halt_retry(session: |firmware|::EfiBootSession in |firmware|::EfiBootSession::ExitRetry)
        -> |firmware|::EfiReturn in |firmware|::EfiReturn::PreExitReturn
    terminates?
    {{
        transition {{ _ -> halt_retry(session) }}
    }}
}}
"#
            ),
        ),
    ];

    for (name, expected, main) in negative_cases {
        let temp = TempDir::new("uefi-table-views-neg");
        write_staged_project(temp.path(), configure, main);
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
