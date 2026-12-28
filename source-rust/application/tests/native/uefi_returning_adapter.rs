// We verify the checked returning UEFI x86-64 adapter
// (`source/library/system/firmware/platforms/uefi/x86_64/application.omg`), its published
// `reaches`/`invokes` ceilings, runtime grant validation in Psi and native, and
// compile-time negative twins.

#[path = "../support/program.rs"]
mod program;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use target::TargetProfile;
use terminal_codec::CanonicalTerminalArtifact;

fn library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library")
}

fn omega_command(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null());
    command
}

#[test]
fn returning_uefi_adapter_publishes_ceilings_binds_image_suffix_and_replays_pe32_plus() {
    let stage_build = r#"use {omega}/build/dependency.omg;

machine build(plan: @mutable BuildPlan) {
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
"#;

    let configure = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/process/program_image.omg as program_image;
use {system}/firmware/platforms/uefi/x86_64/application.omg as uefi_app;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_returning" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 7] = [
        Build::service::<|boot|::UefiBootServices>(builder),
        Build::service::<|process|::StandardOutput>(builder),
        Build::service::<|program_image|::ProgramImage>(builder),
        Build::service::<|backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>>(builder),
        Build::service::<|firmware|::UefiStorageEntry>(builder),
        Build::service::<|firmware|::UefiFirmwareBootstrap>(builder),
        Build::service::<|firmware|::UefiApplicationEntry>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::accept_boundary::<|app|::CheckedRoots>(builder);
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |uefi_app|::UefiReturningApplicationAdapter>(builder, uefi_x86_64);
    Build::select_provider::<|program_image|::ProgramImage, |program_image|::ProgramImageNativeProvider>(builder, uefi_x86_64);
    Build::select_provider::<|firmware|::UefiFirmwareBootstrap, |app|::MockFirmwareBootstrap>(builder, uefi_x86_64);
    Build::select_provider::<|backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>, |app|::CheckedRoots>(builder, uefi_x86_64);
    Build::select_provider::<|firmware|::UefiApplicationEntry, |app|::ReturningApp>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}
"#;

    let main_source = r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

public MockFirmwareBootstrap satisfies |firmware|::UefiFirmwareBootstrap {
    machine loaded_image(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiImageMapping
        reaches |boot|::UefiBootServices
       
    {
        |firmware|::EfiImageMapping {
            status: |boot|::EFI_SUCCESS,
            image_base: 0x100000,
            image_size: 0x40000,
        }
    }

    machine allocate_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        pages: u64
    ) -> |firmware|::EfiStorageAllocation
        reaches |boot|::UefiBootServices
       
    {
        |firmware|::EfiStorageAllocation {
            status: |boot|::EFI_SUCCESS,
            base: 0x200000,
            pages: pages,
        }
    }

    machine release_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        base: address,
        pages: u64
    ) -> u64
        reaches |boot|::UefiBootServices
       
    {
        |boot|::EFI_SUCCESS
    }

    machine with_console_output(
        system_table: @|firmware|::EfiSystemTable,
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        body: |firmware|::UefiConsoleApplicationCallback
    ) reaches |boot|::UefiBootServices + |process|::StandardOutput + |firmware|::UefiApplicationEntry
      invokes |firmware|::UefiApplicationEntry
      invokes body
      crashes? Trap crashes? Abort
    {
        mutable console: |firmware|::EfiTextOutputProtocol;
        console.reset = 0x300000;
        console.output_string = 0x300008;
        console.test_string = 0x300010;
        console.query_mode = 0x300018;
        console.set_mode = 0x300020;
        console.set_attribute = 0x300028;
        console.clear_screen = 0x300030;
        console.set_cursor_position = 0x300038;
        console.enable_cursor = 0x300040;
        console.mode = 0x300048;
        invoke body(move image, move initial_storage, @console);
    }
}

public CheckedRoots satisfies |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64> {
    machine acquire(
        host: @mutable |firmware|::UefiRootHost,
        request: |firmware|::UefiRootRequest
    ) -> |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64>
        reaches none
    {
        let _host: @mutable |firmware|::UefiRootHost = host;
        let { base, length } = request;
        let outcome: |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64> = match length <= 1048576u64 && base <= 18446744073708503039 {
            true -> {
                let raw: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> = |region|::Region {};
                let granted: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                    raw as + |region|::Region::Backed + |region|::Region::Vacant;
                |backing|::BackingOutcome::Acquired {
                    mapping: |backing|::AcquiredRegion {
                        base: base,
                        length: length,
                        region: move granted,
                        ticket: |firmware|::UefiRootTicket {}
                    }
                }
            },
            false -> |backing|::BackingOutcome::Failed { reason: 1u64 }
        };
        outcome
    }
}

public ReturningApp satisfies |firmware|::UefiApplicationEntry {
    machine enter(
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        console_output: @|firmware|::EfiTextOutputProtocol
    ) reaches |process|::StandardOutput
      crashes? Trap crashes? Abort
    {
        let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
        let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_length> =
            image_region as - |region|::Region::Backed;
        let {} = raw_image_region;
        let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move initial_storage;
        let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
            storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
        let {} = raw_storage_region;
        transition image_base != 0
            && image_length > 0
            && storage_base != 0
            && storage_length > 0
            && console_output.output_string == 0x300008 {
            true -> ok(),
            false -> bad()
        }
        machine ok() {}
        machine bad() crashes Trap { crash Trap; }
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) crashes Abort {
    let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
    let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, image_base, image_length> =
        image_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_image_region;
    let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move storage;
    let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
        storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_storage_region;
    crash Abort;
}
"#;

    let scratch = program::project::stage(
        "uefi-returning-adapter",
        &[
            ("build.omg", stage_build),
            ("configure.omg", configure),
            ("main.omg", main_source),
        ],
    );
    let direct_directory = scratch.path().join("direct");
    let psi_file = scratch.path().join("uefi_returning.psi");

    let direct = omega_command(scratch.path())
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
        .arg(&direct_directory)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        direct.status.success(),
        "direct UEFI build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&direct.stdout),
        String::from_utf8_lossy(&direct.stderr),
    );
    let direct_pe = std::fs::read(direct_directory.join("uefi_returning.exe")).unwrap();
    let pe_offset = u32::from_le_bytes(direct_pe[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&direct_pe[pe_offset..pe_offset + 6], b"PE\0\0\x64\x86");
    let subsystem = u16::from_le_bytes(
        direct_pe[pe_offset + 24 + 68..pe_offset + 24 + 70]
            .try_into()
            .unwrap(),
    );
    assert_eq!(subsystem, 10, "expected IMAGE_SUBSYSTEM_EFI_APPLICATION");

    let emitted = omega_command(scratch.path())
        .args(["--target", "uefi_x86_64", "--emit-psi"])
        .arg(&psi_file)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        emitted.status.success(),
        "UEFI --emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emitted.stdout),
        String::from_utf8_lossy(&emitted.stderr),
    );
    let stdout = String::from_utf8(emitted.stdout).unwrap();
    let manifest = stdout
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("emit-psi must report manifest digest");

    // Verify published ceilings and selected providers in the saved Terminal Psi artifact.
    let artifact = CanonicalTerminalArtifact::from_bytes(&std::fs::read(&psi_file).unwrap())
        .expect("saved UEFI Psi artifact must reopen cleanly");
    let module = artifact.semantic_module();
    let adapter_candidate = module
        .interfaces
        .provider_candidates
        .iter()
        .find(|candidate| {
            module
                .identities
                .text(candidate.provider_identity)
                .is_some_and(|name| name.contains("UefiReturningApplicationAdapter"))
        })
        .expect("returning UEFI adapter must be retained as a checked provider candidate");
    let adapter_machine = module
        .machine(adapter_candidate.candidate)
        .expect("adapter candidate body must exist");
    let service_names = |ids: &[semantic_vocabulary::ServiceId]| -> Vec<String> {
        ids.iter()
            .filter_map(|id| {
                module
                    .interfaces
                    .services
                    .iter()
                    .find(|service| service.id == *id)
                    .and_then(|service| module.identities.text(service.identity))
                    .map(str::to_owned)
            })
            .collect()
    };
    let reaches = service_names(&adapter_machine.contract.published_service_ceiling);
    let invokes = service_names(&adapter_machine.contract.published_synchronous_entries);
    for expected_reach in [
        "UefiBootServices",
        "StandardOutput",
        "ProgramImage",
        "BackingAcquisition",
        "UefiFirmwareBootstrap",
        "UefiApplicationEntry",
    ] {
        assert!(
            reaches.iter().any(|name| name.contains(expected_reach)),
            "returning adapter published reaches missing `{expected_reach}`: {reaches:?}"
        );
    }
    for expected_invoke in [
        "UefiFirmwareBootstrap",
        "UefiApplicationEntry",
        "BackingAcquisition",
        "ProgramImage",
    ] {
        assert!(
            invokes.iter().any(|name| name.contains(expected_invoke)),
            "returning adapter published invokes missing `{expected_invoke}`: {invokes:?}"
        );
    }
    assert!(
        module.interfaces.external_providers.iter().any(|provider| {
            module
                .identities
                .text(provider.requirement_identity)
                .is_some_and(|name| name.contains("ProgramImage::retained_suffix_start"))
        }),
        "returning UEFI artifact must retain selected ProgramImageNativeProvider"
    );

    // Replay saved Psi with an absent library root and confirm byte-identical PE32+.
    let replay_directory = scratch.path().join("replayed");
    let replay = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(scratch.path())
        .env("OMEGA_LIBRARY_ROOT", scratch.path().join("absent-library"))
        .stdin(Stdio::null())
        .args([
            "--trusted-artifact",
            manifest,
            "--target",
            "uefi_x86_64",
            "--build-dir",
        ])
        .arg(&replay_directory)
        .arg(&psi_file)
        .output()
        .unwrap();
    assert!(
        replay.status.success(),
        "saved-Psi UEFI replay failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&replay.stdout),
        String::from_utf8_lossy(&replay.stderr),
    );
    let replayed_pe = std::fs::read(replay_directory.join("omega-program.exe")).unwrap();
    assert_eq!(
        replayed_pe, direct_pe,
        "replayed UEFI PE32+ must be byte-identical to direct build"
    );
}

#[test]
fn returning_uefi_adapter_validates_bounds_disjointness_and_exclusions_in_psi_and_native() {
    let host = TargetProfile::host();
    let target_name = host.target_name();

    let stage_build = r#"use {omega}/build/dependency.omg;

machine build(plan: @mutable BuildPlan) {
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
"#;

    let configure = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/memory/backing.omg as backing;
use {{omega}}/language/core/memory/region.omg as region;
use {{omega}}/language/core/authority/process_authority.omg as process;
use {{omega}}/language/core/process/program_image.omg as program_image;
use {{system}}/firmware/platforms/uefi/x86_64/application.omg as uefi_app;
use {{system}}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {{system}}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "uefi_grants_host_check" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let system_reach: [BoundaryServiceReference; 7] = [
        Build::service::<|boot|::UefiBootServices>(builder),
        Build::service::<|process|::StandardOutput>(builder),
        Build::service::<|program_image|::ProgramImage>(builder),
        Build::service::<|backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>>(builder),
        Build::service::<|firmware|::UefiStorageEntry>(builder),
        Build::service::<|firmware|::UefiFirmwareBootstrap>(builder),
        Build::service::<|firmware|::UefiApplicationEntry>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::accept_boundary::<|app|::CheckedRoots>(builder);
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |uefi_app|::UefiReturningApplicationAdapter>(builder, {target_name});
    Build::select_provider::<|program_image|::ProgramImage, |app|::MockProgramImage>(builder, {target_name});
    Build::select_provider::<|firmware|::UefiFirmwareBootstrap, |app|::MockFirmwareBootstrap>(builder, {target_name});
    Build::select_provider::<|backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>, |app|::CheckedRoots>(builder, {target_name});
    Build::select_provider::<|firmware|::UefiApplicationEntry, |app|::ReturningApp>(builder, {target_name});
    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);
}}
"#
    );

    let main_source = r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/process/program_image.omg as program_image;
use {system}/firmware/platforms/uefi/x86_64/application.omg as uefi_app;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

public MockProgramImage satisfies |program_image|::ProgramImage {
    machine retained_suffix_start() -> address reaches none {
        0x110000
    }
}

public MockFirmwareBootstrap satisfies |firmware|::UefiFirmwareBootstrap {
    machine loaded_image(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiImageMapping
        reaches |boot|::UefiBootServices
       
    {
        // Return an overlapping mapping when handle == 2 to test adapter rejection.
        transition image_handle.raw == 2 {
            true -> |firmware|::EfiImageMapping {
                status: |boot|::EFI_SUCCESS,
                image_base: 0x100000,
                image_size: 0x150000,
            },
            false -> |firmware|::EfiImageMapping {
                status: |boot|::EFI_SUCCESS,
                image_base: 0x100000,
                image_size: 0x40000,
            },
        }
    }

    machine allocate_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        pages: u64
    ) -> |firmware|::EfiStorageAllocation
        reaches |boot|::UefiBootServices
       
    {
        |firmware|::EfiStorageAllocation {
            status: |boot|::EFI_SUCCESS,
            base: 0x200000,
            pages: pages,
        }
    }

    machine release_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        base: address,
        pages: u64
    ) -> u64
        reaches |boot|::UefiBootServices
       
    {
        transition base == 0x200000 && pages == |uefi_app|::UEFI_INITIAL_STORAGE_PAGES {
            true -> |boot|::EFI_SUCCESS,
            false -> |boot|::EFI_INVALID_PARAMETER,
        }
    }

    machine with_console_output(
        system_table: @|firmware|::EfiSystemTable,
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        body: |firmware|::UefiConsoleApplicationCallback
    ) reaches |boot|::UefiBootServices + |process|::StandardOutput + |firmware|::UefiApplicationEntry
      invokes |firmware|::UefiApplicationEntry
      invokes body
      crashes? Trap crashes? Abort
    {
        mutable console: |firmware|::EfiTextOutputProtocol;
        console.reset = 0x300000;
        console.output_string = 0x300008;
        console.test_string = 0x300010;
        console.query_mode = 0x300018;
        console.set_mode = 0x300020;
        console.set_attribute = 0x300028;
        console.clear_screen = 0x300030;
        console.set_cursor_position = 0x300038;
        console.enable_cursor = 0x300040;
        console.mode = 0x300048;
        invoke body(move image, move initial_storage, @console);
    }
}

public CheckedRoots satisfies |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64> {
    machine acquire(
        host: @mutable |firmware|::UefiRootHost,
        request: |firmware|::UefiRootRequest
    ) -> |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64>
        reaches none
    {
        let _host: @mutable |firmware|::UefiRootHost = host;
        let { base, length } = request;
        let outcome: |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64> = match length <= 1048576u64 && base <= 18446744073708503039 {
            true -> {
                let raw: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> = |region|::Region {};
                let granted: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                    raw as + |region|::Region::Backed + |region|::Region::Vacant;
                |backing|::BackingOutcome::Acquired {
                    mapping: |backing|::AcquiredRegion {
                        base: base,
                        length: length,
                        region: move granted,
                        ticket: |firmware|::UefiRootTicket {}
                    }
                }
            },
            false -> |backing|::BackingOutcome::Failed { reason: 1u64 }
        };
        outcome
    }
}

public ReturningApp satisfies |firmware|::UefiApplicationEntry {
    machine enter(
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        console_output: @|firmware|::EfiTextOutputProtocol
    ) reaches |process|::StandardOutput
      crashes? Trap crashes? Abort
    {
        let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
        let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_length> =
            image_region as - |region|::Region::Backed;
        let {} = raw_image_region;
        let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move initial_storage;
        let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
            storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
        let {} = raw_storage_region;
        // Verify exact trimmed image grant [0x100000, 0x110000), separate initial
        // storage [0x200000, 0x210000), and live console output protocol borrow.
        transition image_base == 0x100000
            && image_length == 0x10000
            && storage_base == 0x200000
            && storage_length == 0x10000
            && console_output.output_string == 0x300008 {
            true -> ok(),
            false -> bad()
        }
        machine ok() {}
        machine bad() crashes Trap { crash Trap; }
    }
}

machine is_valid(result: |uefi_app|::ValidatedUefiApplicationGrants) -> bool8 {
    transition result {
        |uefi_app|::ValidatedUefiApplicationGrants::Valid {
            image_base,
            usable_image_length,
            storage_base,
            storage_length
        } -> image_base == 0x100000
            && usable_image_length == 0x10000
            && storage_base == 0x200000
            && storage_length == 0x10000,
        |uefi_app|::ValidatedUefiApplicationGrants::Invalid { status } -> false,
    }
}

machine is_invalid(result: |uefi_app|::ValidatedUefiApplicationGrants) -> bool8 {
    transition result {
        |uefi_app|::ValidatedUefiApplicationGrants::Valid {
            image_base,
            usable_image_length,
            storage_base,
            storage_length
        } -> false,
        |uefi_app|::ValidatedUefiApplicationGrants::Invalid { status } -> status != |boot|::EFI_SUCCESS,
    }
}

machine crc32_byte(crc: u32, bits: u64) -> u32
    terminates by bits
{
    transition bits == 0 {
        true -> (crc),
        false -> step(crc, bits - 1)
    }
    machine step(crc: u32, remaining: u64) -> u32
        terminates by remaining
    {
        let next: u32 = match (crc & 1u32) != 0u32 {
            true -> (crc >> 1) ^ 0xEDB88320u32,
            false -> crc >> 1,
        };
        crc32_byte(next, remaining)
    }
}

machine compute_table_crc(bytes: @[u8; 120], remaining: u64, crc: u32) -> u32
    requires remaining <= 120
    terminates by remaining
{
    transition remaining == 0 {
        true -> (crc ^ 0xFFFFFFFFu32),
        false -> next(bytes, remaining, crc)
    }
    machine next(bytes: @[u8; 120], remaining: u64, crc: u32) -> u32
        requires remaining > 0, remaining <= 120
        terminates by remaining
    {
        let index: u64 = 120 - remaining;
        let b: u8 = match index >= 16 && index < 20 {
            true -> 0u8,
            false -> bytes[index],
        };
        let updated: u32 = crc32_byte(crc ^ (b as u32), 8);
        compute_table_crc(bytes, remaining - 1, updated)
    }
}

machine system_table_crc(words: @[u64; 15]) -> u32 {
    let raw: @[u8; 120] = words as @[u8; 120];
    compute_table_crc(raw, 120, 0xFFFFFFFFu32)
}

machine build_valid_system_table() -> [u64; 15] {
    mutable words: [u64; 15] = [
        0x5453595320494249u64,
        0x00020064u64 | (120u64 << 32),
        0u64,
        0u64,
        1u64,
        0u64,
        0u64,
        0x400000u64,
        0x300000u64,
        0u64,
        0u64,
        0x500000u64,
        0x600000u64,
        0u64,
        0u64
    ];
    words[2] = system_table_crc(@words) as u64;
    words
}

public machine main()
    reaches |boot|::UefiBootServices
        + |process|::StandardOutput
        + |program_image|::ProgramImage
        + |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>
        + |firmware|::UefiStorageEntry
        + |firmware|::UefiFirmwareBootstrap
        + |firmware|::UefiApplicationEntry
        + |firmware|::UefiPhysicalEntry
    invokes |boot|::UefiBootServices
    invokes |firmware|::UefiStorageEntry
    invokes |firmware|::UefiApplicationEntry
    invokes |firmware|::UefiFirmwareBootstrap
    invokes |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>
    invokes |program_image|::ProgramImage
    invokes |firmware|::UefiPhysicalEntry
    crashes? Trap crashes? Abort
{
    let good_image: |firmware|::EfiImageMapping = |firmware|::EfiImageMapping {
        status: |boot|::EFI_SUCCESS,
        image_base: 0x100000,
        image_size: 0x40000,
    };
    let good_storage: |firmware|::EfiStorageAllocation = |firmware|::EfiStorageAllocation {
        status: |boot|::EFI_SUCCESS,
        base: 0x200000,
        pages: 16,
    };

    // 1. Positive: valid bounds, retained_suffix_start inside image, disjoint storage,
    //    live stack inside retained suffix (allowed!), system table outside both.
    let ok_private_stack: bool8 = is_valid(|uefi_app|::validate_uefi_application_grants(
        good_image,
        0x110000,
        good_storage,
        16,
        0x120000,
        0x500000,
        120
    ));
    // 2. Negative: retained_suffix_start at image_base or past image_end.
    let bad_suffix_at_base: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x100000, good_storage, 16, 0x500000, 0x600000, 120
    ));
    let bad_suffix_at_end: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x140000, good_storage, 16, 0x500000, 0x600000, 120
    ));
    // 3. Negative: wrapping image bounds.
    let wrapping_image: |firmware|::EfiImageMapping = |firmware|::EfiImageMapping {
        status: |boot|::EFI_SUCCESS,
        image_base: 0xFFFFFFFFFFFFF000,
        image_size: 0x2000,
    };
    let bad_image_wrap: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        wrapping_image, 0xFFFFFFFFFFFFF800, good_storage, 16, 0x500000, 0x600000, 120
    ));
    // 4. Negative: storage overlapping usable image prefix OR retained suffix.
    let overlap_usable: |firmware|::EfiStorageAllocation = |firmware|::EfiStorageAllocation {
        status: |boot|::EFI_SUCCESS,
        base: 0x108000,
        pages: 16,
    };
    let overlap_suffix: |firmware|::EfiStorageAllocation = |firmware|::EfiStorageAllocation {
        status: |boot|::EFI_SUCCESS,
        base: 0x138000,
        pages: 16,
    };
    let bad_overlap_usable: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, overlap_usable, 16, 0x500000, 0x600000, 120
    ));
    let bad_overlap_suffix: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, overlap_suffix, 16, 0x500000, 0x600000, 120
    ));
    // 5. Negative: live stack inside usable image prefix OR inside initial storage.
    let bad_stack_in_image: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, good_storage, 16, 0x100800, 0x600000, 120
    ));
    let bad_stack_in_storage: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, good_storage, 16, 0x204000, 0x600000, 120
    ));
    // 6. Negative: retained system table overlapping usable image prefix OR initial storage.
    let bad_table_in_image: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, good_storage, 16, 0x500000, 0x10FFF0, 120
    ));
    let bad_table_in_storage: bool8 = is_invalid(|uefi_app|::validate_uefi_application_grants(
        good_image, 0x110000, good_storage, 16, 0x500000, 0x200000, 120
    ));

    // 7. Full adapter execution through UefiPhysicalEntry::enter:
    let valid_words: [u64; 15] = build_valid_system_table();
    let valid_table: @|firmware|::EfiSystemTable = (@valid_words) as @|firmware|::EfiSystemTable;
    let ok_status: |firmware|::EfiStatus = |firmware|::UefiPhysicalEntry::enter(
        |firmware|::EfiImageHandle { raw: 1 },
        valid_table
    );
    // Negative: overlapping image/storage rejects BEFORE forwarding grants and reclaims storage.
    let overlap_status: |firmware|::EfiStatus = |firmware|::UefiPhysicalEntry::enter(
        |firmware|::EfiImageHandle { raw: 2 },
        valid_table
    );
    // Negative: zero handle rejects before firmware calls.
    let zero_handle_status: |firmware|::EfiStatus = |firmware|::UefiPhysicalEntry::enter(
        |firmware|::EfiImageHandle { raw: 0 },
        valid_table
    );
    // Negative: corrupted CRC32 rejects before firmware calls.
    mutable bad_words: [u64; 15] = build_valid_system_table();
    bad_words[2] = bad_words[2] ^ 1u64;
    let bad_table: @|firmware|::EfiSystemTable = (@bad_words) as @|firmware|::EfiSystemTable;
    let bad_crc_status: |firmware|::EfiStatus = |firmware|::UefiPhysicalEntry::enter(
        |firmware|::EfiImageHandle { raw: 1 },
        bad_table
    );

    transition ok_private_stack
        && bad_suffix_at_base
        && bad_suffix_at_end
        && bad_image_wrap
        && bad_overlap_usable
        && bad_overlap_suffix
        && bad_stack_in_image
        && bad_stack_in_storage
        && bad_table_in_image
        && bad_table_in_storage
        && ok_status.code == |boot|::EFI_SUCCESS
        && overlap_status.code == |boot|::EFI_INVALID_PARAMETER
        && zero_handle_status.code == |boot|::EFI_INVALID_PARAMETER
        && bad_crc_status.code == |boot|::EFI_INVALID_PARAMETER {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

    let scratch = program::project::stage(
        "uefi-returning-grants-runtime",
        &[
            ("build.omg", stage_build),
            ("configure.omg", &configure),
            ("main.omg", main_source),
        ],
    );

    // 1. Run via Psi (`omega run`).
    let psi_run = omega_command(scratch.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_run.stdout),
        String::from_utf8_lossy(&psi_run.stderr),
    );

    // 2. Build and execute natively on the host target.
    let output_directory = scratch.path().join("native-out");
    let native_build = omega_command(scratch.path())
        .args(["build", "--build-dir"])
        .arg(&output_directory)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        native_build.status.success(),
        "native build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&native_build.stdout),
        String::from_utf8_lossy(&native_build.stderr),
    );
    let executable_path = if cfg!(windows) {
        output_directory.join("uefi_grants_host_check.exe")
    } else {
        output_directory.join("uefi_grants_host_check")
    };
    let native_run = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        native_run.status.success(),
        "native execution failed (code {:?}):\nstdout:\n{}\nstderr:\n{}",
        native_run.status.code(),
        String::from_utf8_lossy(&native_run.stdout),
        String::from_utf8_lossy(&native_run.stderr),
    );
    assert_eq!(psi_run.stdout, native_run.stdout);
    assert!(
        psi_run.stderr.is_empty(),
        "expected empty Psi stderr, got: {}",
        String::from_utf8_lossy(&psi_run.stderr)
    );
    assert!(native_run.stderr.is_empty());
}

#[test]
fn returning_uefi_adapter_compile_time_negative_twins_reject() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_negative" };
    builder.subsystem = Subsystem::EfiApplication;
    let _system: DependencyRegistration = Build::dependency(
        builder,
        |dependency|::from_source(Source::Bundled { name: "system" }),
    );
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::BadAdapter>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}
"#;

    // Negative twin A: forging an unbacked Region into UefiApplicationEntry::enter must be refused.
    let ungranted_main = r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

public BadAdapter satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
        reaches |boot|::UefiBootServices + |process|::StandardOutput + |firmware|::UefiApplicationEntry
        invokes |firmware|::UefiApplicationEntry
        crashes? Trap crashes? Abort
    {
        mutable console: |firmware|::EfiTextOutputProtocol;
        console.reset = 0x300000;
        console.output_string = 0x300008;
        console.test_string = 0x300010;
        console.query_mode = 0x300018;
        console.set_mode = 0x300020;
        console.set_attribute = 0x300028;
        console.clear_screen = 0x300030;
        console.set_cursor_position = 0x300038;
        console.enable_cursor = 0x300040;
        console.mode = 0x300048;
        let image_base: address = 0x100000;
        let image_len: u64 = 0x10000u64;
        let raw_image: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_len> = |region|::Region {};
        let fake_image: |firmware|::InstalledImageRegion = |firmware|::InstalledImageRegion {
            base: image_base,
            length: image_len,
            region: move raw_image,
            ticket: |firmware|::UefiRootTicket {},
        };
        let storage_base: address = 0x200000;
        let storage_len: u64 = 0x10000u64;
        let raw_storage: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_len> = |region|::Region {};
        let fake_storage: |firmware|::InitialVacantRegion = |firmware|::InitialVacantRegion {
            base: storage_base,
            length: storage_len,
            region: move raw_storage,
            ticket: |firmware|::UefiRootTicket {},
        };
        |firmware|::UefiApplicationEntry::enter(move fake_image, move fake_storage, @console);
        |firmware|::EfiStatus { code: 0u64 }
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) crashes Abort {
    let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
    let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, image_base, image_length> =
        image_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_image_region;
    let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move storage;
    let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
        storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_storage_region;
    crash Abort;
}
"#;

    // Negative twin B: exceeding UefiPhysicalEntry's published reaches ceiling must be refused.
    let exceed_ceiling_main = r#"use {omega}/language/core/memory/region.omg as region;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

public boundary trait UnauthorizedAuthority {
    machine poke() reaches UnauthorizedAuthority;
}

public BadAdapter satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
        reaches |boot|::UefiBootServices + UnauthorizedAuthority
        invokes UnauthorizedAuthority
       
    {
        UnauthorizedAuthority::poke();
        |firmware|::EfiStatus { code: 0u64 }
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) crashes Abort {
    let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
    let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, image_base, image_length> =
        image_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_image_region;
    let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move storage;
    let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
        storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_storage_region;
    crash Abort;
}
"#;

    // Negative twin C: calling UefiApplicationEntry::enter without declaring `reaches StandardOutput`
    // and `invokes UefiApplicationEntry` must be refused.
    let missing_effect_main = r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

machine discard_root(root: |firmware|::UefiRootRegion) reaches none {
    let { base, length, region as r, ticket as _ } = move root;
    let raw: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> =
        r as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw;
}

machine forget_zeroed_root(
    zeroed_root: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, |firmware|::UefiRootTicket>
) -> |firmware|::UefiRootRegion reaches none {
    let { base, length, region as zeroed, ticket } = move zeroed_root;
    let unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, base, length>(move zeroed);
    |backing|::AcquiredRegion {
        base: base,
        length: length,
        region: move unknown,
        ticket: ticket,
    }
}

public BadAdapter satisfies |firmware|::UefiPhysicalEntry {
    machine enter(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiStatus
        reaches |boot|::UefiBootServices + |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>
        invokes |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>
        crashes? Trap crashes? Abort
    {
        mutable host: |firmware|::UefiRootHost = |firmware|::UefiRootHost {};
        let outcome: |firmware|::EfiStatus = match |backing|::BackingAcquisition::<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>::acquire(
            @mutable host,
            |firmware|::UefiRootRequest { base: 0x100000, length: 0x10000u64 }
        ) {
            |backing|::BackingOutcome::Acquired { mapping } -> acquire_second(move mapping),
            |backing|::BackingOutcome::AcquiredZeroed { mapping } -> acquire_second(forget_zeroed_root(move mapping)),
            |backing|::BackingOutcome::Failed { reason as _ } -> (|firmware|::EfiStatus { code: 0u64 }),
        };
        outcome

        machine acquire_second(image_grant: |firmware|::UefiRootRegion) -> |firmware|::EfiStatus
            crashes? Trap crashes? Abort
        {
            mutable host: |firmware|::UefiRootHost = |firmware|::UefiRootHost {};
            let outcome: |firmware|::EfiStatus = match |backing|::BackingAcquisition::<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>::acquire(
                @mutable host,
                |firmware|::UefiRootRequest { base: 0x200000, length: 0x10000u64 }
            ) {
                |backing|::BackingOutcome::Acquired { mapping } -> call_app(move image_grant, move mapping),
                |backing|::BackingOutcome::AcquiredZeroed { mapping } -> call_app(move image_grant, forget_zeroed_root(move mapping)),
                |backing|::BackingOutcome::Failed { reason as _ } -> discard_and_return(move image_grant),
            };
            outcome
        }

        machine discard_and_return(image_grant: |firmware|::UefiRootRegion) -> |firmware|::EfiStatus {
            discard_root(move image_grant);
            |firmware|::EfiStatus { code: 0u64 }
        }

        machine call_app(
            image_grant: |firmware|::UefiRootRegion,
            storage_grant: |firmware|::UefiRootRegion
        ) -> |firmware|::EfiStatus
            crashes? Trap crashes? Abort
        {
            mutable console: |firmware|::EfiTextOutputProtocol;
            console.reset = 0x300000;
            console.output_string = 0x300008;
            console.test_string = 0x300010;
            console.query_mode = 0x300018;
            console.set_mode = 0x300020;
            console.set_attribute = 0x300028;
            console.clear_screen = 0x300030;
            console.set_cursor_position = 0x300038;
            console.enable_cursor = 0x300040;
            console.mode = 0x300048;
            let { base as image_base, length as image_length, region as rw_vacant, ticket as image_ticket } = move image_grant;
            let ro_vacant: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_length> in |region|::Region::Backed & |region|::Region::Vacant =
                |region|::attenuate_read_only::<|region|::ActiveVirtual, |region|::UnknownFill, image_base, image_length>(move rw_vacant);
            let ro_occupied: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_length> in |region|::Region::Backed =
                ro_vacant as - |region|::Region::Vacant;
            let installed_image: |firmware|::InstalledImageRegion = |firmware|::InstalledImageRegion {
                base: image_base,
                length: image_length,
                region: move ro_occupied,
                ticket: image_ticket,
            };
            let { base as storage_base, length as storage_length, region as vacant_storage, ticket as storage_ticket } = move storage_grant;
            let initial_storage: |firmware|::InitialVacantRegion = |firmware|::InitialVacantRegion {
                base: storage_base,
                length: storage_length,
                region: move vacant_storage,
                ticket: storage_ticket,
            };
            |firmware|::UefiApplicationEntry::enter(move installed_image, move initial_storage, @console);
            |firmware|::EfiStatus { code: 0u64 }
        }
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) crashes Abort {
    discard_root(move image);
    discard_root(move storage);
    crash Abort;
}
"#;

    for (label, main_source, expected_reason) in [
        ("ungranted-extent", ungranted_main, "Backed"),
        ("exceed-ceiling", exceed_ceiling_main, "reaches"),
        ("missing-effect", missing_effect_main, "StandardOutput"),
    ] {
        let scratch = program::project::stage(
            &format!("uefi-returning-neg-{label}"),
            &[("build.omg", build), ("main.omg", main_source)],
        );
        let command_output = omega_command(scratch.path())
            .args(["build", "--target", "uefi_x86_64", "build.omg"])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&command_output.stderr);
        assert!(
            !command_output.status.success(),
            "negative twin `{label}` must be rejected:\nstdout:\n{}\nstderr:\n{stderr}",
            String::from_utf8_lossy(&command_output.stdout),
        );
        assert!(
            stderr.contains(expected_reason)
                || stderr.contains("ceiling")
                || stderr.contains("effect")
                || stderr.contains("domain")
                || stderr.contains("invokes")
                || stderr.contains("reaches"),
            "negative twin `{label}` rejected for unexpected reason:\n{stderr}",
        );
    }

    // Negative twin D: selecting the returning UEFI adapter without authorizing
    // `StandardOutput` on the `system` dependency must be refused by dependency reach.
    let missing_stdout_reach_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/process/program_image.omg as program_image;
use {system}/firmware/platforms/uefi/x86_64/application.omg as uefi_app;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_missing_stdout_reach" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::accept_boundary::<|app|::CheckedRoots>(builder);
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |uefi_app|::UefiReturningApplicationAdapter>(builder, uefi_x86_64);
    Build::select_provider::<|program_image|::ProgramImage, |program_image|::ProgramImageNativeProvider>(builder, uefi_x86_64);
    Build::select_provider::<|firmware|::UefiFirmwareBootstrap, |app|::MockFirmwareBootstrap>(builder, uefi_x86_64);
    Build::select_provider::<|backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64>, |app|::CheckedRoots>(builder, uefi_x86_64);
    Build::select_provider::<|firmware|::UefiApplicationEntry, |app|::ReturningApp>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}
"#;
    let missing_stdout_main = r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

public MockFirmwareBootstrap satisfies |firmware|::UefiFirmwareBootstrap {
    machine loaded_image(
        image_handle: |firmware|::EfiImageHandle,
        system_table: @|firmware|::EfiSystemTable
    ) -> |firmware|::EfiImageMapping reaches |boot|::UefiBootServices {
        |firmware|::EfiImageMapping { status: |boot|::EFI_SUCCESS, image_base: 0x100000, image_size: 0x40000 }
    }
    machine allocate_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        pages: u64
    ) -> |firmware|::EfiStorageAllocation reaches |boot|::UefiBootServices {
        |firmware|::EfiStorageAllocation { status: |boot|::EFI_SUCCESS, base: 0x200000, pages: pages }
    }
    machine release_initial_storage(
        system_table: @|firmware|::EfiSystemTable,
        base: address,
        pages: u64
    ) -> u64 reaches |boot|::UefiBootServices { |boot|::EFI_SUCCESS }
    machine with_console_output(
        system_table: @|firmware|::EfiSystemTable,
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        body: |firmware|::UefiConsoleApplicationCallback
    ) reaches |boot|::UefiBootServices + |process|::StandardOutput + |firmware|::UefiApplicationEntry
      invokes |firmware|::UefiApplicationEntry
      invokes body
      crashes? Trap crashes? Abort {
        mutable console: |firmware|::EfiTextOutputProtocol;
        console.reset = 0x300000;
        console.output_string = 0x300008;
        console.test_string = 0x300010;
        console.query_mode = 0x300018;
        console.set_mode = 0x300020;
        console.set_attribute = 0x300028;
        console.clear_screen = 0x300030;
        console.set_cursor_position = 0x300038;
        console.enable_cursor = 0x300040;
        console.mode = 0x300048;
        invoke body(move image, move initial_storage, @console);
    }
}

public CheckedRoots satisfies |backing|::BackingAcquisition<|firmware|::UefiRootRole, |region|::ActiveVirtual, |firmware|::UefiRootHost, |firmware|::UefiRootRequest, |firmware|::UefiRootTicket, u64> {
    machine acquire(
        host: @mutable |firmware|::UefiRootHost,
        request: |firmware|::UefiRootRequest
    ) -> |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64>
        reaches none
    {
        let _host: @mutable |firmware|::UefiRootHost = host;
        let { base, length } = request;
        let outcome: |backing|::BackingOutcome<|region|::ActiveVirtual, |firmware|::UefiRootTicket, u64> = match length <= 1048576u64 && base <= 18446744073708503039 {
            true -> {
                let raw: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> = |region|::Region {};
                let granted: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                    raw as + |region|::Region::Backed + |region|::Region::Vacant;
                |backing|::BackingOutcome::Acquired {
                    mapping: |backing|::AcquiredRegion {
                        base: base,
                        length: length,
                        region: move granted,
                        ticket: |firmware|::UefiRootTicket {}
                    }
                }
            },
            false -> |backing|::BackingOutcome::Failed { reason: 1u64 }
        };
        outcome
    }
}

public ReturningApp satisfies |firmware|::UefiApplicationEntry {
    machine enter(
        image: |firmware|::InstalledImageRegion,
        initial_storage: |firmware|::InitialVacantRegion,
        console_output: @|firmware|::EfiTextOutputProtocol
    ) reaches |process|::StandardOutput crashes? Trap crashes? Abort {
        let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
        let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, image_base, image_length> =
            image_region as - |region|::Region::Backed;
        let {} = raw_image_region;
        let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move initial_storage;
        let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
            storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
        let {} = raw_storage_region;
        let _p: address = console_output.output_string;
    }
}

machine semantic_entry(
    image: |firmware|::UefiRootRegion,
    storage: |firmware|::UefiRootRegion
) crashes Abort {
    let { base as image_base, length as image_length, region as image_region, ticket as _ } = move image;
    let raw_image_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, image_base, image_length> =
        image_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_image_region;
    let { base as storage_base, length as storage_length, region as storage_region, ticket as _ } = move storage;
    let raw_storage_region: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, storage_base, storage_length> =
        storage_region as - |region|::Region::Backed - |region|::Region::Vacant;
    let {} = raw_storage_region;
    crash Abort;
}
"#;
    let scratch = program::project::stage(
        "uefi-returning-neg-missing-dep-reach",
        &[
            ("build.omg", missing_stdout_reach_build),
            ("main.omg", missing_stdout_main),
        ],
    );
    let command_output = omega_command(scratch.path())
        .args(["build", "--target", "uefi_x86_64", "build.omg"])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&command_output.stderr);
    assert!(
        !command_output.status.success(),
        "withholding dependency reach from system must be rejected:\n{stderr}",
    );
    assert!(
        stderr.contains("exceeds its reach ceiling"),
        "expected dependency reach refusal, got:\n{stderr}",
    );
}
