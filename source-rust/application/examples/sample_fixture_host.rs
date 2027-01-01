// Standalone sample-gate fixture host for interpreting a Build project with
// explicitly allow-listed host native libraries.
//
// We parse positional arguments from the test harness (project path,
// observation directory, fixture library names, filesystem mode, boolean
// grants for system `memset`, host audio, and retained native images, Psi work
// budget, and optional required Build source inputs), compile the project to a
// runtime or retained-native product, filter its published native adapters
// against the requested allow-list, and execute it through
// `terminal_runtime::retained_image::execute` using a spawned copy of this
// binary as the native-provider worker. Finally we write the execution
// observation to the requested directory.
//
// Scope boundary: this binary is only for sample-gate test fixtures. Production
// `omega run` never attaches a host native provider or allows host-library
// symbol allow-lists.
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use package_compilation::{BuildSourceCaptureObligation, BuildSourceCaptureRequest};
use semantic_vocabulary::ForeignLocatorCandidate;
use terminal_runtime::{
    TerminalFilesystemDelegation, TerminalNativeServiceDelegation, TerminalRuntimeRequest,
};

struct PreparedFixtureExecution {
    directory: PathBuf,
    profile: target::TargetProfile,
    filesystem: TerminalFilesystemDelegation,
    libraries: Vec<PathBuf>,
    allows_memset: bool,
    allows_host_audio: bool,
    allows_host_gui: bool,
    budget: std::num::NonZeroU64,
    compiled_artifact: compiler::Artifact,
    _scratch: platform_custody::temporary_directory::TemporaryDirectory,
}

fn main() -> ExitCode {
    // When this binary spawns itself as the native-provider worker process,
    // handle the worker loop and exit before parsing host CLI arguments.
    terminal_runtime::run_native_provider_worker_if_requested();
    let prepared = match worker_budget::within_budget(prepare) {
        Ok(prepared) => prepared,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    // Run Psi execution on the OS main thread so host GUI frameworks such as
    // macOS AppKit run on the process main thread.
    match execute(prepared) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn prepare() -> Result<PreparedFixtureExecution, String> {
    let mut remaining_arguments = std::env::args_os().skip(1);
    let mut required_argument = |name| {
        remaining_arguments
            .next()
            .ok_or_else(|| format!("missing {name}"))
    };
    let project = PathBuf::from(required_argument("Build project")?);
    let directory = PathBuf::from(required_argument("observation directory")?);
    let libraries: Vec<_> = std::env::split_paths(&required_argument("fixture library names")?)
        .filter(|path| !path.as_os_str().is_empty())
        .collect();
    let filesystem = match required_argument("fixture filesystem")?.to_str() {
        Some("scratch-directory") => TerminalFilesystemDelegation::HostDirectory(
            std::env::current_dir()
                .map_err(|error| error.to_string())?
                .into(),
        ),
        Some("unprovided") => TerminalFilesystemDelegation::Unprovided,
        _ => return Err("invalid fixture filesystem".into()),
    };
    let allows_memset = match required_argument("memset fixture grant")?.to_str() {
        Some("true") => true,
        Some("false") => false,
        _ => return Err("invalid memset fixture grant".into()),
    };
    let allows_host_audio = match required_argument("host audio fixture grant")?.to_str() {
        Some("true") => true,
        Some("false") => false,
        _ => return Err("invalid host audio fixture grant".into()),
    };
    let allows_host_gui = match required_argument("host gui fixture grant")?.to_str() {
        Some("true") => true,
        Some("false") => false,
        _ => return Err("invalid host gui fixture grant".into()),
    };
    let retained_native_image = match required_argument("retained native image grant")?.to_str() {
        Some("true") => true,
        Some("false") => false,
        _ => return Err("invalid retained native image grant".into()),
    };
    let budget = required_argument("Psi work budget")?
        .to_str()
        .and_then(|budget_text| budget_text.parse::<std::num::NonZeroU64>().ok())
        .ok_or("invalid Psi work budget")?;
    let inputs = remaining_arguments
        .map(|source_argument| {
            source_argument
                .into_string()
                .map(|source| (source.into_bytes(), BuildSourceCaptureObligation::Required))
                .map_err(|_| "source input requires UTF-8")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let capture = if inputs.is_empty() {
        None
    } else {
        Some(BuildSourceCaptureRequest::new(inputs)?)
    };
    let snapshot = omega::build::build_snapshot(capture, Default::default());
    package_compilation::toolchain_library::configure(Path::new(
        &std::env::var_os("OMEGA_LIBRARY_ROOT").ok_or("missing library root")?,
    ))?;
    let profile =
        target::TargetProfile::from_omega_target_name(None).map_err(|error| error.to_string())?;
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "sample-fixture-host",
        false,
    )
    .map_err(|error| error.to_string())?;
    let diagnostics = |rows: Vec<diagnostics::Diagnostic>| {
        rows.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n")
    };
    let planned =
        package_manager::project::open_product(&project, profile, false, scratch.path(), snapshot)
            .map_err(diagnostics)?;
    let stage = planned.product_stage(&[profile]).map_err(diagnostics)?;
    let program = stage.program(profile, Vec::new()).map_err(diagnostics)?;
    let compiled_artifact = if retained_native_image {
        let artifact = compiler::compile(
            compiler::CompileRequest::Native {
                program,
                entry_memory: &[],
            },
            compiler::CompileOptions {
                retain_object_readback: true,
                ..Default::default()
            },
        )
        .map_err(|error| diagnostics(error.into_diagnostics()))?
        .artifact;
        if !matches!(artifact, compiler::Artifact::Native(_)) {
            return Err("missing native product".into());
        }
        artifact
    } else {
        let artifact = compiler::compile(
            compiler::CompileRequest::Runtime {
                program,
                entry_memory: &[],
            },
            Default::default(),
        )
        .map_err(|error| diagnostics(error.into_diagnostics()))?
        .artifact;
        if !matches!(artifact, compiler::Artifact::Runtime(_)) {
            return Err("missing runtime product".into());
        }
        artifact
    };
    Ok(PreparedFixtureExecution {
        directory,
        profile,
        filesystem,
        libraries,
        allows_memset,
        allows_host_audio,
        allows_host_gui,
        budget,
        compiled_artifact,
        _scratch: scratch,
    })
}

fn execute(prepared: PreparedFixtureExecution) -> Result<bool, String> {
    let PreparedFixtureExecution {
        directory,
        profile,
        filesystem,
        libraries,
        allows_memset,
        allows_host_audio,
        allows_host_gui,
        budget,
        compiled_artifact,
        _scratch,
    } = prepared;
    let (compiler::Artifact::Native(product) | compiler::Artifact::Runtime(product)) =
        compiled_artifact
    else {
        return Err("missing runtime or native product".into());
    };
    let native = product.retained_native_program();
    let artifact = native
        .as_ref()
        .map(|native_program| native_program.psi_artifact())
        .or_else(|| product.artifact())
        .ok_or("missing Psi artifact")?;
    let runtime = product
        .runtime_provisions()
        .ok_or("missing runtime provisions")?;
    let (native_services, native_provider) = if libraries.is_empty()
        && !allows_memset
        && !allows_host_audio
        && !matches!(filesystem, TerminalFilesystemDelegation::HostDirectory(_))
    {
        let delegation = if allows_host_gui {
            TerminalNativeServiceDelegation::MatchingHost
        } else {
            TerminalNativeServiceDelegation::Unprovided
        };
        (delegation, None)
    } else {
        let host_directory = matches!(filesystem, TerminalFilesystemDelegation::HostDirectory(_));
        let adapters = runtime.published_native_adapters().filter(|adapter| {
            let name = match adapter.locator().locator() {
                ForeignLocatorCandidate::ElfVersioned { object, .. } => object,
                ForeignLocatorCandidate::MachODylibSymbol { install_name, .. } => install_name,
                ForeignLocatorCandidate::PeByName { library, .. }
                | ForeignLocatorCandidate::PeByOrdinal { library, .. } => library,
                ForeignLocatorCandidate::WasmImport { module, .. } => module,
            };
            libraries
                .iter()
                .any(|library| name == library.as_os_str().as_encoded_bytes())
                || (allows_memset
                    && is_system_memset(profile.target_name(), adapter.locator().locator()))
                || (allows_host_audio
                    && is_host_audio_symbol(profile.target_name(), adapter.locator().locator()))
                || (host_directory
                    && is_host_filesystem_library(
                        profile.target_name(),
                        adapter.locator().locator(),
                    ))
        });
        let mut worker = Command::new(std::env::current_exe().map_err(|error| error.to_string())?);
        worker.stdin(Stdio::null());
        (
            TerminalNativeServiceDelegation::MatchingHost,
            Some(native_provider_sponsor::for_adapters(worker, adapters)),
        )
    };
    let target = profile.target_name();
    let result = terminal_runtime::retained_image::execute(
        TerminalRuntimeRequest {
            entry: None,
            filesystem,
            native_services,
            native_provider,
            artifact,
            target: Some(target),
            provisions: Some(runtime.execution()),
            provider_proposal: None,
            x86_flags: terminal_runtime::capture_host_x86_flags(target)
                .map_err(|error| error.to_string())?,
            cpu_features: None,
            memory_ordering:
                terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(target),
            work_budget: budget.get(),
            domain_exit: terminal_runtime::TerminalDomainExitDelegation::IsolatedContainingDomain,
            output_limits: None,
            standard_input: Some(terminal_runtime::TerminalStandardInput::Stdin(
                std::io::stdin(),
            )),
            clock: allows_host_gui.then_some(terminal_runtime::TerminalClockEnvironment::Host),
            program_launch: Default::default(),
            compiler_invocation: Default::default(),
            provider_loader: Default::default(),
            guest_arguments: Vec::new(),
            containment: None,
        },
        product.retained_native_artifact(),
    );
    omega::observation::write(&directory, &result.into()).map_err(|error| error.to_string())
}

// Target-specific allow-list for the standard C `memset` symbol used by
// fixtures that opt into system memory-fill grants.
fn is_system_memset(target: &str, locator: &ForeignLocatorCandidate) -> bool {
    match (target, locator) {
        (
            "linux_x86_64" | "linux_arm64",
            ForeignLocatorCandidate::ElfVersioned {
                object,
                symbol,
                version,
            },
        ) => {
            let expected_version: &[u8] = if target == "linux_x86_64" {
                b"GLIBC_2.2.5"
            } else {
                b"GLIBC_2.17"
            };
            object == b"libc.so.6" && symbol == b"memset" && version == expected_version
        }
        (
            "macos_arm64" | "macos_x86_64",
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name,
                symbol,
            },
        ) => install_name == b"/usr/lib/libSystem.B.dylib" && symbol == b"_memset",
        (
            "windows_x86_64" | "windows_arm64",
            ForeignLocatorCandidate::PeByName { library, export },
        ) => library == b"api-ms-win-crt-string-l1-1-0.dll" && export == b"memset",
        _ => false,
    }
}

// Target-specific allow-list for host audio output symbols (macOS
// AppKit, AudioToolbox and their support libraries, Windows winmm.dll).
fn is_host_audio_symbol(target: &str, locator: &ForeignLocatorCandidate) -> bool {
    match (target, locator) {
        (
            "macos_arm64" | "macos_x86_64",
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name,
                symbol,
            },
        ) => {
            (install_name == b"/System/Library/Frameworks/AppKit.framework/AppKit"
                && symbol == b"_NSApplicationLoad")
                || (install_name
                    == b"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation"
                    && matches!(symbol.as_slice(), b"_CFDataCreate" | b"_CFRelease"))
                || (install_name == b"/usr/lib/libobjc.A.dylib"
                    && matches!(
                        symbol.as_slice(),
                        b"_objc_autoreleasePoolPush"
                            | b"_objc_autoreleasePoolPop"
                            | b"_objc_getClass"
                            | b"_sel_registerName"
                            | b"_objc_msgSend"
                            | b"_objc_release"
                    ))
                || (install_name == b"/usr/lib/libSystem.B.dylib"
                    && matches!(
                        symbol.as_slice(),
                        b"_dlsym"
                            | b"_memmove"
                            | b"_bcopy"
                            | b"_usleep"
                            | b"_memcpy"
                            | b"_dispatch_group_create"
                            | b"_dispatch_group_enter"
                            | b"_dispatch_group_leave"
                            | b"_dispatch_group_wait"
                            | b"_dispatch_release"
                    ))
                || (install_name
                    == b"/System/Library/Frameworks/AudioToolbox.framework/AudioToolbox"
                    && matches!(
                        symbol.as_slice(),
                        b"_AudioQueueNewOutput"
                            | b"_AudioQueueAllocateBuffer"
                            | b"_AudioQueueEnqueueBuffer"
                            | b"_AudioQueueStart"
                            | b"_AudioQueueStop"
                            | b"_AudioQueueFreeBuffer"
                            | b"_AudioQueueGetProperty"
                            | b"_AudioQueueDispose"
                    ))
        }
        (
            "windows_x86_64" | "windows_arm64",
            ForeignLocatorCandidate::PeByName { library, export },
        ) => {
            (library == b"winmm.dll"
                && matches!(
                    export.as_slice(),
                    b"waveOutGetNumDevs"
                        | b"waveOutOpen"
                        | b"waveOutPrepareHeader"
                        | b"waveOutWrite"
                        | b"waveOutUnprepareHeader"
                        | b"waveOutReset"
                        | b"waveOutClose"
                ))
                || (library == b"kernel32.dll"
                    && matches!(
                        export.as_slice(),
                        b"CreateEventW" | b"ResetEvent" | b"WaitForSingleObject" | b"CloseHandle"
                    ))
        }
        _ => false,
    }
}

// Host OS libraries that back the scratch-directory filesystem delegation on
// macOS and Windows when a fixture requests `scratch-directory`.
fn is_host_filesystem_library(target: &str, locator: &ForeignLocatorCandidate) -> bool {
    match (target, locator) {
        (
            "macos_arm64" | "macos_x86_64",
            ForeignLocatorCandidate::MachODylibSymbol { install_name, .. },
        ) => install_name == b"/usr/lib/libSystem.B.dylib",
        ("windows_x86_64" | "windows_arm64", ForeignLocatorCandidate::PeByName { library, .. }) => {
            matches!(library.as_slice(), b"kernel32.dll" | b"ntdll.dll")
        }
        _ => false,
    }
}

#[test]
fn playback_grants_do_not_authorize_capture() {
    let winmm = |export: &[u8]| ForeignLocatorCandidate::PeByName {
        library: b"winmm.dll".to_vec(),
        export: export.to_vec(),
    };
    let appkit = |symbol: &[u8]| ForeignLocatorCandidate::MachODylibSymbol {
        install_name: b"/System/Library/Frameworks/AppKit.framework/AppKit".to_vec(),
        symbol: symbol.to_vec(),
    };
    assert!(is_host_audio_symbol(
        "macos_arm64",
        &appkit(b"_NSApplicationLoad")
    ));
    assert!(!is_host_audio_symbol(
        "macos_arm64",
        &appkit(b"_objc_msgSend")
    ));
    let queue = |symbol: &[u8]| ForeignLocatorCandidate::MachODylibSymbol {
        install_name: b"/System/Library/Frameworks/AudioToolbox.framework/AudioToolbox".to_vec(),
        symbol: symbol.to_vec(),
    };
    assert!(is_host_audio_symbol(
        "windows_x86_64",
        &winmm(b"waveOutOpen")
    ));
    assert!(!is_host_audio_symbol(
        "windows_x86_64",
        &winmm(b"waveInOpen")
    ));
    assert!(is_host_audio_symbol(
        "macos_arm64",
        &queue(b"_AudioQueueNewOutput")
    ));
    assert!(!is_host_audio_symbol(
        "macos_arm64",
        &queue(b"_AudioQueueNewInput")
    ));
}
