// CLI adapter for `omega chi <admit|compile-psi|compile-native|compile-provider>`.
//
// Delegates directly to `ToolchainCompilerInvocationHost` so standalone native
// tools and applications compile raw `CHI0` wire artifacts through the exact
// same admission, proof-checking, native lowering, and `OMGCMPD\0` description
// pipeline as in-process `CompilerInvocation`.

use crate::arguments::chi::{ChiAction, ChiArguments};
use crate::execution::compiler_invocation::ToolchainCompilerInvocationHost;
use std::path::Path;
use target::TargetProfile;
use terminal_runtime::{
    CompilerChiInput, CompilerDiagnosticRecord, CompilerDiagnosticSeverity, CompilerInvocationHost,
    CompilerStatusCode, CompilerTargetArchitecture, CompilerTargetEnvironment,
    CompilerTargetOperatingSystem,
};

pub(crate) fn run(request: ChiArguments) {
    let target_profile = match TargetProfile::from_omega_target_name(request.target_name.as_deref())
    {
        Ok(profile) => profile,
        Err(diagnostic) => {
            eprintln!("{diagnostic}");
            std::process::exit(1);
        }
    };
    let Some(target_environment) = target_environment_for_profile(target_profile) else {
        eprintln!(
            "target `{}` is not supported for `omega chi` compilation",
            target_profile.target_name()
        );
        std::process::exit(1);
    };

    let chi_wire_bytes = match std::fs::read(&request.input_path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!(
                "failed to read Chi input `{}`: {error}",
                request.input_path.display()
            );
            std::process::exit(1);
        }
    };

    let host = ToolchainCompilerInvocationHost::new();
    let session_token = host.open_session(target_environment);
    if session_token == 0 {
        eprintln!(
            "failed to open Chi compiler session for target `{}`",
            target_profile.target_name()
        );
        std::process::exit(1);
    }

    match request.action {
        ChiAction::Admit => {
            let outcome = host.admit_chi_bytes(session_token, target_environment, &chi_wire_bytes);
            if outcome.status != CompilerStatusCode::Succeeded {
                report_failure("admit", outcome.status, &outcome.diagnostics);
                std::process::exit(1);
            }
        }
        ChiAction::CompilePsi { output_path } => {
            let outcome = host.compile_chi_to_psi(
                session_token,
                target_environment,
                CompilerChiInput::WireBytes(&chi_wire_bytes),
                true,
            );
            if outcome.status != CompilerStatusCode::Succeeded {
                report_failure("compile-psi", outcome.status, &outcome.diagnostics);
                std::process::exit(1);
            }
            write_output(&output_path, &outcome.output_bytes, "Psi artifact");
        }
        ChiAction::CompileNative { output_path } => {
            let outcome = host.compile_chi_to_native(
                session_token,
                target_environment,
                CompilerChiInput::WireBytes(&chi_wire_bytes),
                true,
            );
            if outcome.status != CompilerStatusCode::Succeeded {
                report_failure("compile-native", outcome.status, &outcome.diagnostics);
                std::process::exit(1);
            }
            write_output(&output_path, &outcome.output_bytes, "native image");
        }
        ChiAction::CompileProvider {
            native_output_path,
            description_output_path,
        } => {
            let outcome = host.compile_chi_to_provider(
                session_token,
                target_environment,
                CompilerChiInput::WireBytes(&chi_wire_bytes),
                true,
            );
            if outcome.status != CompilerStatusCode::Succeeded {
                report_failure("compile-provider", outcome.status, &outcome.diagnostics);
                std::process::exit(1);
            }
            write_output(
                &native_output_path,
                &outcome.native_bytes,
                "native provider image",
            );
            write_output(
                &description_output_path,
                &outcome.description_bytes,
                "component description",
            );
        }
    }
}

fn write_output(path: &Path, bytes: &[u8], label: &str) {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(error) = std::fs::create_dir_all(parent)
    {
        eprintln!(
            "failed to create output directory for {label} `{}`: {error}",
            path.display()
        );
        std::process::exit(1);
    }
    if let Err(error) = std::fs::write(path, bytes) {
        eprintln!("failed to write {label} `{}`: {error}", path.display());
        std::process::exit(1);
    }
}

fn report_failure(
    action: &str,
    status: CompilerStatusCode,
    diagnostics: &[CompilerDiagnosticRecord],
) {
    eprintln!("omega chi {action} failed ({status:?})");
    for record in diagnostics {
        let severity = match record.severity {
            CompilerDiagnosticSeverity::Error => "error",
            CompilerDiagnosticSeverity::Warning => "warning",
            CompilerDiagnosticSeverity::Note => "note",
        };
        eprintln!("  {severity}[{}]: {}", record.code, record.message);
    }
}

fn target_environment_for_profile(profile: TargetProfile) -> Option<CompilerTargetEnvironment> {
    let (architecture, operating_system) = match profile {
        TargetProfile::LinuxX64 => (
            CompilerTargetArchitecture::X86_64,
            CompilerTargetOperatingSystem::Linux,
        ),
        TargetProfile::LinuxArm64 => (
            CompilerTargetArchitecture::Arm64,
            CompilerTargetOperatingSystem::Linux,
        ),
        TargetProfile::MacosArm64 => (
            CompilerTargetArchitecture::Arm64,
            CompilerTargetOperatingSystem::MacOs,
        ),
        TargetProfile::MacosX64 => (
            CompilerTargetArchitecture::X86_64,
            CompilerTargetOperatingSystem::MacOs,
        ),
        TargetProfile::WindowsX64 => (
            CompilerTargetArchitecture::X86_64,
            CompilerTargetOperatingSystem::Windows,
        ),
        TargetProfile::WindowsArm64 => (
            CompilerTargetArchitecture::Arm64,
            CompilerTargetOperatingSystem::Windows,
        ),
        TargetProfile::Wasm32Wasi | TargetProfile::Wasm32WasiP2 => (
            CompilerTargetArchitecture::Wasm32,
            CompilerTargetOperatingSystem::Wasi,
        ),
        TargetProfile::Wasm32Freestanding => (
            CompilerTargetArchitecture::Wasm32,
            CompilerTargetOperatingSystem::Freestanding,
        ),
        TargetProfile::Wasm64Wasi => (
            CompilerTargetArchitecture::Wasm64,
            CompilerTargetOperatingSystem::Wasi,
        ),
        TargetProfile::Wasm64Freestanding => (
            CompilerTargetArchitecture::Wasm64,
            CompilerTargetOperatingSystem::Freestanding,
        ),
        TargetProfile::UefiX64
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap => return None,
    };
    Some(CompilerTargetEnvironment {
        architecture,
        operating_system,
    })
}
