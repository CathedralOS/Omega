// Compiles or prepares an already-published Psi program under the receiving
// host's permissions.
//
// When `OMEGA_HOST_PACKAGE_LOCK` and `OMEGA_HOST_PACKAGE_LOCK_BLAKE3` are both
// set, we open the reviewed host package set and bind its target providers to
// the admitted artifact; setting only one is rejected, and setting neither
// builds an empty provider installation. `publish` acquires output-directory
// leases for every requested target before publishing any executable so
// concurrent invocations cannot clobber shared directories. `prepare` builds
// either `ExecutionProduct::Native` (for executable publication) or
// `ExecutionProduct::Runtime` (for interpretation) from either an authorized or
// contained Psi artifact.
//
// Input reading, host byte limits, and `--trusted-artifact` manifest pinning
// stay in `input.rs`; this file only accepts already-admitted artifacts.

pub(crate) mod input;

use compiler::{
    Artifact, CompileRequest, CompilerRequestOutcome, NativeTarget, Program,
    TargetProviderInstallation,
};
use diagnostics::Diagnostic;
use package_manager::operations::ReviewedHostPackages;
use product_publication::output_directory;
use psi_authorization::AuthorizedTerminalArtifact;
use std::path::{Path, PathBuf};
use target::TargetProfile;

pub(crate) fn configured_host_packages() -> Result<Option<ReviewedHostPackages>, Vec<Diagnostic>> {
    let path = std::env::var_os("OMEGA_HOST_PACKAGE_LOCK");
    let digest = std::env::var_os("OMEGA_HOST_PACKAGE_LOCK_BLAKE3");
    match (path, digest) {
        (None, None) => Ok(None),
        (Some(path), Some(digest)) => {
            ReviewedHostPackages::open(Path::new(&path), digest.to_str().unwrap_or_default())
                .map(Some)
                .map_err(|reason| vec![Diagnostic::error(reason).with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid)])
        }
        _ => Err(vec![Diagnostic::error(
            "set OMEGA_HOST_PACKAGE_LOCK and OMEGA_HOST_PACKAGE_LOCK_BLAKE3 together to select reviewed host packages",
        ).with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid)]),
    }
}

pub(crate) fn installation(
    program: &psi_authorization::AdmittedTerminalArtifact,
    profile: TargetProfile,
    packages: Option<&ReviewedHostPackages>,
) -> Result<TargetProviderInstallation, Vec<Diagnostic>> {
    match packages {
        Some(packages) => packages
            .providers(profile)
            .map(|providers| providers.for_program(program))
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
                ]
            }),
        None => Ok(TargetProviderInstallation::new(
            program.identity(),
            profile,
            Default::default(),
        )),
    }
}

pub(crate) enum SavedProgramError {
    Diagnostics(Vec<Diagnostic>), // Maps to the diagnostics' refusal outcome.
    Output(String),               // Publication or lease failure; exits as `Reject`.
    Internal(&'static str), // Compiler returned an unexpected artifact kind; exits as `InternalFailure`.
}

impl std::fmt::Display for SavedProgramError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Diagnostics(diagnostics) => {
                diagnostics::write_diagnostics(formatter, diagnostics)
            }
            Self::Output(reason) => formatter.write_str(reason),
            Self::Internal(reason) => formatter.write_str(reason),
        }
    }
}

impl SavedProgramError {
    pub(crate) fn outcome(&self) -> CompilerRequestOutcome {
        match self {
            Self::Diagnostics(diagnostics) => CompilerRequestOutcome::of_refusal(diagnostics),
            Self::Output(_) => CompilerRequestOutcome::Reject,
            Self::Internal(_) => CompilerRequestOutcome::InternalFailure,
        }
    }
}

impl From<Vec<Diagnostic>> for SavedProgramError {
    fn from(diagnostics: Vec<Diagnostic>) -> Self {
        Self::Diagnostics(diagnostics)
    }
}

pub(crate) struct TargetPublication {
    pub profile: TargetProfile,
    pub executable: Result<PathBuf, SavedProgramError>,
}

pub(crate) fn publish(
    program: AuthorizedTerminalArtifact,
    root: &Path,
    requested_directory: Option<&Path>,
    profiles: &[TargetProfile],
) -> Result<Vec<TargetPublication>, SavedProgramError> {
    let packages = configured_host_packages()?;
    let base = output_directory::base(root, requested_directory);
    // Hold every target's lease until the entire invocation has finished publishing.
    let directories: Vec<_> = profiles
        .iter()
        .map(|profile| {
            let path = if profiles.len() > 1 {
                base.join(profile.target_name())
            } else {
                base.clone()
            };
            output_directory::acquire(&path, root)
        })
        .collect();
    Ok(profiles
        .iter()
        .zip(&directories)
        .map(|(&profile, directory)| {
            let executable = match directory {
                Ok(directory) => publish_executable(
                    &program,
                    profile,
                    packages.as_ref(),
                    root,
                    directory.directory(),
                ),
                Err(error) => Err(SavedProgramError::Output(error.to_string())),
            };
            TargetPublication {
                profile,
                executable,
            }
        })
        .collect())
}

fn publish_executable(
    program: &AuthorizedTerminalArtifact,
    profile: TargetProfile,
    packages: Option<&ReviewedHostPackages>,
    root: &Path,
    directory: &Path,
) -> Result<PathBuf, SavedProgramError> {
    let product = product_publication::in_image_directory(directory, || {
        prepare(
            program.clone().into(),
            profile,
            packages,
            ExecutionProduct::Native,
        )
    })?;
    let published = product
        .publish(root, directory)
        .map_err(SavedProgramError::Output)?;
    published
        .checked_native_executable_path()
        .map(Path::to_owned)
        .ok_or_else(|| {
            SavedProgramError::Output("saved Psi compilation produced no executable".into())
        })
}

/// The caller requests an executable for publication or a runtime product for interpretation.
#[derive(Clone, Copy)]
pub(crate) enum ExecutionProduct {
    Native,
    Runtime,
}

pub(crate) fn prepare(
    program: psi_authorization::AdmittedTerminalArtifact,
    profile: TargetProfile,
    packages: Option<&ReviewedHostPackages>,
    requested: ExecutionProduct,
) -> Result<product_publication::CompletedProduct, SavedProgramError> {
    let default_optimizations =
        package_compilation::optimization_requests::OptimizationSelections::default_enabled();
    let target = NativeTarget {
        profile,
        installation: installation(&program, profile, packages)?,
        requested_boundaries: Vec::new(),
        application: profile.standalone_application_metadata(),
        optimizations: &default_optimizations,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };
    let program = match program {
        psi_authorization::AdmittedTerminalArtifact::Authorized(program) => {
            Program::Psi { program, target }
        }
        psi_authorization::AdmittedTerminalArtifact::Contained(program) => {
            Program::ContainedPsi { program, target }
        }
    };
    let request = match requested {
        ExecutionProduct::Native => CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        ExecutionProduct::Runtime => CompileRequest::Runtime {
            program,
            entry_memory: &[],
        },
    };
    let compiled = compiler::compile(request, Default::default())
        .map_err(compiler::stage_validators::NativeValidationError::into_diagnostics)?;
    match (requested, compiled.artifact) {
        (ExecutionProduct::Native, Artifact::Native(product))
        | (ExecutionProduct::Runtime, Artifact::Runtime(product)) => Ok(product),
        _ => Err(SavedProgramError::Internal(
            "saved Psi compilation returned another product",
        )),
    }
}
