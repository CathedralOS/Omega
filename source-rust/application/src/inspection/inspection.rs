// Inspection entry point for lowering a source machine to Psi or decoding a
// saved Psi artifact without executing the program or emitting native code.
//
// Source inspection (`inspect_terminal` / `inspect_source`) resolves the target
// profile, creates an isolated temporary workspace, opens the product through
// `package_manager::project::open_product`, and lowers either one named machine
// (`compiler::inspect`) or the whole module (`compiler::compile` for Psi).
// Artifact inspection (`inspect_terminal_artifact`) decodes raw bytes under
// `PsiLoadLimits` without requiring host producer trust. Submodules provide
// source-origin attribution (`origins.rs`) and line-oriented text dumps
// (`summary.rs`).
//
// Inspection never touches the project's persistent build directory, never runs
// application code, and never enters native code generation.

mod origins;
mod summary;

pub use origins::inspect_source_with_origins;
pub(crate) use summary::format_entry;
pub use summary::terminal_summary;

use diagnostics::Diagnostic;
use optimization_selections::OptimizationSelectionIdentity;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::PathBuf;
use terminal_codec::CanonicalTerminalArtifact;

pub struct InspectTerminalRequest {
    pub root_path: PathBuf,
    pub machine: String,
    pub target_name: Option<String>,
}

pub struct TerminalInspection {
    pub artifact: std::sync::Arc<CanonicalTerminalArtifact>,
    pub optimizations: Option<OptimizationSelectionIdentity>, // Present for source inspection; `None` for decoded saved artifacts.
}

#[derive(Debug)]
pub enum InspectTerminalError {
    Diagnostics(Vec<Diagnostic>),
    Artifact(terminal_codec::CanonicalTerminalArtifactError),
}

impl std::fmt::Display for InspectTerminalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Diagnostics(diagnostics) => {
                diagnostics::write_diagnostics(formatter, diagnostics)
            }
            Self::Artifact(error) => write!(formatter, "cannot inspect Psi artifact: {error}"),
        }
    }
}

impl std::error::Error for InspectTerminalError {}

pub fn inspect_terminal(
    request: &InspectTerminalRequest,
) -> Result<TerminalInspection, InspectTerminalError> {
    inspect_source(
        &request.root_path,
        request.target_name.as_deref(),
        Some(&request.machine),
    )
}

// Keep inspection independent of the project's persistent build directory.
fn inspection_workspace() -> Result<TemporaryDirectory, InspectTerminalError> {
    TemporaryDirectory::create("inspect", false).map_err(|error| {
        InspectTerminalError::Diagnostics(vec![
            Diagnostic::error(format!("cannot prepare inspection workspace: {error}"))
                .with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed),
        ])
    })
}

pub(crate) fn inspect_source(
    root_path: &std::path::Path,
    target_name: Option<&str>,
    machine: Option<&str>,
) -> Result<TerminalInspection, InspectTerminalError> {
    let profile = target::TargetProfile::from_omega_target_name(target_name)
        .map_err(|error| InspectTerminalError::Diagnostics(vec![error]))?;
    let scratch = inspection_workspace()?;
    let product =
        package_manager::project::open_product(root_path, profile, false, scratch.path(), None)
            .map_err(InspectTerminalError::Diagnostics)?;
    let stage = product
        .product_stage(&[profile])
        .map_err(InspectTerminalError::Diagnostics)?;
    let optimizations = stage.optimizations().identity();
    let artifact = match machine {
        Some(selected) => compiler::inspect(stage.source(), selected),
        None => compiler::compile(
            compiler::CompileRequest::Psi(stage.source()),
            Default::default(),
        )
        .map_err(|error| error.into_diagnostics())
        .map(|output| {
            let compiler::Artifact::Psi(artifact) = output.artifact else {
                unreachable!("requested Psi")
            };
            artifact
        }),
    }
    .map_err(|mut rows| {
        product.attribute_diagnostics(&mut rows);
        InspectTerminalError::Diagnostics(rows)
    })?;
    Ok(TerminalInspection {
        artifact,
        optimizations: Some(optimizations),
    })
}

/// Inspection decodes under the host's load limits but needs no trust.
pub fn inspect_terminal_artifact(
    bytes: &[u8],
    limits: terminal_codec::PsiLoadLimits,
) -> Result<TerminalInspection, InspectTerminalError> {
    let artifact = CanonicalTerminalArtifact::from_bytes_within(bytes, limits)
        .map_err(InspectTerminalError::Artifact)?;
    Ok(TerminalInspection {
        artifact: std::sync::Arc::new(artifact),
        optimizations: None,
    })
}
