//! The only command that requests source origins and constructs an analysis report.
mod render;

use crate::arguments::analyze::{Input, Request, View};
use crate::diagnostic_output::DiagnosticOutput;
use crate::inspection::{
    InspectTerminalError, inspect_source_with_origins, inspect_terminal_artifact,
};
use omega_source::analysis::{Report, analyze};
use std::path::Path;

pub(crate) fn run(request: Request, output: DiagnosticOutput) {
    if let Err(message) = report(request, output) {
        eprintln!("cannot analyze program: {message}");
        std::process::exit(1);
    }
}

fn report(request: Request, output: DiagnosticOutput) -> Result<(), String> {
    let refuse = |error: InspectTerminalError| -> ! {
        std::process::exit(super::inspect::inspection_error_exit_status(&error, output))
    };
    let target = target::TargetProfile::from_omega_target_name(request.target.as_deref())
        .unwrap_or_else(|error| refuse(InspectTerminalError::Diagnostics(vec![error])));
    let report = match request.input {
        Input::Source(path) => {
            let source =
                inspect_source_with_origins(&path, target).unwrap_or_else(|error| refuse(error));
            analyze(source.module(), target, &source, request.config)?
        }
        Input::Artifact(path, max_input_bytes) => {
            let bytes = crate::saved_program::input::read_artifact(&path, max_input_bytes)
                .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            let saved = inspect_terminal_artifact(
                &bytes,
                terminal_codec::PsiLoadLimits {
                    max_input_bytes,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|error| refuse(error));
            analyze(
                saved.artifact.semantic_module(),
                target,
                &(),
                request.config,
            )?
        }
    };
    if let View::Finding(number) = request.view
        && number > report.findings.len()
    {
        return Err(format!(
            "no finding #{number} ({} findings)",
            report.findings.len()
        ));
    }
    if let Some(path) = request.wire {
        save(&path, &report)?;
    }
    render::print(&report, request.view);
    Ok(())
}

fn save(path: &Path, report: &Report) -> Result<(), String> {
    use platform_custody::record_file::{RecordFileLimits, RecordFileRoot};
    let bytes = omega_source::analysis::wire::encode(report).map_err(|error| error.to_string())?;
    let directory = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = Path::new(path.file_name().ok_or("missing report file name")?);
    RecordFileRoot::open_directory(directory)
        .and_then(|root| {
            root.write_new(
                name,
                &bytes,
                RecordFileLimits {
                    maximum_bytes: bytes.len(),
                },
            )
        })
        .map_err(|error| format!("cannot save {}: {error:?}", path.display()))
}
