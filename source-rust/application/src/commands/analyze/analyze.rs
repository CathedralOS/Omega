// Console adapter for `omega source analyze`.
//
// This is the only command that asks inspection for source-origin tables so
// `omega_source::analysis` can attach file/line/column locations to findings
// (saved `.psi` inputs pass `&()` as empty origins). We resolve the target
// profile, run either `analyze` or `analyze_timed` depending on `--timings`,
// validate `--finding <number>` bounds before writing any files, optionally
// encode and write a new binary report via `RecordFileRoot::write_new` (never
// overwriting an existing file), and finally render the chosen view to stdout.
mod render;
mod timings;

use crate::arguments::analyze::{Input, Request, View};
use crate::diagnostic_output::DiagnosticOutput;
use crate::inspection::{
    InspectTerminalError, inspect_source_with_origins, inspect_terminal_artifact,
};
use omega_source::analysis::{Origins, analyze, analyze_timed};
use std::path::Path;

pub(crate) fn run(request: Request, output: DiagnosticOutput) {
    if let Err(message) = report(request, output) {
        eprintln!("cannot analyze program: {message}");
        std::process::exit(1);
    }
}

fn report(request: Request, output: DiagnosticOutput) -> Result<(), String> {
    let refuse = |error: InspectTerminalError| -> ! {
        std::process::exit(super::inspection_error_exit_status(&error, output))
    };
    let target = target::TargetProfile::from_omega_target_name(request.target.as_deref())
        .unwrap_or_else(|error| refuse(InspectTerminalError::Diagnostics(vec![error])));
    let mut trace = timings::Trace::new(request.timings);
    let inspect =
        |module: &terminal_psi::Psi, origins: &dyn Origins, trace: &mut timings::Trace| {
            trace.begin("inspect_psi");
            let result = if request.timings {
                analyze_timed(module, target, origins, request.config)
                    .map(|(report, analysis_timings)| (report, Some(analysis_timings)))
            } else {
                analyze(module, target, origins, request.config).map(|report| (report, None))
            }?;
            trace.begin("release_input");
            Ok::<_, String>(result)
        };
    let (report, analysis_timings) = match request.input {
        Input::Source(path) => {
            trace.begin("build_plan");
            let source = inspect_source_with_origins(&path, target, request.timings, || {
                trace.begin("publication")
            })
            .unwrap_or_else(|error| refuse(error));
            inspect(source.module(), &source, &mut trace)?
        }
        Input::Artifact(path, max_input_bytes) => {
            trace.begin("artifact_read");
            let bytes = crate::saved_program::input::read_artifact(&path, max_input_bytes)
                .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            trace.begin("artifact_decode");
            let saved = inspect_terminal_artifact(
                &bytes,
                terminal_codec::PsiLoadLimits {
                    max_input_bytes,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|error| refuse(error));
            inspect(saved.artifact.semantic_module(), &(), &mut trace)?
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
        trace.begin("wire_encode");
        let bytes =
            omega_source::analysis::wire::encode(&report).map_err(|error| error.to_string())?;
        trace.begin("wire_write");
        save(&path, &bytes)?;
    }
    trace.begin("render");
    render::print(&report, request.view);
    trace.finish(analysis_timings, request.config);
    Ok(())
}

// Write the binary wire report as a new file under its parent directory so
// `--wire` never clobbers an existing report on disk.
fn save(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use platform_custody::record_file::{RecordFileLimits, RecordFileRoot};
    let directory = path
        .parent()
        .filter(|parent_directory| !parent_directory.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = Path::new(path.file_name().ok_or("missing report file name")?);
    RecordFileRoot::open_directory(directory)
        .and_then(|root| {
            root.write_new(
                name,
                bytes,
                RecordFileLimits {
                    maximum_bytes: bytes.len(),
                },
            )
        })
        .map_err(|error| format!("cannot save report: {error}"))
}
