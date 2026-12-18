// Console adapter for `omega psi inspect` and `omega source complexity`.
//
// For `omega psi inspect`, we either compile a source program and extract the
// requested machine's Terminal Psi module (`InspectTerminalArguments::Source`,
// optionally writing the encoded `PSITERM\0` artifact to `--output`), or
// decode an existing `.psi` file from disk (`InspectTerminalArguments::Artifact`,
// with optional `--max-psi-input-bytes` cap and observation profile emit/verify).
// In both cases we print `terminal_summary`, synchronization projection and
// control summaries, and the lowercase hex `program_fingerprint`.
//
// For `omega source complexity`, we inspect the baseline (if `--compare` is
// given) and candidate sequentially so only one module is retained in memory
// at a time, print the measurement identity header and advisory reports,
// optionally screen external TSV measurements against `MeasurementIdentity`
// and BLAKE3 binary digests, and exit with status 1 if review is required.
//
// `inspection_error_exit_status` maps diagnostic refusals through
// `CompilerRequestOutcome::of_refusal` so `Incomplete` preserves exit code 2.

use std::path::Path;

use crate::arguments::{InspectTerminalArguments, inspect::ProfileAction};
use crate::inspection::{
    InspectTerminalRequest, inspect_terminal, inspect_terminal_artifact, terminal_summary,
};

use crate::diagnostic_output::DiagnosticOutput;

mod measurements;

fn format_selection(entry: Option<&omega_source::complexity::EntryIdentity>) -> String {
    entry.map_or_else(|| "none".to_owned(), ToString::to_string)
}

fn hex_digest(bytes: [u8; 32]) -> String {
    wire::crypto::blake3::Hash::from_bytes(bytes)
        .to_hex()
        .as_str()
        .to_owned()
}

pub(crate) fn complexity(
    arguments: crate::arguments::source::ComplexityArguments,
    diagnostics: DiagnosticOutput,
) {
    // Publish sequentially so a comparison retains only one module at a time.
    let inspect = |root: &Path| {
        let inspection = crate::inspection::inspect_source(
            root,
            arguments.target_name.as_deref(),
            arguments.machine.as_deref(),
        )
        .unwrap_or_else(|error| {
            std::process::exit(inspection_error_exit_status(&error, diagnostics))
        });
        let fingerprint = inspection.artifact.view().identity().program_fingerprint;
        let optimizations = inspection
            .optimizations
            .expect("source inspection retains effective optimization selections");
        let report = if let Some(name) = &arguments.helper {
            omega_source::complexity::analyze_helper(
                inspection.artifact.semantic_module(),
                name,
                arguments.budget,
                arguments.analysis_limit,
            )
            .unwrap_or_else(|error| {
                eprintln!("{error}");
                std::process::exit(1)
            })
        } else {
            omega_source::complexity::analyze(
                inspection.artifact.semantic_module(),
                arguments.budget,
                arguments.analysis_limit,
            )
        };
        (report, fingerprint, optimizations)
    };
    let baseline = arguments.compare.as_deref().map(inspect);
    let (current, after_fingerprint, after_optimizations) = inspect(&arguments.root_path);
    if let Some((previous, before_fingerprint, before_optimizations)) = baseline {
        let target =
            target::TargetProfile::from_omega_target_name(arguments.target_name.as_deref())
                .expect("inspected target");
        let identity = measurements::MeasurementIdentity {
            target_name: target.target_name().to_owned(),
            compiler_digest_hex: hex_digest(compiler_identity::compiler_identity()),
            compiler_version: env!("OMEGA_VERSION").to_owned(),
            compiler_commit: env!("OMEGA_COMMIT").to_owned(),
            selection_kind: if arguments.helper.is_some() {
                "helper"
            } else {
                "entry"
            },
            baseline_selection: format_selection(previous.entry()),
            candidate_selection: format_selection(current.entry()),
            baseline_psi_fingerprint: before_fingerprint.to_string(),
            candidate_psi_fingerprint: after_fingerprint.to_string(),
            baseline_optimizations_hex: hex_digest(before_optimizations.bytes()),
            candidate_optimizations_hex: hex_digest(after_optimizations.bytes()),
        };
        println!("{}", identity.render_header());
        println!("Baseline\n{}Current\n{}", previous.text(), current.text());
        let binary_files = arguments
            .baseline_binary
            .as_deref()
            .zip(arguments.candidate_binary.as_deref());
        let regression = arguments.measurements.as_ref().is_some_and(|path| {
            let (summary, review) = measurements::read(path, &identity, binary_files)
                .unwrap_or_else(|error| {
                    eprintln!("cannot compare measurements: {error}");
                    std::process::exit(1);
                });
            print!("{summary}");
            review
        });
        if let Some(reason) = current
            .review_against(&previous)
            .or(regression.then_some("measured regression"))
        {
            println!("Review required · {reason}");
            std::process::exit(1);
        }
        println!("Unchanged advisory evidence");
    } else {
        print!("{}", current.text());
    }
}

pub(crate) fn run(arguments: InspectTerminalArguments, diagnostics: DiagnosticOutput) {
    let (selected, result, output) = match arguments {
        InspectTerminalArguments::Source {
            machine,
            root_path,
            target_name,
            output,
        } => {
            let request = InspectTerminalRequest {
                root_path,
                machine,
                target_name,
            };
            (request.machine.clone(), inspect_terminal(&request), output)
        }
        InspectTerminalArguments::Artifact {
            path,
            max_psi_input_bytes,
            profile,
        } => {
            let bytes = read_artifact_or_exit(&path, max_psi_input_bytes);
            let inspection = inspect_terminal_artifact(
                &bytes,
                terminal_codec::PsiLoadLimits {
                    max_input_bytes: max_psi_input_bytes,
                    ..Default::default()
                },
            );
            if let (Ok(inspection), Some(action)) = (&inspection, profile)
                && let Err(error) = inspect_profile(
                    inspection.artifact.view().closed_module(),
                    action,
                    max_psi_input_bytes,
                )
            {
                eprintln!("cannot inspect Psi observation profile: {error}");
                std::process::exit(1);
            }
            ("artifact".to_owned(), inspection, None)
        }
    };
    let inspection = match result {
        Ok(inspection) => inspection,
        Err(error) => {
            let exit = inspection_error_exit_status(&error, diagnostics);
            std::process::exit(exit);
        }
    };
    if let Some(path) = output {
        if let Err(error) =
            terminal_codec::admit_psi_publication(inspection.artifact.semantic_module())
        {
            eprintln!("cannot publish Psi artifact: {error}");
            std::process::exit(1);
        }
        if let Err(error) = std::fs::write(path, inspection.artifact.to_bytes()) {
            eprintln!("cannot write Psi artifact: {error}");
            std::process::exit(1);
        }
    }
    print!(
        "{}",
        terminal_summary(&selected, inspection.artifact.semantic_module())
    );
    println!(
        "{}",
        inspection
            .artifact
            .closed_module()
            .synchronization_projection()
    );
    println!(
        "{}",
        inspection
            .artifact
            .closed_module()
            .synchronization_control()
    );
    let fingerprint = std::fmt::from_fn(|formatter| {
        for byte in inspection
            .artifact
            .view()
            .identity()
            .program_fingerprint
            .as_bytes()
        {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    });
    println!("psi program_fingerprint={fingerprint}");
}

fn read_artifact_or_exit(path: &Path, max_bytes: Option<u64>) -> Vec<u8> {
    crate::saved_program::input::read_artifact(path, max_bytes).unwrap_or_else(|error| {
        eprintln!("cannot read Psi artifact: {error}");
        std::process::exit(1);
    })
}

fn inspect_profile(
    module: &terminal_codec::ClosedTerminalModule,
    action: ProfileAction,
    max_bytes: Option<u64>,
) -> Result<(), String> {
    match action {
        ProfileAction::Emit(path) => {
            use platform_custody::record_file::{RecordFileLimits, RecordFileRoot};

            let bytes = module.observation_profile()?;
            let directory = path
                .parent()
                .filter(|dir| !dir.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let name = Path::new(path.file_name().ok_or("missing profile output file name")?);
            let refuse = |error| format!("cannot save {}: {error:?}", path.display());
            RecordFileRoot::open_directory(directory)
                .map_err(refuse)?
                .write_new(
                    name,
                    &bytes,
                    RecordFileLimits {
                        maximum_bytes: bytes.len(),
                    },
                )
                .map_err(refuse)
        }
        ProfileAction::Verify(path) => {
            let bytes = crate::saved_program::input::read_artifact(&path, max_bytes)
                .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            module.verify_observation_profile(&bytes)
        }
    }
}

pub(super) fn inspection_error_exit_status(
    error: &crate::inspection::InspectTerminalError,
    diagnostics: DiagnosticOutput,
) -> i32 {
    use crate::inspection::InspectTerminalError;
    match error {
        InspectTerminalError::Diagnostics(rows) => {
            eprintln!("{}", diagnostics.diagnostics(rows));
            i32::from(compiler::CompilerRequestOutcome::of_refusal(rows).halt_value())
        }
        InspectTerminalError::Artifact(_) => {
            eprintln!("{error}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::inspection_error_exit_status;
    use crate::diagnostic_output::DiagnosticOutput;
    use crate::inspection::InspectTerminalError;
    use diagnostics::Diagnostic;

    #[test]
    fn diagnostic_refusals_preserve_compiler_request_exit_statuses() {
        let output = DiagnosticOutput { verbose: false };
        let reject = InspectTerminalError::Diagnostics(vec![Diagnostic::error("bad source")]);
        assert_eq!(inspection_error_exit_status(&reject, output), 1);

        let incomplete_row = Diagnostic {
            exceeded_provision: Some(diagnostics::CoverageForm::ProofGoalSteps.exceeded_at(1, 100)),
            ..Diagnostic::error("search bound reached")
        };
        let incomplete = InspectTerminalError::Diagnostics(vec![incomplete_row.clone()]);
        assert_eq!(inspection_error_exit_status(&incomplete, output), 2);

        let mixed =
            InspectTerminalError::Diagnostics(vec![incomplete_row, Diagnostic::error("bad")]);
        assert_eq!(inspection_error_exit_status(&mixed, output), 1);
    }
}
