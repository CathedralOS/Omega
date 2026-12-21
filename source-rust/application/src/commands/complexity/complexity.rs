// Console adapter for `omega source complexity`.
// Publish the baseline and candidate sequentially. Only the advisory report
// and comparison identity survive each inspection. Screen external evidence
// after both inspections succeed.

use std::path::Path;

use crate::arguments::source::ComplexityArguments;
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

pub(crate) fn run(arguments: ComplexityArguments, diagnostics: DiagnosticOutput) {
    let inspect = |root: &Path| {
        let inspection = crate::inspection::inspect_source(
            root,
            arguments.target_name.as_deref(),
            arguments.machine.as_deref(),
        )
        .unwrap_or_else(|error| {
            std::process::exit(super::inspection_error_exit_status(&error, diagnostics))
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
