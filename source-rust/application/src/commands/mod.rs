// Console adapters for `omega` subcommands.
//
// Each submodule translates a validated `arguments::Invocation` variant into
// calls on `omega::build`, `package_manager`, `execution`, `inspection`, or
// `omega_source`, formats human-readable or machine-readable output, and maps
// failure verdicts to the CLI's documented exit codes. Commands share the
// inspection refusal mapping and warning printers for unused imports and
// unused declarations here.
//
// Scope boundary: compiler semantics, package transactions, and artifact
// admission do not live here. Keep these modules thin presentation and exit
// adapters over the library crates.

#[path = "analyze/analyze.rs"]
pub(crate) mod analyze;
#[path = "chi/chi.rs"]
pub(crate) mod chi;
#[path = "compile/compile.rs"]
pub(crate) mod compile;
#[path = "complexity/complexity.rs"]
pub(crate) mod complexity;
pub(crate) mod format;
#[path = "inspect/inspect.rs"]
pub(crate) mod inspect;
#[path = "packages/packages.rs"]
pub(crate) mod packages;
pub(crate) mod parse;
pub(crate) mod rewrite;
#[path = "run/run.rs"]
pub(crate) mod run;

pub(crate) fn report_unused_imports(imports: &project_build::FileImportAdvisories) {
    let warnings = imports.warnings();
    if !warnings.is_empty() {
        let mut text = String::new();
        diagnostics::write_diagnostics(&mut text, &warnings).expect("writing to a String succeeds");
        eprintln!("{text}");
    }
}

pub(crate) fn report_unused_declarations(declarations: &project_build::DeclarationUsageAdvisories) {
    let warnings = declarations.warnings();
    if !warnings.is_empty() {
        let mut text = String::new();
        diagnostics::write_diagnostics(&mut text, &warnings).expect("writing to a String succeeds");
        eprintln!("{text}");
    }
}

fn inspection_error_exit_status(
    error: &crate::inspection::InspectTerminalError,
    diagnostics: crate::diagnostic_output::DiagnosticOutput,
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
