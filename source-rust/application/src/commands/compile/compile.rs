// Console adapter for compiling a source project (`omega build`, `--check`,
// `--emit-psi`) or publishing a saved `.psi` artifact (`--trusted-artifact`).
//
// Source builds delegate to `omega::build::execute_project_build` through
// `CliBuildObserver`, which streams diagnostics, test rosters, phase timings,
// and `--report-file` lines as each stage completes. Saved `.psi` inputs bypass source compilation and
// go directly through `saved_program::input::open_trusted_program` and
// `saved_program::publish`. Non-`Complete` outcomes exit with
// `CompilerRequestOutcome::halt_value()` so scripts can distinguish `Reject`
// (1), `Incomplete` (2), and `InternalFailure` (3).
//
// Scope boundary: source project preparation, admission, compilation, and
// publication live in `omega::build` so the CLI and Rust release callers run
// the exact same path.

use crate::arguments::CompileArguments;
use crate::diagnostic_output::DiagnosticOutput;
use crate::saved_program::SavedProgramError;
use artifacts::compile_timings::{CompileTimings, PhaseTiming};
use compiler::CompilerRequestOutcome;
use compiler::stage_validators::{NativeValidationError, StageValidator};
use diagnostics::Diagnostic;
use omega::build::{
    BuildObserver, CommittedProductKind, CommittedTarget, ExecutionOptions, ProjectBuildMode,
    ProjectBuildRequest, TargetSelection, batch_outcome, execute_project_build,
};
use package_compilation::optimization_requests::OptimizationSelections;
use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;
use target::TargetProfile;

struct Timeline {
    started: Instant,
    enabled: bool,
    spans: Vec<(&'static str, u128, u128)>, // `(label, start_us, end_us)` relative to `started`.
}

impl Timeline {
    fn new(started: Instant, enabled: bool) -> Self {
        Self {
            started,
            enabled,
            spans: Vec::new(),
        }
    }

    fn record<T>(&mut self, label: &'static str, work: impl FnOnce() -> T) -> T {
        if !self.enabled {
            return work();
        }
        let start = self.started.elapsed().as_micros();
        let value = work();
        let end = self.started.elapsed().as_micros();
        self.spans.push((label, start, end));
        value
    }

    fn print(&self) {
        if self.spans.is_empty() {
            return;
        }
        let mut buffer = String::with_capacity(self.spans.len() * 64);
        for &(label, start, end) in &self.spans {
            let _ = writeln!(
                buffer,
                "{:>8.3}..{:>8.3} ms ({:>8.3} ms)  timeline / {label}",
                start as f64 / 1_000.0,
                end as f64 / 1_000.0,
                end.saturating_sub(start) as f64 / 1_000.0,
            );
        }
        let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), buffer.as_bytes());
    }
}

pub(crate) fn list_profiles(path: &Path) {
    match package_compilation::source_assembly::list_build_profiles(path) {
        Ok(names) => {
            for name in names {
                println!("{name}");
            }
        }
        Err(diagnostics) => {
            for diagnostic in diagnostics {
                eprintln!("{diagnostic}");
            }
            std::process::exit(1);
        }
    }
}

pub(crate) fn run(arguments: CompileArguments, output: DiagnosticOutput) {
    if arguments
        .root_path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
    {
        let outcome = build_saved(arguments).unwrap_or_else(|error| {
            eprintln!("{error}");
            error.outcome()
        });
        if outcome != CompilerRequestOutcome::Complete {
            std::process::exit(i32::from(outcome.halt_value()));
        }
        return;
    }
    let started = Instant::now();
    let outcome = compile_project(&arguments, output, started);
    if arguments.timings {
        print_work_counters();
        print_elapsed(started);
    }
    if outcome != CompilerRequestOutcome::Complete {
        std::process::exit(i32::from(outcome.halt_value()));
    }
}

fn project_request(arguments: &CompileArguments) -> ProjectBuildRequest {
    let mode = if let Some(path) = &arguments.emit_psi {
        ProjectBuildMode::EmitPsi {
            path: path.clone(),
            max_bytes: arguments.max_psi_output_bytes,
            omit_proof_certificates: arguments.omit_proof_certificates,
        }
    } else if arguments.check_only {
        ProjectBuildMode::Check {
            floor_only: arguments.floor_only,
            verify: arguments.verify,
        }
    } else {
        ProjectBuildMode::Build
    };
    ProjectBuildRequest {
        root_path: arguments.root_path.clone(),
        staged_build: arguments.staged_build,
        build_dir: arguments.build_dir.clone(),
        targets: TargetSelection::Named(arguments.target_names.clone()),
        mode,
        offline: arguments.offline,
        compare_tests: arguments.compare_tests,
        test_psi_work_budget: arguments.psi_work_budget,
        test_selection: arguments.test_selection.clone(),
        programs: arguments.programs.clone(),
        network: arguments.network,
        profile_name: arguments.profile_name.clone(),
        build_arguments: arguments.build_arguments.clone(),
        build_inputs: arguments.build_inputs.clone(),
        build_directories: arguments.build_directories.clone(),
        stage_validators: arguments.stage_validators.clone(),
        installation_assumptions: Vec::new(),
        stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy::Enabled,
    }
}

struct CliBuildObserver<'a> {
    arguments: &'a CompileArguments,
    output: DiagnosticOutput,
    report: &'a mut String, // Accumulated plain-text report written to `--report-file` if requested.
    timeline: Timeline,
}

impl BuildObserver for CliBuildObserver<'_> {
    fn record_timeline<T>(&mut self, label: &'static str, work: impl FnOnce() -> T) -> T {
        self.timeline.record(label, work)
    }

    fn finish_interval(&mut self, label: &'static str) {
        if self.timeline.enabled
            && let Some(&(_, _, start)) = self.timeline.spans.last()
        {
            let end = self.timeline.started.elapsed().as_micros();
            self.timeline.spans.push((label, start, end));
        }
    }

    fn on_subject_start(&mut self, root: &Path) {
        if self.arguments.check_only {
            writeln!(self.report, "validation subject: {}", root.display()).unwrap();
        }
    }

    fn on_disabled_default_optimizations(&mut self, disabled: &OptimizationSelections) {
        if *disabled == OptimizationSelections::default_enabled() {
            eprintln!("warning: all default optimizations disabled");
        } else {
            let names: Vec<_> = disabled
                .as_slice()
                .iter()
                .map(|optimization| optimization.build_case_name())
                .collect();
            eprintln!(
                "warning: default optimizations disabled: {}",
                names.join(", ")
            );
        }
    }

    fn on_test_plan_rows(&mut self, rows: &[String]) {
        for row in rows {
            eprintln!("{row}");
            writeln!(self.report, "{row}").unwrap();
        }
    }

    fn on_phase_timings(&mut self, scope: &str, timings: &CompileTimings) {
        if self.arguments.timings {
            print_phases(scope, timings);
        }
    }

    fn on_published_psi(
        &mut self,
        scope: &str,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
    ) {
        if self.arguments.report_file.is_some() {
            writeln!(
                self.report,
                "{} scope={scope}",
                artifact.closed_module().synchronization_projection()
            )
            .unwrap();
        }
    }

    fn on_target_advisories(&mut self, advisories: &[Diagnostic]) {
        if !advisories.is_empty() {
            let mut text = String::new();
            diagnostics::write_diagnostics(&mut text, advisories).unwrap();
            eprintln!("{text}");
        }
    }

    fn on_target_start(&mut self, profile: TargetProfile, batch: bool) {
        if batch {
            println!("target {}:", profile.target_name());
        }
    }

    fn on_target_complete(&mut self, root: &Path, committed: CommittedTarget, _batch: bool) {
        let profile = committed.profile;
        let report_name = if self.arguments.target_names.is_empty() {
            "host default"
        } else {
            profile.target_name()
        };
        if self.arguments.timings && !committed.validations.is_empty() {
            eprintln!("{} validator rows", committed.validations.len());
        }
        let mut summary = format!(
            "compiled {} source file(s) from {}",
            committed.file_count,
            root.display()
        );
        if committed.kind != CommittedProductKind::Psi {
            write!(summary, "; wrote_output={}", committed.wrote_output).unwrap();
        }
        for dependency in &committed.validated_dependencies {
            write!(
                summary,
                "\nvalidated package {} ({}, {})",
                dependency.package_name, dependency.purpose, dependency.target_name
            )
            .unwrap();
        }

        let mut publications = String::new();
        if committed.kind == CommittedProductKind::NativeExecutable {
            if let Some(manifest) = &committed.psi_manifest {
                writeln!(publications, "Psi manifest {manifest}").unwrap();
            }
            if let Some(package) = &committed.macos_package_path {
                let kind = if profile.is_ios() { "iOS" } else { "macOS" };
                writeln!(
                    publications,
                    "published {kind} package to {}",
                    package.display()
                )
                .unwrap();
            } else if let Some(executable) = &committed.executable_path {
                let kind = if profile == TargetProfile::AlphaBootstrap {
                    "Alpha tape"
                } else {
                    "native output"
                };
                writeln!(publications, "published {kind} to {}", executable.display()).unwrap();
            }
        }
        if let Some(statistics) = &committed.optimization_report {
            eprintln!("{statistics}");
            writeln!(self.report, "{statistics}").unwrap();
        }
        if let Some(completed_outputs_directory) = &committed.completed_outputs_dir {
            writeln!(
                publications,
                "published completed build outputs to {}",
                completed_outputs_directory.display()
            )
            .unwrap();
        }

        writeln!(
            self.report,
            "product: {}\ntarget: {report_name}",
            committed.kind.report_label()
        )
        .unwrap();
        for test in &committed.test_roster {
            eprintln!("{test}");
            writeln!(self.report, "{test}").unwrap();
        }
        writeln!(self.report, "{summary}").unwrap();
        if committed.kind != CommittedProductKind::NativeExecutable {
            println!("{summary}");
        }
        print!("{publications}");
        self.report.push_str(&publications);
        self.report.push_str(&committed.process_evidence);
        for row in &committed.validations {
            println!("{row}");
            writeln!(self.report, "{row}").unwrap();
        }
    }

    fn on_target_failed(
        &mut self,
        profile: TargetProfile,
        error: NativeValidationError,
        batch: bool,
    ) {
        let name = profile.target_name();
        let report_name = if self.arguments.target_names.is_empty() {
            "host default"
        } else {
            name
        };
        let message = match &error {
            // Distinct tests can fail for the same reason. Keep the requested roster in order.
            NativeValidationError::Compilation(rows) if self.arguments.compare_tests => {
                self.output.ordered(rows).to_string()
            }
            NativeValidationError::Compilation(rows) => self.output.diagnostics(rows).to_string(),
            NativeValidationError::Unavailable(row) => self
                .output
                .diagnostics(std::slice::from_ref(row))
                .to_string(),
            NativeValidationError::Failed(rows) => rows
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        };
        eprintln!("{message}");
        writeln!(self.report, "target: {report_name}\nfailed: {message}").unwrap();
        if batch {
            println!("target {name} failed");
        }
    }

    fn on_psi_saved(&mut self, profiles: &[TargetProfile], identity: &str, _path: &Path) {
        for profile in profiles {
            println!("Psi manifest {identity}");
            writeln!(
                self.report,
                "target: {}\nPsi manifest {identity}",
                profile.target_name()
            )
            .unwrap();
        }
    }

    fn on_batch_failures(&mut self, total_targets: usize, failed_targets: &[&'static str]) {
        eprintln!(
            "{} of {total_targets} targets failed: {}",
            failed_targets.len(),
            failed_targets.join(", ")
        );
    }

    fn on_preparation_failed(&mut self, diagnostics: &[Diagnostic]) {
        let name = self
            .arguments
            .target_names
            .first()
            .map(String::as_str)
            .unwrap_or("host default");
        let message = self.output.diagnostics(diagnostics);
        eprintln!("{message}");
        writeln!(self.report, "target: {name}\nfailed: {message}").unwrap();
    }
}

fn compile_project(
    arguments: &CompileArguments,
    output: DiagnosticOutput,
    started: Instant,
) -> CompilerRequestOutcome {
    let mut report = String::new();
    if arguments.stage_validators.enumerates_every() {
        let names: Vec<_> = StageValidator::ROSTER
            .iter()
            .map(|row| row.name())
            .collect();
        writeln!(
            report,
            "stage validator roster (omega {} {}): {}",
            env!("OMEGA_VERSION"),
            env!("OMEGA_COMMIT"),
            names.join(", ")
        )
        .unwrap();
        print!("{report}");
    }

    let request = project_request(arguments);
    let options = ExecutionOptions {
        timings: arguments.timings,
        capture_process_evidence: arguments.report_file.is_some(),
        log_check_subjects_to_stderr: true,
    };
    let mut observer = CliBuildObserver {
        arguments,
        output,
        report: &mut report,
        timeline: Timeline::new(started, arguments.timings),
    };
    let summary = build_consent::source_acquisition::capture::reads::with_source_reads(|| {
        execute_project_build(&request, &options, &mut observer)
    });
    crate::commands::report_unused_imports(&summary.file_imports);
    if summary.outcome == CompilerRequestOutcome::Complete {
        crate::commands::report_unused_declarations(&summary.declaration_usage);
    }
    let timeline = observer.timeline;
    if let Some(path) = &arguments.report_file {
        write_report_or_exit(path, &report);
    }
    if arguments.timings {
        timeline.print();
    }
    summary.outcome
}

fn build_saved(arguments: CompileArguments) -> Result<CompilerRequestOutcome, SavedProgramError> {
    let authorization = crate::saved_program::input::open_trusted_program(
        &arguments.root_path,
        arguments.trusted_artifact.as_deref(),
        arguments.max_psi_input_bytes,
    )?;
    let profiles = TargetSelection::Named(arguments.target_names.clone()).resolve_profiles()?;
    let publications = crate::saved_program::publish(
        authorization,
        &arguments.root_path,
        arguments.build_dir.as_deref(),
        &profiles,
    )?;
    let outcomes = publications
        .into_iter()
        .map(|publication| match publication.executable {
            Ok(path) => {
                if publication.profile == TargetProfile::AlphaBootstrap {
                    println!("published Alpha tape to {}", path.display());
                } else {
                    println!("executable {}", path.display());
                }
                CompilerRequestOutcome::Complete
            }
            Err(error) => {
                if profiles.len() > 1 {
                    eprintln!(
                        "target {} failed: {error}",
                        publication.profile.target_name()
                    );
                } else {
                    eprintln!("{error}");
                }
                error.outcome()
            }
        });
    Ok(batch_outcome(outcomes))
}

fn write_rate(formatter: &mut std::fmt::Formatter<'_>, units_per_second: f64) -> std::fmt::Result {
    if units_per_second >= 100_000_000.0 {
        write!(formatter, "{:.0}M", units_per_second / 1_000_000.0)
    } else if units_per_second >= 1_000_000.0 {
        write!(formatter, "{:.1}M", units_per_second / 1_000_000.0)
    } else if units_per_second >= 10_000.0 {
        write!(formatter, "{:.0}k", units_per_second / 1_000.0)
    } else if units_per_second >= 1_000.0 {
        write!(formatter, "{:.1}k", units_per_second / 1_000.0)
    } else {
        write!(formatter, "{:.0}", units_per_second)
    }
}

fn has_boundary_summary(phase: &PhaseTiming) -> bool {
    (phase.input_units.is_some() && phase.input_kind.is_some())
        || (phase.output_units.is_some() && phase.output_kind.is_some())
}

fn boundary_summary(phase: &PhaseTiming) -> impl std::fmt::Display + '_ {
    std::fmt::from_fn(move |formatter| {
        match (
            phase.input_units,
            phase.input_kind,
            phase.output_units,
            phase.output_kind,
        ) {
            (Some(input_units), Some(input_kind), Some(output_units), Some(output_kind)) => {
                write!(
                    formatter,
                    "{input_units} {input_kind} -> {output_units} {output_kind}"
                )?;
            }
            (Some(input_units), Some(input_kind), _, _) => {
                write!(formatter, "{input_units} {input_kind}")?;
            }
            (_, _, Some(output_units), Some(output_kind)) => {
                write!(formatter, "-> {output_units} {output_kind}")?;
            }
            _ => return Ok(()),
        }
        if let (Some(input_units), Some(input_kind)) = (phase.input_units, phase.input_kind)
            && input_units > 0
            && phase.microseconds > 0
        {
            let input_units_per_second =
                (input_units as f64) * 1_000_000.0 / (phase.microseconds as f64);
            formatter.write_str(", ")?;
            write_rate(formatter, input_units_per_second)?;
            write!(formatter, " {input_kind}/s")?;
        }
        Ok(())
    })
}

pub(crate) fn print_phases(scope: &str, timings: &CompileTimings) {
    let phases = timings.phases();
    if phases.is_empty() {
        return;
    }
    let mut buffer = String::with_capacity(phases.len() * 96);
    for phase in phases {
        // Keep the established stage identity while showing where the
        // named preparation stage fits in the human Product trace.
        let stage = if scope == "Product (source)"
            && phase.phase.starts_with("typed-source-preparation:")
        {
            "Psi 04: "
        } else {
            ""
        };
        if has_boundary_summary(phase) {
            let _ = writeln!(
                buffer,
                "{:>10.3} ms  {scope} / {stage}{}  [n={}]  ({})",
                phase.microseconds as f64 / 1_000.0,
                phase.phase,
                phase.measurements,
                boundary_summary(phase)
            );
        } else {
            let _ = writeln!(
                buffer,
                "{:>10.3} ms  {scope} / {stage}{}  [n={}]",
                phase.microseconds as f64 / 1_000.0,
                phase.phase,
                phase.measurements
            );
        }
    }
    let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), buffer.as_bytes());
}

fn print_work_counters() {
    let counts = artifacts::compile_timings::counters::compile_work_counters();
    eprintln!(
        "Work counters: kernel_verifications={} join_prepares={} join_plan_discards={} result_summary_evals={} compile_time_judgments={} lowered_machines={}",
        counts.kernel_verifications,
        counts.join_prepares,
        counts.join_plan_discards,
        counts.result_summary_evals,
        counts.compile_time_judgments,
        counts.lowered_machines,
    );
}

fn print_elapsed(started: Instant) {
    eprintln!(
        "{:>10.3} ms  total elapsed",
        started.elapsed().as_secs_f64() * 1_000.0
    );
}

fn write_report_or_exit(path: &Path, contents: &str) {
    let result = (|| -> std::io::Result<()> {
        if let Some(parent) = path
            .parent()
            .filter(|candidate| !candidate.as_os_str().is_empty())
        {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, contents)
    })();
    if let Err(error) = result {
        eprintln!(
            "cannot write compile report to `{}`: {error}",
            path.display()
        );
        std::process::exit(1);
    }
}
