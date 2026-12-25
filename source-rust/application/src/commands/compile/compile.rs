// Console adapter for compiling a source project (`omega build`, `--check`,
// `--emit-psi`) or publishing a saved `.psi` artifact (`--trusted-artifact`).
//
// Source builds delegate to `omega::build::execute_project_build` through
// `CliBuildObserver`, which streams diagnostics, test rosters, phase timings
// (human-readable or TSV), `--dump-*` IR summaries, and `--report-file` lines
// as each stage completes. Saved `.psi` inputs bypass source compilation and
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
        for &(label, start, end) in &self.spans {
            eprintln!(
                "{:>8.3}..{:>8.3} ms ({:>8.3} ms)  timeline / {label}",
                start as f64 / 1_000.0,
                end as f64 / 1_000.0,
                end.saturating_sub(start) as f64 / 1_000.0,
            );
        }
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
        .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"))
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
    let (outcome, source_bytes) = compile_project(&arguments, output, started);
    if arguments.timings || arguments.stats {
        print_work_counters();
        if arguments.stats {
            print_process_stats(started, source_bytes);
        }
        print_elapsed(started);
    }
    if arguments.timings_tsv {
        print_work_counters_tsv(started);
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
        }
    } else if arguments.check_only {
        ProjectBuildMode::Check {
            floor_only: arguments.floor_only,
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
        optimization_rollback: arguments.optimization_rollback.clone(),
        stage_validators: arguments.stage_validators.clone(),
        installation_assumptions: arguments.installation_assumptions.clone(),
    }
}

struct CliBuildObserver<'a> {
    arguments: &'a CompileArguments,
    output: DiagnosticOutput,
    report: &'a mut String, // Accumulated plain-text report written to `--report-file` if requested.
    timeline: Timeline,
    source_bytes: u64, // Sum of phase `bytes` inputs, used to compute MB/s under `--stats`.
}

impl BuildObserver for CliBuildObserver<'_> {
    fn wants_optimization_report(&self) -> bool {
        self.arguments.stats
    }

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
        if self.arguments.stats {
            for phase in timings.phases() {
                if phase.input_kind == Some("bytes")
                    && let Some(bytes) = phase.input_units
                {
                    self.source_bytes = self.source_bytes.saturating_add(bytes);
                }
            }
        }
        if self.arguments.timings || self.arguments.stats {
            print_phases(scope, timings);
        }
        if self.arguments.timings_tsv {
            print_phases_tsv(scope, timings);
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
        if self.arguments.dump_psi {
            eprintln!("=== dump-psi ({scope}) ===");
            eprint!(
                "{}",
                crate::inspection::terminal_summary(scope, artifact.semantic_module())
            );
        }
        if self.arguments.dump_checked {
            eprintln!("=== dump-checked ({scope}) ===");
            eprintln!("{}", format_checked_summary(artifact));
        }
        if self.arguments.dump_psi_opt {
            eprintln!("=== dump-psi-opt ({scope}) ===");
            eprintln!("{}", format_psi_opt_summary(artifact));
        }
        if self.arguments.dump_published {
            eprintln!("=== dump-published ({scope}) ===");
            eprintln!("{}", format_published_summary(artifact));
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
        if let Some(receipt) = &committed.rollback {
            writeln!(publications, "optimizer rollback: {receipt}").unwrap();
        }
        if let Some(dir) = &committed.completed_outputs_dir {
            writeln!(
                publications,
                "published completed build outputs to {}",
                dir.display()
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
        for row in self
            .arguments
            .installation_assumptions
            .iter()
            .filter(|row| row.profile() == profile)
        {
            writeln!(self.report, "{}", assumption_text(row)).unwrap();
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
) -> (CompilerRequestOutcome, u64) {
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
    for row in &arguments.installation_assumptions {
        println!("{}", assumption_text(row));
    }

    if arguments.timings_tsv {
        print_timings_tsv_header();
    }

    let request = project_request(arguments);
    let options = ExecutionOptions {
        timings: arguments.timings || arguments.timings_tsv || arguments.stats,
        capture_process_evidence: arguments.report_file.is_some(),
        log_check_subjects_to_stderr: true,
    };
    let mut observer = CliBuildObserver {
        arguments,
        output,
        report: &mut report,
        timeline: Timeline::new(started, arguments.timings),
        source_bytes: 0,
    };
    let summary = build_consent::source_acquisition::capture::reads::with_source_reads(|| {
        execute_project_build(&request, &options, &mut observer)
    });
    crate::commands::report_unused_imports(&summary.file_imports);
    if summary.outcome == CompilerRequestOutcome::Complete {
        crate::commands::report_unused_declarations(&summary.declaration_usage);
    }
    let source_bytes = observer.source_bytes;
    let timeline = observer.timeline;
    if let Some(path) = &arguments.report_file {
        write_report_or_exit(path, &report);
    }
    if arguments.timings {
        timeline.print();
    }
    (summary.outcome, source_bytes)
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

const TIMINGS_TSV_HEADER: &str = "# omega-timings-tsv/1\tscope\tstage\telapsed_us\tmeasurements\tinput_units\tinput_kind\toutput_units\toutput_kind";

fn print_timings_tsv_header() {
    eprintln!("{TIMINGS_TSV_HEADER}");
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
            (Some(input), Some(in_kind), Some(output), Some(out_kind)) => {
                write!(formatter, "{input} {in_kind} -> {output} {out_kind}")?;
            }
            (Some(input), Some(in_kind), _, _) => {
                write!(formatter, "{input} {in_kind}")?;
            }
            (_, _, Some(output), Some(out_kind)) => {
                write!(formatter, "-> {output} {out_kind}")?;
            }
            _ => return Ok(()),
        }
        if let (Some(input), Some(in_kind)) = (phase.input_units, phase.input_kind)
            && input > 0
            && phase.microseconds > 0
        {
            let rate = (input as f64) * 1_000_000.0 / (phase.microseconds as f64);
            formatter.write_str(", ")?;
            write_rate(formatter, rate)?;
            write!(formatter, " {in_kind}/s")?;
        }
        Ok(())
    })
}

fn sanitize_tsv_field(value: &str) -> std::borrow::Cow<'_, str> {
    if value
        .bytes()
        .any(|byte| matches!(byte, b'\t' | b'\n' | b'\r'))
    {
        std::borrow::Cow::Owned(value.replace(['\t', '\n', '\r'], " "))
    } else {
        std::borrow::Cow::Borrowed(value)
    }
}

fn opt_u64_or_dash(value: Option<u64>) -> impl std::fmt::Display {
    std::fmt::from_fn(move |formatter| match value {
        Some(units) => write!(formatter, "{units}"),
        None => formatter.write_str("-"),
    })
}

pub(crate) fn print_phases(scope: &str, timings: &CompileTimings) {
    for phase in timings.phases() {
        // Keep the established TSV stage identity while showing where the
        // named preparation stage fits in the human Product trace.
        let stage = if scope == "Product (source)"
            && phase.phase.starts_with("typed-source-preparation:")
        {
            "Psi 04: "
        } else {
            ""
        };
        if has_boundary_summary(phase) {
            eprintln!(
                "{:>10.3} ms  {scope} / {stage}{}  [n={}]  ({})",
                phase.microseconds as f64 / 1_000.0,
                phase.phase,
                phase.measurements,
                boundary_summary(phase)
            );
        } else {
            eprintln!(
                "{:>10.3} ms  {scope} / {stage}{}  [n={}]",
                phase.microseconds as f64 / 1_000.0,
                phase.phase,
                phase.measurements
            );
        }
    }
}

fn print_phases_tsv(scope: &str, timings: &CompileTimings) {
    let scope = sanitize_tsv_field(scope);
    for phase in timings.phases() {
        let stage = sanitize_tsv_field(&phase.phase);
        let input_units = opt_u64_or_dash(phase.input_units);
        let input_kind = phase.input_kind.unwrap_or("-");
        let output_units = opt_u64_or_dash(phase.output_units);
        let output_kind = phase.output_kind.unwrap_or("-");
        eprintln!(
            "{scope}\t{stage}\t{}\t{}\t{input_units}\t{input_kind}\t{output_units}\t{output_kind}",
            phase.microseconds, phase.measurements
        );
    }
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

fn print_work_counters_tsv(started: Instant) {
    let counts = artifacts::compile_timings::counters::compile_work_counters();
    eprintln!(
        "# omega-timings-counters/1\tkernel_verifications={}\tjoin_prepares={}\tjoin_plan_discards={}\tresult_summary_evals={}\tcompile_time_judgments={}\tlowered_machines={}\ttotal_elapsed_us={}",
        counts.kernel_verifications,
        counts.join_prepares,
        counts.join_plan_discards,
        counts.result_summary_evals,
        counts.compile_time_judgments,
        counts.lowered_machines,
        started.elapsed().as_micros(),
    );
}

fn print_elapsed(started: Instant) {
    eprintln!(
        "{:>10.3} ms  total elapsed",
        started.elapsed().as_secs_f64() * 1_000.0
    );
}

#[derive(Debug, Default, PartialEq, Eq)]
struct ProcessResourceStats {
    peak_rss_kib: Option<u64>, // Linux `/proc/self/status` `VmHWM` in KiB; `None` on non-Linux hosts.
    minor_faults: Option<u64>, // Linux `/proc/self/stat` field 10 (`minflt`).
    major_faults: Option<u64>, // Linux `/proc/self/stat` field 12 (`majflt`).
}

fn parse_proc_status_vm_hwm_kib(status: &str) -> Option<u64> {
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let value = rest.split_whitespace().next()?;
            return value.parse().ok();
        }
    }
    None
}

/// Parse Linux `/proc/self/stat` fields 10 (`minflt`) and 12 (`majflt`).
/// Splits after the last `')'` so process names containing spaces or
/// parentheses never shift field indices.
fn parse_proc_stat_page_faults(stat: &str) -> Option<(u64, u64)> {
    let after_comm = stat.rsplit_once(')')?.1;
    let mut fields = after_comm.split_whitespace();
    // Fields after `(comm)` start at field 3 (`state`):
    // 3=state(0), 4=ppid(1), 5=pgrp(2), 6=session(3), 7=tty_nr(4),
    // 8=tpgid(5), 9=flags(6), 10=minflt(7), 11=cminflt(8), 12=majflt(9).
    let minflt = fields.nth(7)?.parse().ok()?;
    let majflt = fields.nth(1)?.parse().ok()?;
    Some((minflt, majflt))
}

fn read_process_resource_stats() -> ProcessResourceStats {
    let peak_rss_kib = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|text| parse_proc_status_vm_hwm_kib(&text));
    let faults = std::fs::read_to_string("/proc/self/stat")
        .ok()
        .and_then(|text| parse_proc_stat_page_faults(&text));
    ProcessResourceStats {
        peak_rss_kib,
        minor_faults: faults.map(|(min, _)| min),
        major_faults: faults.map(|(_, maj)| maj),
    }
}

fn print_process_stats(started: Instant, source_bytes: u64) {
    let elapsed_secs = started.elapsed().as_secs_f64();
    #[cfg(feature = "allocation-stats")]
    let allocations = crate::allocation_stats::requests();
    let resource_stats = read_process_resource_stats();
    let mut line = String::new();
    let push_sep = |buffer: &mut String| {
        if !buffer.is_empty() {
            buffer.push(' ');
        }
    };
    if source_bytes > 0 {
        if elapsed_secs > 0.0 {
            let mb_per_s = (source_bytes as f64) / (1_000_000.0 * elapsed_secs);
            let _ = write!(line, "source_bytes={source_bytes} ({mb_per_s:.2} MB/s)");
        } else {
            let _ = write!(line, "source_bytes={source_bytes}");
        }
    }
    if let Some(kib) = resource_stats.peak_rss_kib {
        push_sep(&mut line);
        let _ = write!(line, "peak_rss_kib={kib}");
    }
    if let Some(minflt) = resource_stats.minor_faults {
        push_sep(&mut line);
        let _ = write!(line, "minor_faults={minflt}");
    }
    if let Some(majflt) = resource_stats.major_faults {
        push_sep(&mut line);
        let _ = write!(line, "major_faults={majflt}");
    }
    #[cfg(feature = "allocation-stats")]
    {
        push_sep(&mut line);
        let _ = write!(line, "allocation_requests={allocations}");
    }
    if !line.is_empty() {
        eprintln!("Process stats: {line}");
    }
}

use crate::inspection::format_entry;

fn format_checked_summary(artifact: &terminal_codec::CanonicalTerminalArtifact) -> String {
    let module = artifact.semantic_module();
    let blocks: usize = module
        .machines
        .iter()
        .map(|machine| machine.blocks.len())
        .sum();
    let evidence_seals = artifact
        .published_evidence()
        .map_or(0, |evidence| evidence.seals.len());
    format!(
        "checked verdict=ok machines={} blocks={} ops={} evidence_seals={} contained_admitted={} requires_host_trust={} provider_candidates={} boundaries={} entry={}",
        module.machines.len(),
        blocks,
        module.operation_count(),
        evidence_seals,
        artifact.admitted_for_contained_interpretation(),
        artifact.requires_host_trust(),
        module.interfaces.provider_candidates.len(),
        module.interfaces.boundary_machines.len(),
        format_entry(module.entry),
    )
}

fn format_psi_opt_summary(artifact: &terminal_codec::CanonicalTerminalArtifact) -> String {
    let opt = artifact.optimization();
    let passes = opt.selections().as_slice();
    let state = if passes.is_empty() {
        "bypassed"
    } else {
        "enabled"
    };
    let pass_names = std::fmt::from_fn(move |formatter| {
        if passes.is_empty() {
            return formatter.write_str("none");
        }
        for (index, pass) in passes.iter().enumerate() {
            if index > 0 {
                formatter.write_str(",")?;
            }
            formatter.write_str(pass.name())?;
        }
        Ok(())
    });
    let changed = opt.input_semantic() != opt.output_semantic();
    format!(
        "psi-opt opt={state} passes={pass_names} count={} changed={changed} optimization_bytes={} input_semantic={} output_semantic={} execution_identity={:?}",
        passes.len(),
        artifact.optimization_bytes().len(),
        opt.input_semantic().program_fingerprint,
        opt.output_semantic().program_fingerprint,
        opt.identity(),
    )
}

fn format_published_summary(artifact: &terminal_codec::CanonicalTerminalArtifact) -> String {
    let module = artifact.semantic_module();
    let blocks: usize = module
        .machines
        .iter()
        .map(|machine| machine.blocks.len())
        .sum();
    format!(
        "published identity={} semantic_bytes={} optimization_bytes={} machines={} blocks={} ops={} types={} domains={} services={} boundaries={} entry={}",
        artifact.manifest().identity(),
        artifact.semantic_bytes().len(),
        artifact.optimization_bytes().len(),
        module.machines.len(),
        blocks,
        module.operation_count(),
        module.types.structural_types.len(),
        module.types.structural_domains.len(),
        module.interfaces.services.len(),
        module.interfaces.boundary_machines.len(),
        format_entry(module.entry),
    )
}

fn assumption_text(row: &installation_conditions::InstallationEnvironmentAssumption) -> String {
    let sha256_hex = std::fmt::from_fn(|formatter| {
        for byte in row.environment_description_sha256() {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    });
    format!(
        "Caller assumption (not proof or observation): {}; entry {:?}; installation {:?}; target {}; Psi {}; environment SHA-256 {sha256_hex}; source {}; caller {}",
        row.description(),
        row.entry(),
        row.installation(),
        row.profile().target_name(),
        row.psi().program_fingerprint,
        row.source_provenance(),
        row.caller_provenance()
    )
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

#[cfg(test)]
mod tests {
    use super::{parse_proc_stat_page_faults, parse_proc_status_vm_hwm_kib};

    #[test]
    fn parses_proc_status_vm_hwm_and_proc_stat_faults() {
        let status = "Name:\tomega\nVmPeak:\t  123456 kB\nVmHWM:\t   45678 kB\n";
        assert_eq!(parse_proc_status_vm_hwm_kib(status), Some(45678));
        assert_eq!(parse_proc_status_vm_hwm_kib("Name:\tomega\n"), None);

        let stat = "42 (omega (test)) R 1 42 42 0 -1 4194304 1234 0 56 0 10 20";
        assert_eq!(parse_proc_stat_page_faults(stat), Some((1234, 56)));
        assert_eq!(parse_proc_stat_page_faults("malformed"), None);
    }
}

#[cfg(all(
    test,
    feature = "compile-page-faults",
    target_os = "linux",
    target_arch = "x86_64"
))]
#[path = "compile_pages.rs"]
mod compile_pages;
