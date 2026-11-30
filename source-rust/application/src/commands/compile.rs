//! Compile a source project or reopen a saved Psi publication.
mod preparation;
use preparation::{PreparedProduct, PreparedTarget};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::arguments::CompileArguments;
use crate::diagnostic_output::DiagnosticOutput;
use crate::saved_program::SavedProgramError;
use artifacts::compile_timings::CompileTimings;
use compiler::CompilerRequestOutcome;
use compiler::stage_validators::{NativeValidationError, StageValidationRow, StageValidator};
use compiler::{Artifact, CompileRequest};
use diagnostics::Diagnostic;
use package_compilation::build_execution::RetainedBuildOutputs;
use product_publication::CompletedProduct;
use project_build::PlannedProduct;
use std::cell::RefCell;
use std::fmt::Write as _;
use std::io::Write as _;
use target::TargetProfile;

struct Timeline {
    started: Instant,
    enabled: bool,
    spans: Vec<(&'static str, u128, u128)>,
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

    fn push(&mut self, label: &'static str, start: u128, end: u128) {
        if self.enabled {
            self.spans.push((label, start, end));
        }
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
    let outcome = compile_project(&arguments, output, started);
    if arguments.timings {
        print_work_counters();
        print_elapsed(started);
    }
    if outcome != CompilerRequestOutcome::Complete {
        std::process::exit(i32::from(outcome.halt_value()));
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
    for row in &arguments.installation_assumptions {
        println!("{}", assumption_text(row));
    }

    let timeline = RefCell::new(Timeline::new(started, arguments.timings));
    let result = compile_targets(arguments, output, &mut report, started, &timeline);
    let verdict = match result {
        Ok(refusals) => batch_outcome(refusals),
        Err(diagnostics) => {
            let name = arguments
                .target_names
                .first()
                .map(String::as_str)
                .unwrap_or("host default");
            let message = output.diagnostics(&diagnostics);
            eprintln!("{message}");
            writeln!(report, "target: {name}\nfailed: {message}").unwrap();
            CompilerRequestOutcome::of_refusal(&diagnostics)
        }
    };
    if let Some(path) = &arguments.report_file {
        write_report_or_exit(path, &report);
    }
    if arguments.timings {
        timeline.borrow().print();
    }
    verdict
}

fn compile_targets(
    arguments: &CompileArguments,
    output: DiagnosticOutput,
    report: &mut String,
    started: Instant,
    timeline: &RefCell<Timeline>,
) -> Result<Vec<CompilerRequestOutcome>, Vec<Diagnostic>> {
    let targets = resolve_targets(&arguments.target_names)?;
    let profiles = targets.profiles()?;
    let batch = matches!(targets, RequestedTargets::Batch(_));
    // Keep checks and portable publications independent of the project's persistent build directory.
    let scratch = if arguments.check_only || arguments.emit_psi.is_some() {
        Some(
            platform_custody::temporary_directory::TemporaryDirectory::create("check", false)
                .map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "cannot prepare check workspace: {error}"
                    ))]
                })?,
        )
    } else {
        None
    };
    let base = product_publication::output_directory::base(
        &arguments.root_path,
        scratch
            .as_ref()
            .map(|d| d.path())
            .or(arguments.build_dir.as_deref()),
    );
    let leases: Vec<_> = profiles
        .iter()
        .map(|profile| {
            let directory = if batch {
                base.join(profile.target_name())
            } else {
                base.clone()
            };
            product_publication::output_directory::acquire(&directory, &arguments.root_path)
        })
        .collect();
    let active: Vec<_> = profiles
        .iter()
        .zip(&leases)
        .filter_map(|(profile, lease)| lease.is_ok().then_some(*profile))
        .collect();
    let snapshot = crate::arguments::build_snapshot(
        arguments.build_inputs.clone(),
        arguments.build_directories.clone(),
    );
    // A check writes nothing, so it can run while the dependency Build
    // rechecks finish; each target settles them before its result is reported.
    let root = arguments.root_path.clone();
    let mut programs = arguments.programs.clone();
    programs
        .pin_bindings()
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    let root_inputs = package_manager::project::RootBuildInputs {
        snapshot,
        programs,
        network: arguments.network,
        ..Default::default()
    };
    let subjects: Box<dyn Iterator<Item = (PathBuf, Option<OpenedProduct>)> + '_> =
        if active.is_empty() {
            Box::new(std::iter::once((root, None)))
        } else if arguments.check_only {
            let subjects = timeline.borrow_mut().record("open_check_subjects", || {
                package_manager::project::open_check_subjects(
                    &arguments.root_path,
                    &active,
                    arguments.offline,
                    arguments.timings,
                    &base,
                    root_inputs,
                    &|bytes| std::io::stderr().lock().write_all(bytes),
                )
            });
            match subjects {
                Ok(subjects) => {
                    Box::new(subjects.map(|subject| (subject.entry, Some(subject.products))))
                }
                Err(diagnostics) => Box::new(std::iter::once((root, Some(Err(diagnostics))))),
            }
        } else {
            let products = timeline.borrow_mut().record("open_products", || {
                package_manager::project::open_products(
                    if arguments.staged_build {
                        package_manager::project::ProjectInput::Staged(&arguments.root_path)
                    } else {
                        package_manager::project::ProjectInput::File(&arguments.root_path)
                    },
                    &active,
                    arguments.offline,
                    arguments.timings,
                    &base,
                    root_inputs,
                )
            });
            Box::new(std::iter::once((root, Some(products))))
        };
    let batch = CompilationTargets {
        profiles: &profiles,
        leases: &leases,
        batch,
        started,
        output,
        timeline,
    };
    let mut failures = Vec::new();
    let mut file_imports = project_build::FileImportAdvisories::default();
    let mut declaration_usage = project_build::DeclarationUsageAdvisories::default();
    for (root, plans) in subjects {
        if arguments.check_only {
            writeln!(report, "validation subject: {}", root.display()).unwrap();
        }
        let arguments = CompileArguments {
            root_path: root,
            ..arguments.clone()
        };
        if let Some(Ok(plans)) = &plans {
            for profile in &active {
                if let Ok(planned) = plans.select(*profile) {
                    planned.collect_file_imports(&mut file_imports);
                    planned.collect_declaration_usage(&mut declaration_usage);
                }
            }
        }
        failures.extend(compile_subject(
            &arguments,
            report,
            plans,
            &batch,
            &mut declaration_usage,
        )?);
    }
    crate::commands::report_unused_imports(&file_imports);
    if failures.is_empty() {
        crate::commands::report_unused_declarations(&declaration_usage);
    }
    timeline.borrow_mut().record("teardown", || {
        drop(leases);
        drop(scratch);
    });
    Ok(failures)
}

type OpenedProduct = Result<package_manager::project::ProjectProducts, Vec<Diagnostic>>;

struct CompilationTargets<'a> {
    profiles: &'a [TargetProfile],
    leases: &'a [Result<
        product_publication::output_directory::BuildDirOccupancy,
        product_publication::output_directory::BuildDirConflict,
    >],
    batch: bool,
    started: Instant,
    output: DiagnosticOutput,
    timeline: &'a RefCell<Timeline>,
}

fn compile_subject(
    arguments: &CompileArguments,
    report: &mut String,
    plans: Option<OpenedProduct>,
    targets: &CompilationTargets<'_>,
    declaration_usage: &mut project_build::DeclarationUsageAdvisories,
) -> Result<Vec<CompilerRequestOutcome>, Vec<Diagnostic>> {
    let CompilationTargets {
        profiles,
        batch,
        started,
        output,
        timeline,
        ..
    } = *targets;
    // Announce every selected target's test plan before starting any of its guests.
    // Target preparation now contains the timed projection of each shared source
    // publication. Leave the timeline available to record those nested intervals.
    let preparation_start = started.elapsed().as_micros();
    let prepared = preparation::prepare_targets(arguments, plans.as_ref(), targets);
    timeline.borrow_mut().push(
        "prepare_targets",
        preparation_start,
        started.elapsed().as_micros(),
    );
    for target in prepared
        .iter()
        .filter_map(|(_, result)| result.as_ref().ok())
    {
        for row in target.tests.rows() {
            eprintln!("{row}");
            writeln!(report, "{row}").unwrap();
        }
    }
    if arguments.timings {
        if let Some(Ok(plans)) = plans.as_ref() {
            print_phases("Open", plans.open_timings());
        }
        if let Some(target) = prepared.iter().find_map(|(_, result)| result.as_ref().ok()) {
            print_phases("Build", target.planned.timings());
            print_phases("Dependency Builds", target.planned.dependency_timings());
        }
    }
    let settle_rechecks = |profile: TargetProfile| -> Result<(), NativeValidationError> {
        let Some(Ok(plans)) = plans.as_ref() else {
            return Ok(());
        };
        let start = started.elapsed().as_micros();
        let timings = plans.settle_rechecks(profile)?;
        let end = started.elapsed().as_micros();
        if arguments.timings && timings.is_enabled() {
            timeline.borrow_mut().push("settle_rechecks", start, end);
            print_phases("Build rechecks (finished alongside the Product)", &timings);
        }
        Ok(())
    };
    let mut failures = Vec::new();
    let mut failed_targets = Vec::new();
    let mut portable = Vec::new();
    for (profile, target) in prepared {
        let name = profile.target_name();
        if batch {
            println!("target {name}:");
        }
        let report_name = if arguments.target_names.is_empty() {
            "host default"
        } else {
            name
        };
        let result = target.and_then(|target| {
            let planned = target.planned;
            let mut result = compile_target(
                arguments,
                target,
                &|| settle_rechecks(profile),
                timeline,
                declaration_usage,
            )
            .map_err(|error| attribute_error(planned, error))?;
            if let Some(candidate) = result.portable.take() {
                portable.push(candidate);
            }
            Ok(result)
        });
        // A dependency's refused Build recheck is this target's result,
        // ahead of any refusal of its own Product.
        let result = settle_rechecks(profile).and(result);
        match result {
            Ok(outcome) => {
                writeln!(report, "product: {}\ntarget: {report_name}", outcome.kind).unwrap();
                for test in outcome.test_roster {
                    eprintln!("{test}");
                    writeln!(report, "{test}").unwrap();
                }
                for row in arguments
                    .installation_assumptions
                    .iter()
                    .filter(|row| row.profile() == profile)
                {
                    writeln!(report, "{}", assumption_text(row)).unwrap();
                }
                writeln!(report, "{}", outcome.summary).unwrap();
                if outcome.show_summary {
                    println!("{}", outcome.summary);
                }
                print!("{}", outcome.publications);
                report.push_str(&outcome.publications);
                report.push_str(&outcome.process_evidence);
                for row in outcome.rows {
                    println!("{row}");
                    writeln!(report, "{row}").unwrap();
                }
            }
            Err(error) => {
                let message = match &error {
                    // Distinct tests can fail for the same reason. Keep the requested roster in order.
                    NativeValidationError::Compilation(rows) if arguments.compare_tests => {
                        std::fmt::from_fn(|f| diagnostics::write_bounded_diagnostics(f, rows))
                            .to_string()
                    }
                    NativeValidationError::Compilation(rows) => {
                        output.diagnostics(rows).to_string()
                    }
                    NativeValidationError::Unavailable(row) => {
                        output.diagnostics(std::slice::from_ref(row)).to_string()
                    }
                    NativeValidationError::Failed(rows) => rows
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join("\n"),
                };
                eprintln!("{message}");
                writeln!(report, "target: {report_name}\nfailed: {message}").unwrap();
                if batch {
                    println!("target {name} failed");
                }
                failures.push(CompilerRequestOutcome::of_stage_validation(&error));
                failed_targets.push(name);
            }
        }
    }
    if failures.is_empty()
        && let Some(path) = &arguments.emit_psi
    {
        let mut products: Vec<_> = portable.iter_mut().collect();
        CompletedProduct::save_shared_psi_with_quota(
            &mut products,
            path,
            arguments.max_psi_output_bytes,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        let identity = portable[0]
            .artifact()
            .expect("saved Psi retains its artifact")
            .manifest()
            .identity();
        for profile in profiles {
            println!("Psi manifest {identity}");
            writeln!(
                report,
                "target: {}\nPsi manifest {identity}",
                profile.target_name()
            )
            .unwrap();
        }
    }
    let count = profiles.len();
    if batch && !failed_targets.is_empty() {
        eprintln!(
            "{} of {count} targets failed: {}",
            failed_targets.len(),
            failed_targets.join(", ")
        );
    }
    timeline.borrow_mut().record("teardown", || {
        drop(portable);
        drop(plans);
    });
    Ok(failures)
}

struct TargetReport {
    portable: Option<CompletedProduct>,
    kind: &'static str,
    summary: String,
    show_summary: bool,
    publications: String,
    process_evidence: String,
    test_roster: Vec<String>,
    rows: Vec<StageValidationRow>,
}

fn output_error(message: impl ToString) -> NativeValidationError {
    NativeValidationError::Compilation(vec![Diagnostic::error(message.to_string())])
}

fn attribute_error(
    planned: &PlannedProduct,
    mut error: NativeValidationError,
) -> NativeValidationError {
    match &mut error {
        NativeValidationError::Compilation(rows) => planned.attribute_diagnostics(rows),
        NativeValidationError::Unavailable(row) => {
            planned.attribute_diagnostics(std::slice::from_mut(row))
        }
        NativeValidationError::Failed(_) => {}
    }
    error
}

fn compile_target(
    arguments: &CompileArguments,
    target: PreparedTarget<'_>,
    settle_rechecks: &dyn Fn() -> Result<(), NativeValidationError>,
    timeline: &RefCell<Timeline>,
    declaration_usage: &mut project_build::DeclarationUsageAdvisories,
) -> Result<TargetReport, NativeValidationError> {
    let PreparedTarget {
        planned,
        product,
        profile,
        directory,
        rollback,
        tests,
    } = target;
    let rollback = rollback.as_ref();
    let configuration = &planned.evaluated().configuration;
    let mut completed = configuration
        .observation_summary
        .as_ref()
        .map(RetainedBuildOutputs::from_observation)
        .transpose()
        .map_err(output_error)?
        .flatten();
    let mut publications = String::new();
    let mut process_evidence = String::new();
    let mut portable = None;
    let mut advisories = Vec::new();
    let mut test_roster = Vec::new();
    let mut wrote_output = false;
    let mut show_summary = true;
    let kind;
    let rows;
    let mut timings = if arguments.timings {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    };
    let print_product_timings = |timings: &CompileTimings| {
        if timings.is_enabled() {
            print_phases(&format!("Product ({})", profile.target_name()), timings);
        }
    };
    match product {
        PreparedProduct::BuildOutputs(_) => {
            kind = "build outputs";
            if completed.is_none() || arguments.emit_psi.is_some() {
                return Err(output_error(
                    "an artifact-only Build requires completed outputs and cannot publish executable Psi",
                ));
            }
            test_roster = tests.execute()?;
            rows = arguments.stage_validators.stages_not_produced(
                &[profile.target_name()],
                |_| "the Build produces only completed files",
            )?;
        }
        PreparedProduct::Psi(stage) => {
            kind = "Psi";
            rows = arguments.stage_validators.stages_not_produced(
                stage.deployment_targets(),
                |_| "a portable Psi publication produces no native target operations",
            )?;
            let compiled = timeline.borrow_mut().record("compile_psi", || {
                compiler::compile_with_timings(
                    CompileRequest::Psi(stage.source()),
                    compiler::CompileOptions {
                        advisories: Some(&mut advisories),
                        declaration_usage: Some(declaration_usage),
                        ..Default::default()
                    },
                    &mut timings,
                )
            });
            print_product_timings(&timings);
            let Artifact::Psi(artifact) = compiled?.artifact else {
                return Err(output_error(
                    "source compilation returned an unexpected product",
                ));
            };
            portable = Some(CompletedProduct::from_published_psi(artifact).map_err(output_error)?);
        }
        PreparedProduct::Check(shared) => {
            let reason;
            (kind, reason) = if arguments.check_only {
                ("check", "--check produces no native target operations")
            } else {
                (
                    "package",
                    "a source package produces no native target operations",
                )
            };
            rows = arguments
                .stage_validators
                .stages_not_produced(&[profile.target_name()], |_| reason)?;
            // A named native validator may refuse this request before source checking.
            // The first target that reaches this point checks the whole opened Product.
            let checked = shared.checked.get_or_init(|| {
                let result = timeline.borrow_mut().record("product_check", || {
                    shared.stage.check_targets(
                        &shared.deployments,
                        Some(declaration_usage),
                        &mut timings,
                    )
                });
                if arguments.timings {
                    print_phases("Product (source)", &timings);
                }
                result
            });
            settle_rechecks()?;
            let checked = checked.as_ref().map_err(Clone::clone)?;
            if !shared.shared_advisories_reported.replace(true) {
                let mut shared_advisories = checked.shared_advisories();
                print_advisories(planned, &mut shared_advisories);
            }
            advisories = checked.for_target(profile)?;
            test_roster = tests.execute()?;
        }
        PreparedProduct::Native(shared) => {
            kind = "native artifact";
            let deployment =
                shared.take_deployment(arguments, planned, profile, declaration_usage, timeline)?;
            let assumptions = arguments
                .installation_assumptions
                .iter()
                .filter(|row| row.profile() == profile)
                .cloned()
                .collect();
            let compiled = timeline.borrow_mut().record("compile_native", || {
                deployment.with_program(assumptions, |program| {
                    compiler::compile_with_timings(
                        CompileRequest::Native {
                            program,
                            entry_memory: &[],
                        },
                        compiler::CompileOptions {
                            validators: Some(&arguments.stage_validators),
                            advisories: Some(&mut advisories),
                            declaration_usage: Some(declaration_usage),
                        },
                        &mut timings,
                    )
                })
            })?;
            print_product_timings(&timings);
            let compiled = compiled?;
            rows = compiled.validations;
            let Artifact::Native(product) = compiled.artifact else {
                return Err(output_error(
                    "native compilation returned an unexpected product",
                ));
            };
            test_roster = tests.execute()?;
            // Publication consumes the program. Retain its process-exit capability
            // and realized canonical float operations with the report.
            let mut float_realizations = Vec::new();
            let mut unit_return_excluded = false;
            let can_exit = arguments.report_file.as_ref().and_then(|_| {
                product.retained_native_program().map(|program| {
                    let module = program.psi_artifact().semantic_module();
                    if let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry
                    {
                        unit_return_excluded = matches!(
                            terminal_semantics::control_graph::normal_completion_possible(
                                module, entry
                            ),
                            Ok(false)
                        );
                    }
                    for boundary in &module.interfaces.boundary_machines {
                        if !boundary.declaration.as_ref().is_some_and(|declaration| {
                            declaration.execution
                                == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                        }) {
                            continue;
                        }
                        let Some(requirement) = module.identities.text(boundary.identity) else {
                            continue;
                        };
                        if let Some(realization) = profile.canonical_float_realization(requirement)
                        {
                            let label = target::canonical_float_operation_name(requirement)
                                .map(|name| {
                                    if name.starts_with("Float::") {
                                        match boundary.scalar_parameters.first() {
                                            Some(semantic_vocabulary::ScalarType::IeeeFloat(
                                                semantic_vocabulary::IeeeFloatFormat::Binary32,
                                            )) => format!("{name}(f32)"),
                                            Some(semantic_vocabulary::ScalarType::IeeeFloat(
                                                semantic_vocabulary::IeeeFloatFormat::Binary64,
                                            )) => format!("{name}(f64)"),
                                            _ => name.to_owned(),
                                        }
                                    } else {
                                        name.to_owned()
                                    }
                                })
                                .unwrap_or_else(|| requirement.to_owned());
                            float_realizations.push((label, realization.report_summary()));
                        }
                    }
                    float_realizations.sort();
                    float_realizations.dedup();
                    module.can_end_the_process()
                })
            });
            if arguments.report_file.is_some()
                && let Some(artifact) = product.retained_native_artifact()
            {
                for site in artifact.image().linux_x64_process_exit_sites() {
                    writeln!(
                        process_evidence,
                        "linux-x64-exit-site {:#x}..{:#x}",
                        site.start, site.end
                    )
                    .unwrap();
                }
            }
            let published = timeline
                .borrow_mut()
                .record("publish_native", || {
                    product.publish(&arguments.root_path, directory)
                })
                .map_err(output_error)?;
            if let Some(artifact) = published.artifact() {
                writeln!(
                    publications,
                    "Psi manifest {}",
                    artifact.manifest().identity()
                )
                .unwrap();
            }
            if let Some(receipt) = rollback {
                writeln!(publications, "optimizer rollback: {receipt}").unwrap();
            }
            let executable = published
                .checked_native_executable_path()
                .ok_or_else(|| output_error("native publication produced no executable"))?;
            published
                .validate_component_process_inputs(executable)
                .map_err(output_error)?;
            if arguments.report_file.is_some() {
                let admission = match can_exit {
                    Some(false) => "process-exit-excluded",
                    Some(true) => "process-exit-possible",
                    None => "process-exit-unknown",
                };
                let trap = project_build::observations::trap_presentation(profile)
                    .map_or_else(|| "unknown".into(), |status| status.describe());
                writeln!(process_evidence, "{admission}\ntrap-presentation: {trap}").unwrap();
                if unit_return_excluded {
                    writeln!(process_evidence, "unit-return-excluded").unwrap();
                }
                for (operation, summary) in &float_realizations {
                    writeln!(process_evidence, "float-realization {operation}: {summary}").unwrap();
                }
            }
            if let Some(package) = published.checked_native_package_path() {
                writeln!(
                    publications,
                    "published macOS package to {}",
                    package.display()
                )
                .unwrap();
                writeln!(
                    process_evidence,
                    "published native output to {}",
                    executable.display()
                )
                .unwrap();
            } else {
                writeln!(
                    publications,
                    "published native output to {}",
                    executable.display()
                )
                .unwrap();
            }
            publish_outputs(completed.take(), directory, &mut publications)?;
            wrote_output = true;
            show_summary = false;
        }
    }
    if let Some(outputs) = completed
        && !arguments.check_only
        && arguments.emit_psi.is_none()
    {
        publish_outputs(Some(outputs), directory, &mut publications)?;
        wrote_output = true;
    }
    if arguments.timings && !rows.is_empty() {
        eprintln!("{} validator rows", rows.len());
    }
    print_advisories(planned, &mut advisories);
    let sources = &planned.source().parsed.files;
    let file_count = sources
        .files()
        .filter(|file| sources.source_is_selected(file.source_id))
        .count();
    let mut summary = format!(
        "compiled {file_count} source file(s) from {}",
        arguments.root_path.display()
    );
    if portable.is_none() {
        write!(summary, "; wrote_output={wrote_output}").unwrap();
    }
    for subject in &planned.evaluated().dependency_validation {
        let name = subject
            .inputs
            .package_name(subject.inputs.root())
            .unwrap_or("<unnamed>");
        let target = if subject.purpose.is_product() {
            profile
        } else {
            planned.build_profile()
        };
        write!(
            summary,
            "\nvalidated package {name} ({}, {})",
            subject.purpose.name(),
            target.target_name()
        )
        .unwrap();
    }
    Ok(TargetReport {
        portable,
        kind,
        summary,
        show_summary,
        publications,
        process_evidence,
        test_roster,
        rows,
    })
}

fn print_advisories(planned: &PlannedProduct, advisories: &mut [Diagnostic]) {
    planned.attribute_diagnostics(advisories);
    if !advisories.is_empty() {
        let mut text = String::new();
        diagnostics::write_diagnostics(&mut text, advisories).unwrap();
        eprintln!("{text}");
    }
}

fn publish_outputs(
    outputs: Option<RetainedBuildOutputs>,
    directory: &Path,
    lines: &mut String,
) -> Result<(), NativeValidationError> {
    if let Some(mut outputs) = outputs {
        outputs.publish(directory).map_err(output_error)?;
        if let Some(path) = outputs.published_directory() {
            writeln!(
                lines,
                "published completed build outputs to {}",
                path.display()
            )
            .unwrap();
        }
    }
    Ok(())
}

fn build_saved(arguments: CompileArguments) -> Result<CompilerRequestOutcome, SavedProgramError> {
    let authorization = crate::saved_program::input::open_trusted_program(
        &arguments.root_path,
        arguments.trusted_artifact.as_deref(),
        arguments.max_psi_input_bytes,
    )?;
    let targets = resolve_targets(&arguments.target_names)?;
    let profiles = targets.profiles()?;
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
                println!("executable {}", path.display());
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

enum RequestedTargets {
    Host,
    Single(target::TargetProfile),
    Batch(target::ExplicitTargetSet),
}

impl RequestedTargets {
    fn profiles(&self) -> Result<Vec<target::TargetProfile>, Vec<Diagnostic>> {
        match self {
            Self::Host => target::TargetProfile::host_if_supported()
                .map(|profile| vec![profile])
                .ok_or_else(|| {
                    let names = target::TargetProfile::ALL.map(target::TargetProfile::target_name);
                    vec![Diagnostic::error(format!(
                        "no target was named and this host has no catalogued Omega deployment profile; name an exact target ({})",
                        names.join(", ")
                    ))]
                }),
            Self::Single(profile) => Ok(vec![*profile]),
            Self::Batch(set) => Ok(set.profiles().to_vec()),
        }
    }
}

fn resolve_targets(target_names: &[String]) -> Result<RequestedTargets, Vec<Diagnostic>> {
    match target_names {
        [] => Ok(RequestedTargets::Host),
        [name] => target::TargetProfile::from_omega_target_name(Some(name))
            .map(RequestedTargets::Single)
            .map_err(|diagnostic| vec![diagnostic]),
        names => target::ExplicitTargetSet::from_caller_names(names).map(RequestedTargets::Batch),
    }
}

fn batch_outcome(
    outcomes: impl IntoIterator<Item = CompilerRequestOutcome>,
) -> CompilerRequestOutcome {
    use CompilerRequestOutcome::{Complete, Incomplete, InternalFailure, Reject};
    outcomes
        .into_iter()
        .fold(Complete, |combined, outcome| match (combined, outcome) {
            (InternalFailure, _) | (_, InternalFailure) => InternalFailure,
            (Reject, _) | (_, Reject) => Reject,
            (Incomplete(_), _) => combined,
            (Complete, _) => outcome,
        })
}

fn print_phases(scope: &str, timings: &CompileTimings) {
    for phase in timings.phases() {
        eprintln!(
            "{:>10.3} ms  {scope} / {}  [n={}]",
            phase.microseconds as f64 / 1_000.0,
            phase.phase,
            phase.measurements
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

fn print_elapsed(started: Instant) {
    eprintln!(
        "{:>10.3} ms  total elapsed",
        started.elapsed().as_secs_f64() * 1_000.0
    );
}

fn assumption_text(row: &installation_conditions::InstallationEnvironmentAssumption) -> String {
    format!(
        "Caller assumption (not proof or observation): {}; entry {:?}; installation {:?}; target {}; Psi {}; environment SHA-256 {}; source {}; caller {}",
        row.description(),
        row.entry(),
        row.installation(),
        row.profile().target_name(),
        row.psi().program_fingerprint,
        row.environment_description_sha256()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>(),
        row.source_provenance(),
        row.caller_provenance()
    )
}

fn write_report_or_exit(path: &Path, contents: &str) {
    let result = (|| -> std::io::Result<()> {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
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
    use super::batch_outcome;
    use compiler::CompilerRequestOutcome;
    use compiler::CompilerRequestOutcome::{Complete, Incomplete, InternalFailure, Reject};
    use diagnostics::{Diagnostic, ExceededProvision};

    const PROVISION: ExceededProvision = ExceededProvision {
        resource: "proof steps",
        limit: 1,
        requested: 2,
        coordinate: 0,
    };

    #[test]
    fn a_source_rejection_exits_1_and_a_compiler_defect_exits_3() {
        let rejected = CompilerRequestOutcome::of_refusal(&[Diagnostic::error("bad source")]);
        assert_eq!(batch_outcome([rejected]).halt_value(), 1);
        assert_eq!(batch_outcome([InternalFailure]).halt_value(), 3);
    }

    #[test]
    fn successful_targets_preserve_the_other_targets_outcomes() {
        assert_eq!(batch_outcome([]), Complete);
        assert_eq!(batch_outcome([Complete, Complete]), Complete);
        assert_eq!(
            batch_outcome([Complete, Incomplete(PROVISION), Complete]),
            Incomplete(PROVISION)
        );
    }

    #[test]
    fn a_compiler_defect_outranks_every_other_refusal_in_a_batch() {
        assert_eq!(batch_outcome([Reject, InternalFailure]), InternalFailure);
        assert_eq!(
            batch_outcome([InternalFailure, Incomplete(PROVISION)]),
            InternalFailure
        );
        assert_eq!(batch_outcome([Incomplete(PROVISION), Reject]), Reject);
        assert_eq!(
            batch_outcome([Incomplete(PROVISION), Incomplete(PROVISION)]),
            Incomplete(PROVISION)
        );
    }
}
