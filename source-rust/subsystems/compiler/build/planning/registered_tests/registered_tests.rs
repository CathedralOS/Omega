//! Plan, execute, observe, and compare each Build-registered test as a separately published Product.
mod native;
mod observation;
#[path = "plan/plan.rs"]
mod plan;
mod psi;
mod result;
pub mod wasm;

use super::super::ProductStage;
use compiler::{Artifact, CompileRequest, Program, TestSelection};
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use source_compiler::registered_tests::{
    RegisteredTests, SideTableDiscoveredTest, TestExpectations, TestInvocationInputs,
    discover_stage_tests_via_side_tables, publish_discovered_test_via_side_tables,
};
use std::time::{Duration, Instant};
use target::TargetProfile;

/// Bound the total retained file bytes independently for each engine.
const TEST_FILE_CAPTURE_BYTES: usize = 64 << 20;

// Every interpreted test inherits this finite allowance unless its sponsor specifies a limit.
const TEST_PSI_WORK_ALLOWANCE: u64 = 100_000_000;

#[derive(Default)]
pub(super) struct StageTimingStats {
    discover: Duration,
    cohort_count: usize,
    cohort_tests: usize,
    single_tests: usize,
    pub(super) cohort_source_to_psi: Duration,
    pub(super) cohort_native_compile: Duration,
    pub(super) single_source_to_psi: Duration,
    pub(super) single_native_compile: Duration,
    pub(super) psi_reload: Duration,
    pub(super) exec_wall: Duration,
    pub(super) psi_exec: Duration,
    pub(super) native_exec: Duration,
}

impl StageTimingStats {
    fn report_if_enabled(&self, target: &str) {
        if std::env::var_os("OMEGA_TEST_TIMINGS").is_none() {
            return;
        }
        eprintln!(
            "OMEGA_TEST_TIMINGS target={target} cohorts={} cohort_tests={} single_tests={} \
             discover={:.3}s cohort_src_psi={:.3}s cohort_native={:.3}s \
             single_src_psi={:.3}s single_native={:.3}s psi_reload={:.3}s \
             exec_wall={:.3}s psi_exec={:.3}s native_exec={:.3}s",
            self.cohort_count,
            self.cohort_tests,
            self.single_tests,
            self.discover.as_secs_f64(),
            self.cohort_source_to_psi.as_secs_f64(),
            self.cohort_native_compile.as_secs_f64(),
            self.single_source_to_psi.as_secs_f64(),
            self.single_native_compile.as_secs_f64(),
            self.psi_reload.as_secs_f64(),
            self.exec_wall.as_secs_f64(),
            self.psi_exec.as_secs_f64(),
            self.native_exec.as_secs_f64(),
        );
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TestExecution {
    /// Interpret registered tests before interpreting the application entry.
    Interpret,
    /// Run every available engine and require at least one passing execution.
    Available,
    /// Require both engines to pass and produce matching observations.
    Compare,
}

/// The invocation plan owns the exact compiled products it announced.
#[derive(Default)]
pub struct RegisteredTestPlan {
    psi_work_budget: Option<std::num::NonZeroU64>,
    target_name: String,
    tests: Vec<plan::PlannedTest>,
    notes: Vec<String>,
    stats: StageTimingStats,
    typing_checkpoint: Option<source_compiler::RetainedProductTyping>,
}

impl ProductStage<'_> {
    pub fn plan_registered_tests(
        &self,
        profile: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        execution: TestExecution,
        selection: &TestSelection,
    ) -> Result<RegisteredTestPlan, Vec<Diagnostic>> {
        let target = profile.target_name();
        let disabled = self
            .product
            .evaluated()
            .configuration
            .config
            .settings
            .tests_disabled;
        let mut plan = RegisteredTestPlan {
            target_name: target.to_owned(),
            ..Default::default()
        };
        let t_discover = Instant::now();
        #[cfg(feature = "legacy-typed-trees")]
        let discovered = RegisteredTests::discover(self.source(), target, disabled, selection)?;
        #[cfg(not(feature = "legacy-typed-trees"))]
        let discovered: Option<RegisteredTests<'_>> = {
            let _ = (disabled, selection);
            None
        };
        plan.stats.discover = t_discover.elapsed();
        if let Some(mut suite) = discovered {
            plan.typing_checkpoint = Some(suite.typing_checkpoint());
            let assumptions: Vec<_> = assumptions
                .iter()
                .filter(|a| a.profile() == profile)
                .cloned()
                .collect();
            let roots = std::mem::take(&mut suite.roots);
            let mut cohorts: Vec<(plan::CohortKey, Vec<(usize, _)>)> = Vec::new();
            let mut singles = Vec::new();
            if profile.is_wasm() {
                singles.extend(roots.into_iter().enumerate());
            } else {
                for (roster_index, root) in roots.into_iter().enumerate() {
                    if let Some((_, items)) = cohorts
                        .iter_mut()
                        .find(|(existing, _)| existing.matches_root(&root, profile, execution))
                    {
                        items.push((roster_index, root));
                    } else {
                        let key = plan::PlannedTest::cohort_key(&root, profile, execution);
                        cohorts.push((key, vec![(roster_index, root)]));
                    }
                }
            }
            let mut next_cohort_id = 0usize;
            let mut keep_in_memory = true;
            for (_, items) in cohorts {
                if items.len() >= 2 {
                    plan.stats.cohort_count += 1;
                    plan.stats.cohort_tests += items.len();
                    let cohort_id = next_cohort_id;
                    next_cohort_id += 1;
                    let planned = plan::PlannedTest::prepare_cohort(
                        self,
                        &suite,
                        cohort_id,
                        items,
                        profile,
                        &assumptions,
                        execution,
                        &mut keep_in_memory,
                        &mut plan.stats,
                    );
                    plan.tests.extend(planned);
                } else {
                    singles.extend(items);
                }
            }
            if !singles.is_empty() {
                plan.stats.single_tests += singles.len();
                for (roster_index, root) in singles {
                    plan.tests.push(plan::PlannedTest::prepare_single(
                        self,
                        &suite,
                        roster_index,
                        root,
                        profile,
                        &assumptions,
                        execution,
                        &mut keep_in_memory,
                        &mut plan.stats,
                    ));
                }
            }
            plan.tests.sort_by_key(|test| test.roster_index);
            plan.notes = suite.notes;
        }
        if execution == TestExecution::Compare && plan.tests.is_empty() {
            plan.notes.insert(
                0,
                format!("0 registered test comparisons (target `{target}`)"),
            );
        }
        Ok(plan)
    }
}

impl RegisteredTestPlan {
    pub fn take_typing_checkpoint(&mut self) -> Option<source_compiler::RetainedProductTyping> {
        self.typing_checkpoint.take()
    }

    /// Describe the same admitted products that execution will consume.
    pub fn rows(&self) -> impl Iterator<Item = String> + '_ {
        self.tests
            .iter()
            .map(plan::PlannedTest::describe)
            .chain(self.notes.iter().map(|note| format!("test plan: {note}")))
    }

    /// Each test starts with a fresh meter, even when it shares a loaded program.
    pub fn with_psi_work_budget(mut self, budget: Option<std::num::NonZeroU64>) -> Self {
        self.psi_work_budget = budget;
        self
    }

    pub fn execute(mut self) -> Result<Vec<String>, Vec<Diagnostic>> {
        self.typing_checkpoint = None;
        let total = self.tests.len();
        let mut diagnostics_by_roster_index: Vec<Vec<Diagnostic>> =
            (0..total).map(|_| Vec::new()).collect();
        let mut grouped: Vec<(Option<usize>, Vec<plan::PlannedTest>)> = Vec::new();
        let mut cohort_bucket_indices: Vec<Option<usize>> = Vec::new();
        for test in self.tests {
            if let Some(cohort_id) = test.cohort_id {
                if cohort_id >= cohort_bucket_indices.len() {
                    cohort_bucket_indices.resize(cohort_id + 1, None);
                }
                if let Some(bucket_index) = cohort_bucket_indices[cohort_id] {
                    grouped[bucket_index].1.push(test);
                } else {
                    let bucket_index = grouped.len();
                    cohort_bucket_indices[cohort_id] = Some(bucket_index);
                    grouped.push((Some(cohort_id), vec![test]));
                }
            } else {
                grouped.push((None, vec![test]));
            }
        }
        for (cohort_id, bucket) in grouped {
            let mut reloaded_shared = None;
            let preloaded = if cohort_id.is_some() {
                bucket
                    .first()
                    .and_then(plan::PlannedTest::shared_loaded_psi)
                    .cloned()
            } else {
                None
            };
            let shared_loaded = if let Some(loaded) = preloaded {
                Some(loaded)
            } else if cohort_id.is_some() {
                reloaded_shared = bucket
                    .first()
                    .and_then(plan::PlannedTest::shared_spilled_psi)
                    .map(|spilled| {
                        let t_reload = Instant::now();
                        let loaded = spilled.reload();
                        self.stats.psi_reload += t_reload.elapsed();
                        loaded
                    });
                None
            } else {
                None
            };
            let execution_start = Instant::now();
            let shared_ref = shared_loaded.as_deref().or(reloaded_shared.as_ref());
            let prepared_host = if cohort_id.is_some()
                && let Some(Ok(program)) = shared_ref
                && let Some(first) = bucket.first()
                && let Some(entry_id) = first.shared_cohort_entry()
                && let Some(layouts_arc) = first.shared_psi_layouts()
                && let Ok(layouts) = layouts_arc.as_ref()
            {
                psi::prepare_cohort_host(program, layouts.as_ref(), first.target(), entry_id).ok()
            } else {
                None
            };
            let cohort_session = prepared_host.as_ref().map(|host| {
                let session = host.session();
                session.warm();
                session
            });
            let interpreter = psi::TestInterpreter {
                shared_loaded: shared_ref,
                cohort_session: cohort_session.as_ref(),
                work_budget: self
                    .psi_work_budget
                    .map_or(TEST_PSI_WORK_ALLOWANCE, std::num::NonZeroU64::get),
            };
            let workers = cohort_worker_count(bucket.len());
            if workers > 1 {
                let queue = std::sync::Mutex::new(bucket.into_iter());
                let cohort_results = std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..workers)
                        .map(|_| {
                            scope.spawn(|| {
                                let mut worker_results = Vec::new();
                                loop {
                                    let next = {
                                        let mut guard = queue.lock().expect("cohort test queue");
                                        guard.next()
                                    };
                                    let Some(test) = next else { break };
                                    let roster_index = test.roster_index;
                                    let (rows, psi_duration, native_duration) =
                                        test.execute(interpreter);
                                    worker_results.push((
                                        roster_index,
                                        rows,
                                        psi_duration,
                                        native_duration,
                                    ));
                                }
                                worker_results
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .flat_map(|handle| handle.join().expect("cohort test worker thread"))
                        .collect::<Vec<_>>()
                });
                for (roster_index, rows, psi_duration, native_duration) in cohort_results {
                    diagnostics_by_roster_index[roster_index] = rows;
                    self.stats.psi_exec += psi_duration;
                    self.stats.native_exec += native_duration;
                }
            } else {
                for test in bucket {
                    let roster_index = test.roster_index;
                    let (rows, psi_duration, native_duration) = test.execute(interpreter);
                    diagnostics_by_roster_index[roster_index] = rows;
                    self.stats.psi_exec += psi_duration;
                    self.stats.native_exec += native_duration;
                }
            }
            self.stats.exec_wall += execution_start.elapsed();
            drop(cohort_session);
            drop(prepared_host);
            drop(shared_loaded);
            drop(reloaded_shared);
        }
        self.stats.report_if_enabled(&self.target_name);
        let mut roster: Vec<_> = diagnostics_by_roster_index.into_iter().flatten().collect();
        roster.extend(self.notes.into_iter().map(Diagnostic::note));
        if roster.iter().any(Diagnostic::is_error) {
            for row in &mut roster {
                row.build_context =
                    Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
            }
            Err(roster)
        } else {
            Ok(roster.into_iter().map(|row| row.message).collect())
        }
    }
}

fn cohort_worker_count(bucket_len: usize) -> usize {
    if worker_budget::on_budget_worker() {
        worker_budget::current_workers()
    } else {
        std::thread::available_parallelism().map_or(1, usize::from)
    }
    .min(16)
    .min(bucket_len)
    .max(1)
}

fn run_test(
    product: plan::PreparedProduct,
    interpreter: psi::TestInterpreter<'_, '_, '_>,
    engines: &plan::Engines,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
    profile: TargetProfile,
    execution: TestExecution,
) -> (Result<String, String>, Duration, Duration) {
    let t_psi = Instant::now();
    let interpreted = engines
        .psi
        .run(|| psi::execute(product.psi, interpreter, profile, inputs, expected));
    let psi_duration = t_psi.elapsed();
    let t_native = Instant::now();
    let native = engines.native.map(|destination| {
        destination.run(|| native::execute(product.native, inputs, expected, profile))
    });
    let native_duration = t_native.elapsed();
    (
        result::assess(interpreted, native, execution, expected),
        psi_duration,
        native_duration,
    )
}

/// Every hosted target receives a fresh finite input pipe, starting at EOF when
/// the Build supplies no stdin bytes. Each invocation owns its own read cursor.
fn standard_input(inputs: &TestInvocationInputs, target: TargetProfile) -> Option<&[u8]> {
    inputs.stdin.as_deref().or_else(|| {
        matches!(
            target,
            TargetProfile::LinuxX64
                | TargetProfile::LinuxArm64
                | TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm32WasiP2
        )
        .then_some(&[])
    })
}

/// One standalone registered test discovered and sealed into portable Psi
/// directly through the additive side-table pipeline (`Stages 02 -> 07`, zero
/// legacy `TypedTrees`).
#[allow(dead_code)]
#[derive(Clone)]
pub struct SideTableRegisteredTest {
    pub discovered: SideTableDiscoveredTest,
    pub artifact: source_compiler::PublishedPsi,
}

/// Discovers concrete zero-parameter top-level test machines from `source` via
/// [`discover_stage_tests_via_side_tables`] and seals each discovered test into
/// a portable `PublishedPsi` artifact via [`publish_discovered_test_via_side_tables`]
/// without constructing legacy `TypedTrees`.
#[allow(dead_code)]
pub fn discover_and_publish_side_table_tests(
    source: &compiler::StageSource<'_>,
    name_prefix: Option<&str>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<Vec<SideTableRegisteredTest>, Vec<Diagnostic>> {
    let discovered = discover_stage_tests_via_side_tables(source, name_prefix, timings)?;
    let mut published = Vec::with_capacity(discovered.len());
    for entry in discovered {
        let request = source_compiler::SideTablePipelineRequest::from_stage_source(
            source,
            Some(&entry.name),
            timings,
        )?;
        let artifact = if request.resolution.top_level_bindings.is_empty() {
            publish_discovered_test_via_side_tables(
                request.resolution.syntax,
                request.resolution.sources,
                &entry.name,
                timings,
            )?
        } else {
            let produced = source_compiler::publish_syntax_via_side_tables_with_timings(
                request,
                terminal_codec::TerminalPublication::Portable,
                timings,
            )?;
            let sealed = produced.into_portable_publication().map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "side-table multi-file test publication seal failed: {error:?}"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
            std::sync::Arc::new(sealed)
        };
        published.push(SideTableRegisteredTest {
            discovered: entry,
            artifact,
        });
    }
    Ok(published)
}

#[cfg(test)]
mod tests {
    use super::{
        TargetProfile, cohort_worker_count, discover_and_publish_side_table_tests, observation,
        plan, psi,
    };
    use std::path::PathBuf;
    use std::sync::Arc;

    fn standalone_stage_source(source_text: &str) -> compiler::StageSource<'static> {
        let mut files = source_compiler::representations::source_inputs::SourceMap::default();
        let root_id = files
            .add_with_metadata(
                PathBuf::from("tests.omg"),
                source_text.to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let parsed =
            source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root_id], Vec::new())
                .expect("parse standalone test fixture");
        compiler::StageSource {
            parsed: Box::new(parsed),
            product: source_compiler::compile_product::ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: None,
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 0,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        }
    }

    #[test]
    fn cohort_worker_count_respects_active_worker_budget() {
        let budget = worker_budget::ExecutionBudget::with_workers(2).unwrap();
        let (many, one) = budget.run(|| (cohort_worker_count(259), cohort_worker_count(1)));
        assert_eq!(many, 2);
        assert_eq!(one, 1);
    }

    #[test]
    fn side_table_registered_test_discovery_and_psi_publication_runs_without_typed_trees() {
        let source_text = "\
machine helper(value: u64) -> u64 reaches none {
    value +% 1
}

machine test_alpha() reaches none {
    let answer: u64 = helper(41);
    let _check: bool = answer == 42;
}

machine test_beta() reaches none {
    let answer: u64 = helper(99);
    let _check: bool = answer == 100;
}

machine test_parameterized(input: u64) -> u64 reaches none {
    helper(input)
}
";
        let source = standalone_stage_source(source_text);
        let mut timings = source_compiler::CompileTimings::default();
        let published = discover_and_publish_side_table_tests(&source, Some("test_"), &mut timings)
            .expect("discover and publish registered tests via side tables");
        let names: Vec<&str> = published
            .iter()
            .map(|item| item.discovered.name.as_str())
            .collect();
        assert_eq!(names, vec!["test_alpha", "test_beta"]);

        let profile = TargetProfile::host_if_supported().unwrap_or(TargetProfile::LinuxX64);
        for item in published {
            assert!(item.artifact.semantic_bytes().starts_with(b"PSITERM\0"));
            let module = item.artifact.view().module();
            assert!(module.entry.is_some());
            assert!(module.interfaces.boundary_machines.is_empty());
            assert!(module.interfaces.provider_selections.is_empty());
            assert!(module.interfaces.external_providers.is_empty());

            let run = psi::execute_side_table_artifact(
                &item.artifact,
                profile,
                super::TEST_PSI_WORK_ALLOWANCE,
            )
            .expect("execute side-table registered test in Psi interpreter");
            assert!(matches!(
                run.termination,
                observation::TestTermination::Psi(observation::PsiTermination::Returned)
            ));
            assert!(run.stdout.is_empty());
            assert!(run.stderr.is_empty());
        }

        // Negative twin: an unproved test postcondition must fail closed during side-table publication.
        let bad_source = standalone_stage_source(
            "\
machine test_unproved() -> u64
    ensures result == 100
    reaches none
{
    42
}
",
        );
        let refusal = discover_and_publish_side_table_tests(
            &bad_source,
            Some("test_"),
            &mut source_compiler::CompileTimings::default(),
        );
        assert!(
            refusal.is_err(),
            "unproved test postcondition must fail closed via side tables"
        );
    }

    #[test]
    fn side_table_multifile_and_bundled_library_registered_tests_compile_and_execute() {
        let mut files = source_compiler::representations::source_inputs::SourceMap::default();
        let helper_id = files
            .add_with_metadata(
                PathBuf::from("helper.omg"),
                "public machine add_one(value: u64) -> u64 reaches none {\n    value +% 1\n}\n"
                    .to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let bundled_id = files
            .add_with_metadata(
                PathBuf::from("math/double.omg"),
                "public machine double_u64(value: u64) -> u64 reaches none {\n    value +% value\n}\n"
                    .to_owned(),
                PathBuf::from("math"),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        let root_id = files
            .add_with_metadata(
                PathBuf::from("tests.omg"),
                "\
use helper.omg;
use {omega}/math/double.omg;

machine test_multifile_and_library() reaches none {
    let stepped: u64 = |helper|::add_one(20);
    let doubled: u64 = |double|::double_u64(stepped);
    let _check: bool = doubled == 42;
}
"
                .to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let parsed = source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            vec![root_id, helper_id, bundled_id],
            vec![
                source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::file_import(
                    root_id, helper_id, "helper",
                ),
                source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::file_import(
                    root_id, bundled_id, "double",
                ),
            ],
        )
        .expect("parse multi-file and bundled-library test fixture");
        let source = compiler::StageSource {
            parsed: Box::new(parsed),
            product: source_compiler::compile_product::ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: None,
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 0,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        };
        assert!(
            source_compiler::SideTablePipelineRequest::is_product_stage_source_eligible(&source)
        );

        let mut timings = source_compiler::CompileTimings::default();
        let published = discover_and_publish_side_table_tests(&source, Some("test_"), &mut timings)
            .expect("discover and publish multi-file + bundled-library tests via side tables");
        let names: Vec<&str> = published
            .iter()
            .map(|item| item.discovered.name.as_str())
            .collect();
        assert_eq!(names, vec!["test_multifile_and_library"]);

        let profile = TargetProfile::host_if_supported().unwrap_or(TargetProfile::LinuxX64);
        let run = psi::execute_side_table_artifact(
            &published[0].artifact,
            profile,
            super::TEST_PSI_WORK_ALLOWANCE,
        )
        .expect("execute multi-file + bundled-library side-table test in Psi");
        assert!(matches!(
            run.termination,
            observation::TestTermination::Psi(observation::PsiTermination::Returned)
        ));

        let compiled = source_compiler::SideTablePipelineRequest::compile_stage_product(
            &source,
            None,
            None,
            &mut source_compiler::CompileTimings::default(),
        )
        .expect("compile multi-file + bundled-library test via compile_stage_product");
        assert!(compiled.psi.semantic_bytes().starts_with(b"PSITERM\0"));
        assert!(
            compiled
                .psi
                .view()
                .module()
                .interfaces
                .external_providers
                .is_empty()
        );
        assert!(!plan::side_table_test_product_ready(&compiled, profile));
    }
}
