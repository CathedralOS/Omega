// Plans, compiles, and stages registered tests before any guest runs, ensuring each test
// executes the exact checked product whose provider bindings were reported in the plan.
//
// Compatible test roots (matching `CohortKey`: target, tags, provider overrides, adapter
// presence, filesystem/stdin shape, and scheduled engines) are compiled together via
// `prepare_cohort` into one shared Psi artifact and (when native is scheduled) one native
// cohort compilation. If cohort compilation fails for any reason, we fall back to
// `prepare_single` for each test in the cohort so exact per-test diagnostics and source
// spans are preserved. To keep memory bounded across large test suites, only the first
// loaded Psi artifact stays resident. Subsequent cohorts and single tests spill to disk.

// This module owns test planning, side-table compilation, and staging. Guest execution
// lives in `super::psi`, `super::native`, and `super::wasm`, and binding-receipt
// formatting lives in `bindings.rs`.

use super::observation::{EngineError, EngineRun};
use super::{
    Artifact, CompileRequest, Diagnostic, InstallationEnvironmentAssumption, ProductStage, Program,
    TargetProfile, TestExecution, TestPreparation, run_test,
};
use crate::planning::product::{authored_target_entry, target_entry};
use source_compiler::registered_tests::{
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestInvocationInputs,
};
use std::sync::Arc;
use std::time::{Duration, Instant};

mod bindings;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct PlannedTestAdapter {
    pub(super) path: String,
    pub(super) source_span: source_text::SourceSpan,
}

pub(super) struct PlannedTestRoot {
    pub(super) group: String,
    pub(super) tags: Vec<String>,
    pub(super) name: String,
    pub(super) declaration: source_admission::RetainedDeclaration,
    pub(super) adapter: Option<PlannedTestAdapter>,
    pub(super) inputs: TestInvocationInputs,
    pub(super) expected: TestExpectations,
    pub(super) engines: TestEngineSelection,
    pub(super) policy: Arc<[source_declarations::declaration_selection::ExecutedProductSelection]>,
}

fn authorize_artifact(
    artifact: source_compiler::PublishedPsi,
) -> Result<psi_authorization::AuthorizedTerminalArtifact, Vec<Diagnostic>> {
    let producer = psi_authorization::HostProducerTrust::accept("current compiler invocation");
    let authorized = psi_authorization::authorize_terminal_artifact(artifact, Some(&producer))
        .map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "side-table registered test authorization failed: {error:?}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
    Ok(authorized)
}

fn compile_test_program<'a>(
    stage: &'a ProductStage<'a>,
    cohort: &CohortKey,
    assumptions: &[InstallationEnvironmentAssumption],
    roots: &[&PlannedTestRoot],
    timings: &mut source_compiler::CompileTimings,
) -> Result<(Program<'a>, Vec<semantic_vocabulary::MachineId>), Vec<Diagnostic>> {
    use source_compiler::registered_tests::TestBinding;
    let grant = cohort.runner_grant(roots)?;
    let target = cohort.target;
    let mut source = stage.source();
    source.product.policy.executed = &cohort.policy;
    let target_name = target.target_name();
    let target_slice = [target_name];
    let bindings = roots
        .iter()
        .map(|root| TestBinding {
            test: target_entry(target, &root.declaration, &root.name),
            adapter: root
                .adapter
                .as_ref()
                .map(|adapter| authored_target_entry(target, adapter.source_span, &adapter.path)),
        })
        .collect::<Vec<_>>();
    source.product.calling_targets = &target_slice;
    source.product.realization_targets = &target_slice;
    source.product.root_binding_requests = std::slice::from_ref(bindings[0].entry());
    let mut compiled =
        source_compiler::compile_product::compile_test_cohort(&source, &bindings, timings)?;
    compiled.admit_dependency_uses(&source, &target_slice)?;
    let entries = std::mem::take(&mut compiled.test_entries);
    if entries.len() != roots.len()
        || compiled.psi.semantic_module().entry
            != Some(terminal_psi::TargetMachineCallable::Machine(entries[0]))
    {
        return Err(vec![Diagnostic::error(
            "registered test entry roster mismatch",
        )]);
    }
    if entries.len() > 1 {
        let authorized = authorize_artifact(Arc::clone(&compiled.psi))?;
        for &entry in &entries {
            terminal_runtime::CohortTestEntry::from_authorized(&authorized, entry)
                .map_err(|reason| vec![Diagnostic::error(reason)])?;
        }
    }
    let deployment = source_compiler::CheckedDeployment {
        compiled: Arc::new(compiled),
        subject: source.product.subject,
    };
    let program = stage.program_for_deployment(target, deployment, assumptions.to_vec(), grant)?;
    Ok((program, entries))
}

// Keep the product grouping through execution. The roster index only controls
// presentation order, including when neighboring tests use different providers.
pub(super) struct TestBatch {
    pub(super) tests: Vec<PlannedTest>,
    pub(super) psi: Option<Result<super::psi::StagedPsi, EngineError>>,
}

pub(super) struct PlannedTest {
    pub(super) roster_index: usize, // Original discovery order for deterministic reporting.
    root: PlannedTestRoot,
    target: TargetProfile,
    request: TestExecution,
    engines: Engines,
    product: Result<PreparedProduct, Vec<Diagnostic>>,
}

pub(super) struct PreparedProduct {
    pub(super) cohort_entry: Option<semantic_vocabulary::MachineId>,
    pub(super) native: Option<super::native::PreparedNativeTest>,
    bindings: String, // Pre-formatted binding receipt captured before dropping `CompletedProduct`.
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct CohortKey {
    policy: Arc<[source_declarations::declaration_selection::ExecutedProductSelection]>,
    target: TargetProfile,
    tags: Vec<String>,
    adapted: bool,
    private_filesystem: bool,
    finite_input: bool,
    compile_native: bool,
    run_psi: bool,
}

impl CohortKey {
    // An unavailable test still needs a checked Product and a binding report.
    // Only scheduled engines have an execution grant to check against the
    // admitted provider closure.
    fn runner_grant(
        &self,
        roots: &[&PlannedTestRoot],
    ) -> Result<Option<provider_admission::IsolatedExecutionGrant>, Vec<Diagnostic>> {
        let invalid = |reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        };
        if roots.is_empty() {
            return Err(invalid("registered test cohort has no entries"));
        }
        for root in roots {
            if self.private_filesystem != root.inputs.private_filesystem
                || self.finite_input != super::standard_input(&root.inputs, self.target).is_some()
            {
                return Err(invalid(
                    "registered test cohort has inconsistent execution inputs",
                ));
            }
            if !self.private_filesystem
                && (!root.inputs.files.is_empty() || !root.expected.files.is_empty())
            {
                return Err(invalid(
                    "declared test files need a filesystem backing for this invocation",
                ));
            }
        }
        if !self.compile_native && !self.run_psi {
            return Ok(None);
        }
        let capabilities = super::capabilities::Capabilities::for_target(self.target);
        for (scheduled, runner) in [
            (self.run_psi, capabilities.psi),
            (self.compile_native, capabilities.native),
        ] {
            if scheduled && let Some(reason) = runner.unavailable(&roots[0].inputs) {
                return Err(invalid(reason));
            }
        }
        Ok(Some(
            provider_admission::IsolatedExecutionGrant::captured_process(
                self.target,
                self.finite_input,
                self.private_filesystem,
            ),
        ))
    }

    pub(super) fn matches_root(
        &self,
        root: &PlannedTestRoot,
        target: TargetProfile,
        engines: Engines,
    ) -> bool {
        self.target == target
            && self.tags == root.tags
            && self.private_filesystem == root.inputs.private_filesystem
            && self.compile_native == engines.native.is_some_and(Destination::scheduled)
            && self.run_psi == engines.psi.scheduled()
            && self.finite_input == super::standard_input(&root.inputs, target).is_some()
            && self.policy == root.policy
            && self.adapted == root.adapter.is_some()
    }
}

#[derive(Clone, Copy)]
pub(super) struct Engines {
    pub(super) psi: Destination,
    pub(super) native: Option<Destination>,
}

#[derive(Clone, Copy)]
pub(super) struct Destination {
    policy: TestEnginePolicy,
    unavailable: Option<&'static str>, // Some(reason) when the host/target cannot run this engine; escalated to `Incomplete` if `policy == Required`.
}

impl Destination {
    fn scheduled(self) -> bool {
        self.policy != TestEnginePolicy::Disabled && self.unavailable.is_none()
    }

    fn describe(self, request: TestExecution) -> String {
        if self.policy == TestEnginePolicy::Disabled {
            return "explicitly disabled".into();
        }
        let requirement =
            if self.policy == TestEnginePolicy::Required || request == TestExecution::Compare {
                "required"
            } else {
                "if available"
            };
        match self.unavailable {
            None => format!("scheduled ({requirement})"),
            Some(reason) => format!("unavailable ({requirement}, {reason})"),
        }
    }

    pub(super) fn run(self, invoke: impl FnOnce() -> EngineRun) -> EngineRun {
        if self.policy == TestEnginePolicy::Disabled {
            return Err(EngineError::Unavailable(
                "explicitly disabled by the Build group".into(),
            ));
        }
        let outcome = match self.unavailable {
            None => invoke(),
            Some(reason) => Err(EngineError::Unavailable(reason.into())),
        };
        match (self.policy, outcome) {
            (TestEnginePolicy::Required, Err(EngineError::Unavailable(reason))) => {
                Err(EngineError::Incomplete(format!(
                    "required by the Build group but unavailable: {reason}"
                )))
            }
            (_, outcome) => outcome,
        }
    }
}

impl PlannedTest {
    pub(super) fn engines_for(
        root: &PlannedTestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> Engines {
        let capabilities = super::capabilities::Capabilities::for_target(target);
        let psi = Destination {
            policy: root.engines.psi,
            unavailable: capabilities.psi.unavailable(&root.inputs),
        };
        let native = match (request, root.engines.native) {
            (TestExecution::Interpret, TestEnginePolicy::Required) => Some(Destination {
                policy: TestEnginePolicy::Required,
                unavailable: Some("use `omega build --tests` for required native test execution"),
            }),
            (TestExecution::Interpret, _) => None,
            (_, policy) => Some(Destination {
                policy,
                unavailable: capabilities.native.unavailable(&root.inputs),
            }),
        };
        Engines { psi, native }
    }

    pub(super) fn cohort_key(
        root: &PlannedTestRoot,
        target: TargetProfile,
        engines: Engines,
    ) -> CohortKey {
        CohortKey {
            policy: Arc::clone(&root.policy),
            target,
            tags: root.tags.clone(),
            adapted: root.adapter.is_some(),
            private_filesystem: root.inputs.private_filesystem,
            finite_input: super::standard_input(&root.inputs, target).is_some(),
            compile_native: engines.native.is_some_and(Destination::scheduled),
            run_psi: engines.psi.scheduled(),
        }
    }

    pub(super) fn cohort_entry(&self) -> Option<semantic_vocabulary::MachineId> {
        self.product.as_ref().ok()?.cohort_entry
    }

    pub(super) const fn target(&self) -> TargetProfile {
        self.target
    }

    pub(super) fn prepare_cohort(
        stage: &ProductStage<'_>,
        items: Vec<(usize, PlannedTestRoot)>,
        cohort: CohortKey,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        preparation: &mut TestPreparation<'_>,
    ) -> Vec<TestBatch> {
        let CohortKey {
            compile_native,
            run_psi,
            target,
            ..
        } = cohort;
        let cohort_attempt = (|| -> Result<_, Vec<Diagnostic>> {
            let roots: Vec<_> = items.iter().map(|(_, root)| root).collect();
            let started = Instant::now();
            let (program, entries) =
                compile_test_program(stage, &cohort, assumptions, &roots, preparation.timings)?;
            preparation.stats.cohort_source_to_psi += started.elapsed();
            let mut natives: Vec<_> = (0..entries.len()).map(|_| None).collect();
            let started = Instant::now();
            let mut layouts = None;
            let invalid = |reason: &str| vec![Diagnostic::error(reason.to_owned())];
            let (bindings, retained) = if compile_native {
                let retained = compiler::compile_native_cohort(
                    program,
                    &entries,
                    preparation.timings,
                    |index, product| {
                        if run_psi && layouts.is_none() {
                            layouts = Some(super::psi::prepare_layouts(&product, target));
                        }
                        natives[index] = Some(super::native::stage(product, Some(entries[index])));
                        Ok(())
                    },
                )?;
                if natives.iter().any(Option::is_none) {
                    return Err(invalid("missing native cohort image"));
                }
                (
                    bindings::describe_retained(&retained).map_err(invalid)?,
                    Some(retained),
                )
            } else {
                let report =
                    compiler::compile_runtime_cohort(program, &entries, preparation.timings)?;
                layouts = Some(super::psi::prepare_layouts(&report, target));
                (
                    bindings::describe(&report).map_err(invalid)?,
                    report.into_retained_psi_program(),
                )
            };
            preparation.stats.cohort_native_compile += started.elapsed();
            let psi = run_psi.then(|| {
                super::psi::StagedPsi::prepare(
                    retained,
                    layouts.unwrap_or(Ok(None)),
                    &mut preparation.keep_in_memory,
                )
            });
            Ok((bindings, entries, natives, psi))
        })();
        match cohort_attempt {
            Ok((bindings, entries, staged_natives, psi)) => {
                preparation.stats.cohort_count += 1;
                preparation.stats.cohort_tests += items.len();
                let tests = items
                    .into_iter()
                    .zip(entries)
                    .zip(staged_natives)
                    .map(|(((roster_index, root), entry), native)| {
                        let engines = Self::engines_for(&root, target, request);
                        Self {
                            roster_index,
                            root,
                            target,
                            request,
                            engines,
                            product: Ok(PreparedProduct {
                                cohort_entry: Some(entry),
                                native,
                                bindings: bindings.clone(),
                            }),
                        }
                    })
                    .collect();
                vec![TestBatch { tests, psi }]
            }
            Err(diagnostics) => {
                if preparation.timings.is_enabled()
                    || std::env::var_os("OMEGA_TEST_TIMINGS").is_some()
                {
                    let first = diagnostics
                        .first()
                        .map(|diag| diag.message.as_str())
                        .unwrap_or("unknown reason");
                    eprintln!(
                        "OMEGA_TEST_TIMINGS cohort_fallback target={} count={} reason={}",
                        target.target_name(),
                        items.len(),
                        first
                    );
                }
                // Cohort fallback preserves exact per-test diagnostics and source spans.
                preparation.stats.single_tests += items.len();
                items
                    .into_iter()
                    .map(|(roster_index, root)| {
                        Self::prepare_single(
                            stage,
                            roster_index,
                            root,
                            target,
                            assumptions,
                            request,
                            preparation,
                        )
                    })
                    .collect()
            }
        }
    }

    pub(super) fn prepare_single(
        stage: &ProductStage<'_>,
        roster_index: usize,
        root: PlannedTestRoot,
        target: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        preparation: &mut TestPreparation<'_>,
    ) -> TestBatch {
        let engines = Self::engines_for(&root, target, request);
        let cohort = Self::cohort_key(&root, target, engines);
        let CohortKey {
            compile_native,
            run_psi,
            ..
        } = cohort;
        let mut prepare = || {
            let t_src = Instant::now();
            let (program, _) =
                compile_test_program(stage, &cohort, assumptions, &[&root], preparation.timings)?;
            preparation.stats.single_source_to_psi += t_src.elapsed();
            let request = match compile_native {
                true => CompileRequest::Native {
                    program,
                    entry_memory: &[],
                },
                false => CompileRequest::Runtime {
                    program,
                    entry_memory: &[],
                },
            };
            let t_native = Instant::now();
            let result =
                compiler::compile_with_timings(request, Default::default(), preparation.timings)
                    .map_err(compiler::stage_validators::NativeValidationError::into_diagnostics)?;
            preparation.stats.single_native_compile += t_native.elapsed();
            let report = match (compile_native, result.artifact) {
                (true, Artifact::Native(product)) | (false, Artifact::Runtime(product)) => product,
                _ => {
                    return Err(
                        vec![Diagnostic::error(
                        "compiler returned a product that does not match the registered test plan",
                    ).with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)],
                    );
                }
            };
            let bindings = bindings::describe(&report).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
            let layouts = run_psi.then(|| super::psi::prepare_layouts(&report, target));
            let (retained, native) = if compile_native {
                let retained = run_psi.then(|| report.retain_psi_program()).flatten();
                (retained, Some(super::native::stage(report, None)))
            } else {
                (report.into_retained_psi_program(), None)
            };
            let psi = layouts.map(|layouts| {
                super::psi::StagedPsi::prepare(retained, layouts, &mut preparation.keep_in_memory)
            });
            Ok((
                PreparedProduct {
                    cohort_entry: None,
                    native,
                    bindings,
                },
                psi,
            ))
        };
        let (product, psi) = match prepare() {
            Ok((product, psi)) => (Ok(product), psi),
            Err(mut errors) => {
                stage.product.attribute_diagnostics(&mut errors);
                (Err(errors), None)
            }
        };
        TestBatch {
            tests: vec![Self {
                roster_index,
                root,
                target,
                request,
                engines,
                product,
            }],
            psi,
        }
    }

    pub(super) fn describe(&self) -> String {
        let label = format!(
            "test plan for `{}` in group `{}` (target `{}`)",
            self.root.name,
            self.root.group,
            self.target.target_name()
        );
        match &self.product {
            Err(errors) => {
                let mut message = format!("{label}: not scheduled; cannot be produced: ");
                diagnostics::write_diagnostics(&mut message, errors)
                    .expect("writing to a String cannot fail");
                message
            }
            Ok(product) => format!(
                "{label}: Psi interpreter {}{}; {}",
                self.engines.psi.describe(self.request),
                self.engines
                    .native
                    .map_or_else(String::new, |destination| format!(
                        "; native {}",
                        destination.describe(self.request)
                    )),
                product.bindings
            ),
        }
    }

    pub(super) fn execute(
        self,
        interpreter: super::psi::TestInterpreter<'_, '_, '_>,
    ) -> (Vec<Diagnostic>, Duration, Duration) {
        let report_timings = std::env::var_os("OMEGA_TEST_TIMINGS").is_some();
        let name = format!("test `{}` in group `{}`", self.root.name, self.root.group);
        let target = self.target.target_name();
        if report_timings {
            eprintln!(
                "OMEGA_TEST_TIMINGS test_start target={target} group={} name={}",
                self.root.group, self.root.name
            );
        }
        let product = match self.product {
            Ok(product) => product,
            Err(mut rows) => {
                for row in &mut rows {
                    if row.is_error() {
                        row.message = format!(
                            "{name} cannot be produced: {} (target `{target}`)",
                            row.message
                        );
                    }
                }
                if report_timings {
                    eprintln!(
                        "OMEGA_TEST_TIMINGS test_done target={target} group={} name={} psi_ms=0.0 native_ms=0.0 ok=false",
                        self.root.group, self.root.name
                    );
                }
                return (rows, Duration::ZERO, Duration::ZERO);
            }
        };
        let (outcome, psi_dur, native_dur) = run_test(
            product,
            interpreter,
            &self.engines,
            &self.root.inputs,
            &self.root.expected,
            self.target,
            self.request,
        );
        if report_timings {
            eprintln!(
                "OMEGA_TEST_TIMINGS test_done target={target} group={} name={} psi_ms={:.1} native_ms={:.1} ok={}",
                self.root.group,
                self.root.name,
                psi_dur.as_secs_f64() * 1000.0,
                native_dur.as_secs_f64() * 1000.0,
                outcome.is_ok()
            );
        }
        let row = match outcome {
            Ok(status) => Diagnostic::note(format!(
                "{name} (target `{}`): {status}",
                self.target.target_name()
            )),
            Err(reason) => Diagnostic::error(format!(
                "{name} {reason} (target `{}`)",
                self.target.target_name()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        };
        (vec![row], psi_dur, native_dur)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cohort_key_separates_targets_tags_and_execution_inputs() {
        let mut files = source_compiler::representations::source_inputs::SourceMap::default();
        let file = files.add_with_metadata(
            "tests.omg".into(),
            "machine first() {}".into(),
            ".".into(),
            None,
            source_admission::SourceOrigin::User,
        );
        let mut root = PlannedTestRoot {
            group: "Checks::run".into(),
            name: "first".into(),
            declaration: source_admission::RetainedDeclaration::from_source_occurrence(
                file.clone(),
                source_text::Span { start: 8, end: 13 },
                symbols::SymbolKind::Machine,
            ),
            adapter: None,
            tags: vec![],
            inputs: Default::default(),
            expected: Default::default(),
            engines: Default::default(),
            policy: Default::default(),
        };
        let target = TargetProfile::LinuxX64;
        let request = TestExecution::Interpret;
        let engines = PlannedTest::engines_for(&root, target, request);
        let key = PlannedTest::cohort_key(&root, target, engines);
        root.name = "second".into();
        assert!(key.matches_root(&root, target, engines));
        assert!(!key.matches_root(&root, TargetProfile::LinuxArm64, engines));
        root.tags.push("other".into());
        assert!(!key.matches_root(&root, target, engines));
        root.tags.clear();
        assert!(key.runner_grant(&[]).is_err());
        root.expected.files.push((
            b"output".to_vec(),
            source_compiler::registered_tests::TestFileExpectation::Observe,
        ));
        assert!(key.runner_grant(&[&root]).is_err());
        root.inputs.private_filesystem = true;
        assert!(key.runner_grant(&[&root]).is_err());
        let bare = TargetProfile::Wasm32Freestanding;
        let unavailable = PlannedTest::engines_for(&root, bare, request);
        assert!(
            PlannedTest::cohort_key(&root, bare, unavailable)
                .runner_grant(&[&root])
                .unwrap()
                .is_none()
        );
        let mut inconsistent = PlannedTest::cohort_key(&root, bare, unavailable);
        inconsistent.run_psi = true;
        assert!(inconsistent.runner_grant(&[&root]).is_err());
        inconsistent.run_psi = false;
        inconsistent.compile_native = true;
        assert!(inconsistent.runner_grant(&[&root]).is_err());
        let available = PlannedTest::engines_for(&root, target, request);
        assert!(
            PlannedTest::cohort_key(&root, target, available)
                .runner_grant(&[&root])
                .unwrap()
                .is_some()
        );
        assert!(!key.matches_root(&root, target, engines));
    }

    #[test]
    fn destination_run_escalates_unavailable_when_required() {
        let required_unavailable = Destination {
            policy: TestEnginePolicy::Required,
            unavailable: Some("cross target"),
        };
        assert!(!required_unavailable.scheduled());
        assert!(matches!(
            required_unavailable.run(|| unreachable!("unavailable engine must not run")),
            Err(EngineError::Incomplete(message)) if message.contains("cross target")
        ));

        let optional_unavailable = Destination {
            policy: TestEnginePolicy::IfAvailable,
            unavailable: Some("cross target"),
        };
        assert!(!optional_unavailable.scheduled());
        assert!(matches!(
            optional_unavailable.run(|| unreachable!("unavailable engine must not run")),
            Err(EngineError::Unavailable(message)) if message == "cross target"
        ));

        let disabled = Destination {
            policy: TestEnginePolicy::Disabled,
            unavailable: None,
        };
        assert!(!disabled.scheduled());
        assert!(matches!(
            disabled.run(|| unreachable!("disabled engine must not run")),
            Err(EngineError::Unavailable(message)) if message.contains("disabled")
        ));
    }
}
