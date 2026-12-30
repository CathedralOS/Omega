// Plans, compiles, and stages registered tests before any guest runs, ensuring each test
// executes the exact checked product whose provider bindings were reported in the plan.
//
// Compile each compatible group through source-to-psi once. On a source/proof failure,
// attribute the cohort's diagnostics directly across its roots without re-compiling
// individual roots; on a downstream provider/native failure after source-to-psi succeeds,
// isolate per-entry bindings directly against the already-compiled cohort deployment.
// Only the first loaded Psi artifact stays resident. Later groups spill to disk.

// This module owns test planning, side-table compilation, and staging. Guest execution
// lives in `super::psi`, `super::native`, and `super::wasm`, and binding-receipt
// formatting lives in `bindings.rs`.

use super::observation::{EngineError, EngineRun};
use super::{
    Diagnostic, InstallationEnvironmentAssumption, ProductStage, TargetProfile, TestExecution,
    TestPreparation, run_test,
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
    pub(super) path: Arc<str>,
    pub(super) source_span: source_text::SourceSpan,
}

pub(super) struct PlannedTestRoot {
    pub(super) group: Arc<str>,
    pub(super) tags: Vec<Arc<str>>,
    pub(super) name: Arc<str>,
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

struct CompiledCohortDeployment {
    deployment: source_compiler::CheckedDeployment,
    grant: Option<provider_admission::IsolatedExecutionGrant>,
    entries: Vec<semantic_vocabulary::MachineId>,
}

fn compile_test_cohort_deployment(
    stage: &ProductStage<'_>,
    cohort: &CohortKey,
    roots: &[&PlannedTestRoot],
    timings: &mut source_compiler::CompileTimings,
) -> Result<CompiledCohortDeployment, Vec<Diagnostic>> {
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
    {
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
    Ok(CompiledCohortDeployment {
        deployment,
        grant,
        entries,
    })
}

fn attribute_cohort_diagnostics_for_root(
    root: &PlannedTestRoot,
    cohort_errors: &[Diagnostic],
) -> Vec<Diagnostic> {
    let source = root.declaration.source();
    let span = root.declaration.span();
    let start_line = diagnostics::resolve_line_column(&source.source, span.start).line;
    let end_line = diagnostics::resolve_line_column(&source.source, span.end).line;
    let root_name = root.name.as_ref();
    let matched: Vec<Diagnostic> = cohort_errors
        .iter()
        .filter(|diagnostic| {
            let location_matches = diagnostic
                .resolved_location
                .as_ref()
                .is_some_and(|location| {
                    location.path.as_path() == source.path.as_ref()
                        && location.line >= start_line
                        && location.line <= end_line
                });
            let span_matches = diagnostic.source_span.is_some_and(|source_span| {
                source_span.span.start >= span.start && source_span.span.end <= span.end
            });
            let message_matches = diagnostic.message.contains(&format!("`{root_name}`"));
            location_matches || span_matches || message_matches
        })
        .cloned()
        .collect();
    if matched.is_empty() {
        cohort_errors.to_vec()
    } else {
        matched
    }
}

fn stage_compiled_entries(
    stage: &ProductStage<'_>,
    cohort: &CohortKey,
    assumptions: &[InstallationEnvironmentAssumption],
    deployment: &source_compiler::CheckedDeployment,
    grant: Option<provider_admission::IsolatedExecutionGrant>,
    entries: &[semantic_vocabulary::MachineId],
    preparation: &mut TestPreparation<'_>,
) -> Result<
    (
        Arc<str>,
        Vec<Option<super::native::PreparedNativeTest>>,
        Option<Result<super::psi::StagedPsi, EngineError>>,
        Duration,
    ),
    Vec<Diagnostic>,
> {
    let target = cohort.target;
    let program = stage.program_for_deployment(
        target,
        source_compiler::CheckedDeployment {
            compiled: Arc::clone(&deployment.compiled),
            subject: deployment.subject,
        },
        assumptions.to_vec(),
        grant,
    )?;
    let started = Instant::now();
    let engine = if cohort.compile_native {
        provider_admission::ExecutionEngine::Native
    } else {
        provider_admission::ExecutionEngine::Psi
    };
    let report = compiler::compile_registered_tests(program, entries, engine, preparation.timings)?;
    let compile_time = started.elapsed();
    let bindings: Arc<str> = bindings::describe(&report)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?
        .into();
    let layouts = cohort
        .run_psi
        .then(|| super::psi::prepare_layouts(&report, target));
    let (retained, natives) = if cohort.compile_native {
        let retained = cohort
            .run_psi
            .then(|| report.retain_psi_program())
            .flatten();
        (retained, super::native::stage_cohort(report, entries))
    } else {
        (
            report.into_retained_psi_program(),
            (0..entries.len()).map(|_| None).collect(),
        )
    };
    let psi = layouts.map(|layouts| {
        super::psi::StagedPsi::prepare(retained, layouts, &mut preparation.keep_in_memory)
    });
    Ok((bindings, natives, psi, compile_time))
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
    pub(super) cohort_entry: semantic_vocabulary::MachineId,
    pub(super) native: Option<super::native::PreparedNativeTest>,
    bindings: Arc<str>, // Pre-formatted binding receipt captured before dropping `CompletedProduct`.
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct CohortKey {
    policy: Arc<[source_declarations::declaration_selection::ExecutedProductSelection]>,
    target: TargetProfile,
    tags: Vec<Arc<str>>,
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
                Err(EngineError::Incomplete(
                    format!("required by the Build group but unavailable: {reason}").into(),
                ))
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
        self.product
            .as_ref()
            .ok()
            .map(|product| product.cohort_entry)
    }

    pub(super) const fn target(&self) -> TargetProfile {
        self.target
    }

    pub(super) fn prepare_cohort(
        stage: &ProductStage<'_>,
        items: Vec<(usize, PlannedTestRoot)>,
        cohort: &CohortKey,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        preparation: &mut TestPreparation<'_>,
    ) -> Vec<TestBatch> {
        let target = cohort.target;
        let shared = items.len() > 1;
        let roots: Vec<_> = items.iter().map(|(_, root)| root).collect();
        let source_started = Instant::now();
        let compiled =
            match compile_test_cohort_deployment(stage, cohort, &roots, preparation.timings) {
                Ok(compiled) => compiled,
                Err(mut errors) => {
                    // Attribute source/proof cohort diagnostics directly across the
                    // cohort's roots without re-compiling every root individually.
                    stage.product.attribute_diagnostics(&mut errors);
                    let source_time = source_started.elapsed();
                    if shared {
                        preparation.stats.cohort_count += 1;
                        preparation.stats.cohort_tests += items.len();
                        preparation.stats.cohort_source_to_psi += source_time;
                    } else {
                        preparation.stats.single_tests += 1;
                        preparation.stats.single_source_to_psi += source_time;
                    }
                    let tests = items
                        .into_iter()
                        .map(|(roster_index, root)| {
                            let engines = Self::engines_for(&root, target, request);
                            let attributed = attribute_cohort_diagnostics_for_root(&root, &errors);
                            Self {
                                roster_index,
                                root,
                                target,
                                request,
                                engines,
                                product: Err(attributed),
                            }
                        })
                        .collect();
                    return vec![TestBatch { tests, psi: None }];
                }
            };
        let source_time = source_started.elapsed();

        match stage_compiled_entries(
            stage,
            cohort,
            assumptions,
            &compiled.deployment,
            compiled.grant.clone(),
            &compiled.entries,
            preparation,
        ) {
            Ok((bindings, staged_natives, psi, compile_time)) => {
                let stats = &mut preparation.stats;
                if shared {
                    stats.cohort_count += 1;
                    stats.cohort_tests += items.len();
                    stats.cohort_source_to_psi += source_time;
                    stats.cohort_native_compile += compile_time;
                } else {
                    stats.single_tests += 1;
                    stats.single_source_to_psi += source_time;
                    stats.single_native_compile += compile_time;
                }
                let tests = items
                    .into_iter()
                    .zip(compiled.entries)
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
                                cohort_entry: entry,
                                native,
                                bindings: Arc::clone(&bindings),
                            }),
                        }
                    })
                    .collect();
                vec![TestBatch { tests, psi }]
            }
            Err(_) if shared => {
                // Source-to-Psi succeeded once for the whole cohort; isolate
                // downstream provider/native diagnostics per entry directly on
                // the already-compiled deployment without re-running Stage 00..07.
                preparation.stats.cohort_count += 1;
                preparation.stats.cohort_tests += items.len();
                preparation.stats.cohort_source_to_psi += source_time;
                items
                    .into_iter()
                    .zip(compiled.entries)
                    .map(|((roster_index, root), entry)| {
                        let engines = Self::engines_for(&root, target, request);
                        let staged = stage_compiled_entries(
                            stage,
                            cohort,
                            assumptions,
                            &compiled.deployment,
                            compiled.grant.clone(),
                            std::slice::from_ref(&entry),
                            preparation,
                        );
                        match staged {
                            Ok((bindings, mut staged_natives, psi, compile_time)) => {
                                preparation.stats.cohort_native_compile += compile_time;
                                let native = staged_natives.pop().flatten();
                                TestBatch {
                                    tests: vec![Self {
                                        roster_index,
                                        root,
                                        target,
                                        request,
                                        engines,
                                        product: Ok(PreparedProduct {
                                            cohort_entry: entry,
                                            native,
                                            bindings,
                                        }),
                                    }],
                                    psi,
                                }
                            }
                            Err(mut errors) => {
                                stage.product.attribute_diagnostics(&mut errors);
                                TestBatch {
                                    tests: vec![Self {
                                        roster_index,
                                        root,
                                        target,
                                        request,
                                        engines,
                                        product: Err(errors),
                                    }],
                                    psi: None,
                                }
                            }
                        }
                    })
                    .collect()
            }
            Err(mut errors) => {
                stage.product.attribute_diagnostics(&mut errors);
                let (roster_index, root) = items
                    .into_iter()
                    .next()
                    .expect("nonempty registered test batch");
                preparation.stats.single_tests += 1;
                preparation.stats.single_source_to_psi += source_time;
                let tests = vec![Self {
                    roster_index,
                    engines: Self::engines_for(&root, target, request),
                    root,
                    target,
                    request,
                    product: Err(errors),
                }];
                vec![TestBatch { tests, psi: None }]
            }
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
                    for row in rows.iter().filter(|row| row.is_error()) {
                        eprintln!(
                            "OMEGA_TEST_TIMINGS test_error target={target} group={} name={} reason={:?}",
                            self.root.group, self.root.name, row.message
                        );
                    }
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
            // The ordered report is buffered until the last test. Preserve the
            // engine verdict even if a later test outlives the outer deadline.
            if let Err(reason) = &outcome {
                eprintln!(
                    "OMEGA_TEST_TIMINGS test_error target={target} group={} name={} reason={reason:?}",
                    self.root.group, self.root.name
                );
            }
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
            Err(EngineError::Unavailable(message)) if &*message == "cross target"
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
