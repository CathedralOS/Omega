//! Prepare the registered products and their destinations before invoking the first guest.
//! Execution consumes the same checked product used to report its bindings.
use super::observation::{EngineError, EngineRun};
use super::{
    Artifact, CompileRequest, Diagnostic, InstallationEnvironmentAssumption, ProductStage, Program,
    RegisteredTests, StageTimingStats, TargetProfile, TestExecution, run_test,
};
use provider_admission::IsolatedExecutionGrant;
use source_compiler::registered_tests::{TestEnginePolicy, TestRoot};
use source_declarations::declaration_selection::{
    BuildOperation, ProductEntryBinding, RootBindingSelection,
};
use std::sync::Arc;
use std::time::{Duration, Instant};

mod bindings;

pub(super) fn side_table_test_product_ready(
    compiled: &source_compiler::compile_product::SideTableCompiledProduct,
    target: TargetProfile,
) -> bool {
    let module = compiled.psi.view().module();
    let target_name = target.target_name();
    let provider_work_ready = !compiled.provider_work.iter().any(|(name, work)| {
        name == target_name
            && matches!(
                work,
                source_compiler::compile_product::SideTableProviderWork::PrepareLayouts(_)
            )
    });
    module.entry.is_some()
        && module.program_entry_contract(target_name).is_ok()
        && module.interfaces.external_providers.is_empty()
        && provider_work_ready
}

fn can_publish_single_test_via_side_tables(
    stage: &ProductStage<'_>,
    source: &compiler::StageSource<'_>,
    root: &TestRoot,
    assumptions: &[InstallationEnvironmentAssumption],
) -> bool {
    let configuration = &stage.product.evaluated().configuration;
    let has_incompatible_policy_request =
        configuration
            .product_selection_requests
            .iter()
            .any(|event| match event.request.operation {
                BuildOperation::TestGroupRegistration => event.request.operands.len() != 1,
                BuildOperation::LogWriteLine
                | BuildOperation::ProviderSelection
                | BuildOperation::ServiceExclusion => false,
                _ => true,
            });
    source_compiler::SideTablePipelineRequest::is_product_stage_source_eligible(source)
        && assumptions.is_empty()
        && root.providers.is_empty()
        && !root.inputs.private_filesystem
        && !root.name.contains("::")
        && stage.product.runtime_consents.is_none()
        && stage.product.package_inputs().is_none()
        && configuration.enabled_unsafe_atoms.is_empty()
        && configuration.native_binding_requests.is_empty()
        && configuration.native_export_requests.is_empty()
        && !has_incompatible_policy_request
}

fn authorize_side_table_test_program<'a>(
    stage: &'a ProductStage<'a>,
    profile: TargetProfile,
    artifact: source_compiler::PublishedPsi,
    behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
) -> Option<Program<'a>> {
    let target = stage.native_target(profile, Vec::new()).ok()?;
    let artifact_identity = artifact.manifest().identity();
    let producer = psi_authorization::HostProducerTrust::accept("current compiler invocation");
    let authorized =
        psi_authorization::authorize_terminal_artifact(artifact, Some(&producer)).ok()?;
    Some(Program::Psi {
        program: authorized,
        target: compiler::NativeTarget {
            profile: target.profile,
            requested_boundaries: Vec::new(),
            installation: compiler::TargetProviderInstallation::new(
                artifact_identity,
                target.profile,
                Default::default(),
            ),
            application: target.settings.application,
            optimizations: target.settings.optimizations,
            behavior_exclusions,
            x86_features: target.settings.x86_features,
            x86_scalar_fma_provider: target.settings.x86_scalar_fma_provider,
        },
    })
}

fn try_prepare_side_table_single_compiled(
    stage: &ProductStage<'_>,
    target: TargetProfile,
    root: &TestRoot,
    assumptions: &[InstallationEnvironmentAssumption],
) -> Option<source_compiler::compile_product::SideTableCompiledProduct> {
    let mut source = stage.source();
    if !can_publish_single_test_via_side_tables(stage, &source, root, assumptions) {
        return None;
    }
    let target_name = target.target_name();
    let target_slice = [target_name];
    let test_binding = [ProductEntryBinding {
        source_span: source_text::SourceSpan::default(),
        slot: format!("{target_name}::ProgramEntry"),
        implementation: RootBindingSelection::AuthoredPath(root.name.clone()),
    }];
    source.product.calling_targets = &target_slice;
    source.product.realization_targets = &target_slice;
    source.product.root_binding_requests = &test_binding;
    let mut side_table_timings = source_compiler::CompileTimings::default();
    let compiled = source_compiler::SideTablePipelineRequest::compile_stage_product(
        &source,
        None,
        None,
        &mut side_table_timings,
    )
    .ok()?;
    if !side_table_test_product_ready(&compiled, target) {
        return None;
    }
    Some(compiled)
}

pub(super) struct PlannedTest {
    pub(super) roster_index: usize,
    pub(super) cohort_id: Option<usize>,
    root: TestRoot,
    target: TargetProfile,
    request: TestExecution,
    engines: Engines,
    product: Result<PreparedProduct, Vec<Diagnostic>>,
}

pub(super) struct PreparedProduct {
    pub(super) psi: Option<super::psi::PreparedPsiTest>,
    pub(super) native: Option<super::native::PreparedNativeTest>,
    bindings: String,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct CohortKey {
    providers: Vec<source_declarations::declaration_selection::ExecutedProductSelection>,
    private_filesystem: bool,
    finite_input: bool,
    compile_native: bool,
    run_psi: bool,
}

impl CohortKey {
    pub(super) fn matches_root(
        &self,
        root: &TestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> bool {
        let (_, compile_native, run_psi) = PlannedTest::engines_for(root, target, request);
        self.private_filesystem == root.inputs.private_filesystem
            && self.compile_native == compile_native
            && self.run_psi == run_psi
            && self.finite_input == super::standard_input(&root.inputs, target).is_some()
            && self.providers == root.providers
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
    unavailable: Option<&'static str>,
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
        root: &TestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> (Engines, bool, bool) {
        let linux = matches!(target, TargetProfile::LinuxX64 | TargetProfile::LinuxArm64);
        let darwin = matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
        let wasm_private_fs = matches!(
            target,
            TargetProfile::Wasm32Wasi | TargetProfile::Wasm64Wasi | TargetProfile::Wasm32WasiP2
        );
        let windows_host_private_psi = cfg!(windows)
            && matches!(
                target,
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
            )
            && TargetProfile::host_if_supported() == Some(target);
        let psi_private_filesystem = linux || darwin || windows_host_private_psi || wasm_private_fs;
        let psi_missing_adapter = (root.inputs.private_filesystem && !psi_private_filesystem)
            .then_some("the target has no private filesystem adapter");
        let native_missing_adapter = (root.inputs.private_filesystem
            && !(linux || wasm_private_fs))
            .then_some("the target has no private filesystem adapter");
        let psi = Destination {
            policy: root.engines.psi,
            unavailable: psi_missing_adapter,
        };
        let native = match (request, root.engines.native) {
            (TestExecution::Interpret, TestEnginePolicy::Required) => Some(Destination {
                policy: TestEnginePolicy::Required,
                unavailable: Some("use `omega build --tests` for required native test execution"),
            }),
            (TestExecution::Interpret, _) => None,
            (_, policy) => Some(Destination {
                policy,
                unavailable: if TargetProfile::host_if_supported() == Some(target)
                    || target.is_wasm()
                {
                    native_missing_adapter
                } else {
                    Some("its target does not execute on this host")
                },
            }),
        };
        let compile_native = native.is_some_and(Destination::scheduled);
        let run_psi = psi.scheduled();
        (Engines { psi, native }, compile_native, run_psi)
    }

    pub(super) fn cohort_key(
        root: &TestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> CohortKey {
        let (_, compile_native, run_psi) = Self::engines_for(root, target, request);
        CohortKey {
            providers: root.providers.clone(),
            private_filesystem: root.inputs.private_filesystem,
            finite_input: super::standard_input(&root.inputs, target).is_some(),
            compile_native,
            run_psi,
        }
    }

    pub(super) fn shared_spilled_psi(
        &self,
    ) -> Option<&Arc<product_publication::SpilledPsiProgram>> {
        self.product
            .as_ref()
            .ok()
            .and_then(|product| product.psi.as_ref())
            .and_then(super::psi::PreparedPsiTest::shared_spilled)
    }

    pub(super) fn shared_loaded_psi(
        &self,
    ) -> Option<&Arc<Result<product_publication::LoadedPsiProgram, String>>> {
        self.product
            .as_ref()
            .ok()
            .and_then(|product| product.psi.as_ref())
            .and_then(super::psi::PreparedPsiTest::shared_loaded)
    }

    pub(super) fn shared_cohort_entry(&self) -> Option<semantic_vocabulary::MachineId> {
        self.product
            .as_ref()
            .ok()
            .and_then(|product| product.psi.as_ref())
            .and_then(super::psi::PreparedPsiTest::cohort_entry)
    }

    pub(super) fn shared_psi_layouts(
        &self,
    ) -> Option<
        &Arc<
            Result<
                Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>,
                EngineError,
            >,
        >,
    > {
        self.product
            .as_ref()
            .ok()
            .and_then(|product| product.psi.as_ref())
            .map(super::psi::PreparedPsiTest::shared_layouts)
    }

    pub(super) const fn target(&self) -> TargetProfile {
        self.target
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn prepare_cohort(
        stage: &ProductStage<'_>,
        suite: &RegisteredTests<'_>,
        cohort_id: usize,
        items: Vec<(usize, TestRoot)>,
        target: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        keep_in_memory: &mut bool,
        stats: &mut StageTimingStats,
    ) -> Vec<Self> {
        let mut results = Vec::with_capacity(items.len());
        let mut valid: Vec<(usize, TestRoot, Engines, bool, bool)> = Vec::new();
        for (roster_index, root) in items {
            let (engines, compile_native, run_psi) = Self::engines_for(&root, target, request);
            if !root.inputs.private_filesystem
                && (!root.inputs.files.is_empty() || !root.expected.files.is_empty())
            {
                results.push(Self {
                    roster_index,
                    cohort_id: None,
                    root,
                    target,
                    request,
                    engines,
                    product: Err(vec![
                        Diagnostic::error(
                            "declared test files need a filesystem backing for this invocation",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                    ]),
                });
                continue;
            }
            valid.push((roster_index, root, engines, compile_native, run_psi));
        }
        if valid.len() < 2 {
            for (roster_index, root, _, _, _) in valid {
                results.push(Self::prepare_single(
                    stage,
                    suite,
                    roster_index,
                    root,
                    target,
                    assumptions,
                    request,
                    keep_in_memory,
                    stats,
                ));
            }
            return results;
        }
        enum CohortPsiState {
            Loaded(Arc<Result<product_publication::LoadedPsiProgram, String>>),
            Spilled(Arc<product_publication::SpilledPsiProgram>),
        }
        let engines = valid[0].2;
        let compile_native = valid[0].3;
        let run_psi = valid[0].4;
        if compile_native && target.is_wasm() {
            for (roster_index, root, ..) in valid {
                results.push(Self::prepare_single(
                    stage,
                    suite,
                    roster_index,
                    root,
                    target,
                    assumptions,
                    request,
                    keep_in_memory,
                    stats,
                ));
            }
            return results;
        }
        let valid_roots: Vec<&TestRoot> = valid.iter().map(|(_, r, ..)| r).collect();
        let retain_loaded = run_psi && *keep_in_memory;
        let cohort_attempt = (|| -> Result<_, Vec<Diagnostic>> {
            let mut native_target = stage.native_target(target, assumptions.to_vec())?;
            native_target.isolated_execution_grant =
                Some(IsolatedExecutionGrant::captured_process(
                    target,
                    super::standard_input(&valid_roots[0].inputs, target).is_some(),
                    valid_roots[0].inputs.private_filesystem,
                ));
            let t_src = Instant::now();
            #[cfg(feature = "legacy-typed-trees")]
            let compiled = suite.compile_cohort(&valid_roots)?;
            #[cfg(not(feature = "legacy-typed-trees"))]
            let compiled: source_compiler::registered_tests::CohortPsiPublication = {
                let _ = valid_roots;
                return Err(vec![Diagnostic::error(
                    "legacy registered test cohort compilation requires legacy-typed-trees",
                )]);
            };
            stats.cohort_source_to_psi += t_src.elapsed();
            if compiled.entries.len() != valid_roots.len() {
                return Err(vec![
                    Diagnostic::error("cohort compilation returned mismatched entry roster")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]);
            }
            let program = Program::CheckedSource {
                publication: compiled.publication,
                suppliers: stage,
                runtime_consent: stage.runtime_consent(target)?,
                target: native_target,
            };
            let entries = compiled.entries;
            if compile_native {
                let mut staged_natives: Vec<Option<super::native::PreparedNativeTest>> =
                    (0..entries.len()).map(|_| None).collect();
                let mut cohort_layouts: Option<
                    Result<
                        Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>,
                        EngineError,
                    >,
                > = None;
                let t_native = Instant::now();
                let mut native_timings = Default::default();
                let retained_psi = compiler::compile_native_cohort(
                    program,
                    &entries,
                    &mut native_timings,
                    |index, product| {
                        if run_psi && cohort_layouts.is_none() {
                            cohort_layouts = Some(super::psi::prepare_layouts(&product, target));
                        }
                        staged_natives[index] =
                            Some(super::native::stage_cohort_entry(product, entries[index]));
                        Ok(())
                    },
                )?;
                stats.cohort_native_compile += t_native.elapsed();
                let bindings =
                    bindings::describe_retained(&retained_psi).map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                        )]
                    })?;
                let shared_psi = if !run_psi {
                    drop(retained_psi);
                    None
                } else if retain_loaded {
                    Some(CohortPsiState::Loaded(Arc::new(retained_psi.into_loaded())))
                } else {
                    super::psi::spill_psi_program(Some(retained_psi))
                        .map_err(|err| {
                            vec![
                                Diagnostic::error(format!(
                                    "cannot spill cohort Psi artifact: {err:?}"
                                ))
                                .with_refusal_kind(
                                    diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                                ),
                            ]
                        })?
                        .map(|spilled| CohortPsiState::Spilled(Arc::new(spilled)))
                };
                let shared_layouts = Arc::new(cohort_layouts.unwrap_or(Ok(None)));
                Ok((
                    bindings,
                    entries,
                    staged_natives,
                    shared_psi,
                    shared_layouts,
                ))
            } else if run_psi {
                let t_native = Instant::now();
                let mut native_timings = Default::default();
                let report =
                    compiler::compile_runtime_cohort(program, &entries, &mut native_timings)?;
                stats.cohort_native_compile += t_native.elapsed();
                let bindings =
                    bindings::describe(&report).map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                        )]
                    })?;
                let shared_layouts = Arc::new(super::psi::prepare_layouts(&report, target));
                let retained_psi = report.into_retained_psi_program();
                let shared_psi = if retain_loaded {
                    retained_psi
                        .map(|retained| CohortPsiState::Loaded(Arc::new(retained.into_loaded())))
                } else {
                    super::psi::spill_psi_program(retained_psi)
                        .map_err(|err| {
                            vec![
                                Diagnostic::error(format!(
                                    "cannot spill cohort Psi artifact: {err:?}"
                                ))
                                .with_refusal_kind(
                                    diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                                ),
                            ]
                        })?
                        .map(|spilled| CohortPsiState::Spilled(Arc::new(spilled)))
                };
                let staged_natives: Vec<Option<super::native::PreparedNativeTest>> =
                    (0..entries.len()).map(|_| None).collect();
                Ok((
                    bindings,
                    entries,
                    staged_natives,
                    shared_psi,
                    shared_layouts,
                ))
            } else {
                Err(Vec::new())
            }
        })();
        match cohort_attempt {
            Ok((bindings, entries, staged_natives, shared_psi, shared_layouts)) => {
                if matches!(shared_psi, Some(CohortPsiState::Loaded(_))) {
                    *keep_in_memory = false;
                }
                for ((roster_index, root, engines, ..), (entry_id, staged)) in valid
                    .into_iter()
                    .zip(entries.into_iter().zip(staged_natives))
                {
                    let prepared_psi = shared_psi.as_ref().map(|psi_state| match psi_state {
                        CohortPsiState::Loaded(loaded) => super::psi::prepare_cohort_loaded_entry(
                            Arc::clone(loaded),
                            Arc::clone(&shared_layouts),
                            entry_id,
                        ),
                        CohortPsiState::Spilled(spilled) => super::psi::prepare_cohort_entry(
                            Arc::clone(spilled),
                            Arc::clone(&shared_layouts),
                            entry_id,
                        ),
                    });
                    results.push(Self {
                        roster_index,
                        cohort_id: shared_psi.as_ref().map(|_| cohort_id),
                        root,
                        target,
                        request,
                        engines,
                        product: Ok(PreparedProduct {
                            psi: prepared_psi,
                            native: staged,
                            bindings: bindings.clone(),
                        }),
                    });
                }
            }
            Err(diagnostics) => {
                if std::env::var_os("OMEGA_TEST_TIMINGS").is_some() {
                    let first = diagnostics
                        .first()
                        .map(|diag| diag.message.as_str())
                        .unwrap_or("unknown reason");
                    eprintln!(
                        "OMEGA_TEST_TIMINGS cohort_fallback target={} count={} reason={}",
                        target.target_name(),
                        valid.len(),
                        first
                    );
                }
                // Cohort fallback preserves exact per-test diagnostics and source spans.
                for (roster_index, root, ..) in valid {
                    results.push(Self::prepare_single(
                        stage,
                        suite,
                        roster_index,
                        root,
                        target,
                        assumptions,
                        request,
                        keep_in_memory,
                        stats,
                    ));
                }
            }
        }
        let _ = engines;
        results
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn prepare_single(
        stage: &ProductStage<'_>,
        suite: &RegisteredTests<'_>,
        roster_index: usize,
        root: TestRoot,
        target: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        keep_in_memory: &mut bool,
        stats: &mut StageTimingStats,
    ) -> Self {
        let (engines, compile_native, run_psi) = Self::engines_for(&root, target, request);
        let mut prepare = || {
            if !root.inputs.private_filesystem
                && (!root.inputs.files.is_empty() || !root.expected.files.is_empty())
            {
                return Err(vec![
                    Diagnostic::error(
                        "declared test files need a filesystem backing for this invocation",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]);
            }
            let t_src = Instant::now();
            let side_table_compiled =
                try_prepare_side_table_single_compiled(stage, target, &root, assumptions);
            let program = if let Some(compiled) = side_table_compiled.as_ref()
                && let Some(side_table_program) = authorize_side_table_test_program(
                    stage,
                    target,
                    Arc::clone(&compiled.psi),
                    &compiled.behavior_exclusions,
                ) {
                stats.single_source_to_psi += t_src.elapsed();
                side_table_program
            } else {
                let mut native_target = stage.native_target(target, assumptions.to_vec())?;
                native_target.isolated_execution_grant =
                    Some(IsolatedExecutionGrant::captured_process(
                        target,
                        super::standard_input(&root.inputs, target).is_some(),
                        root.inputs.private_filesystem,
                    ));
                #[cfg(feature = "legacy-typed-trees")]
                let publication = suite.compile(&root).map_err(|mut errors| {
                    stage.product.attribute_diagnostics(&mut errors);
                    errors
                })?;
                #[cfg(not(feature = "legacy-typed-trees"))]
                let publication: source_compiler::PublishedTargetProgram = {
                    let _ = root;
                    return Err(vec![Diagnostic::error(
                        "legacy registered test compilation requires legacy-typed-trees",
                    )]);
                };
                stats.single_source_to_psi += t_src.elapsed();
                Program::CheckedSource {
                    publication,
                    suppliers: stage,
                    runtime_consent: stage.runtime_consent(target)?,
                    target: native_target,
                }
            };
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
            let result = compiler::compile(request, Default::default())
                .map_err(compiler::stage_validators::NativeValidationError::into_diagnostics)?;
            stats.single_native_compile += t_native.elapsed();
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
            // Release the heavy `CompletedProduct` (`ObjectArtifact`, `ExecutableImage`,
            // `NativePhysicalOriginals`) immediately so the plan holds only staged native
            // paths and minimal Psi execution metadata across all tests.
            let (prepared_psi, prepared_native) = if compile_native {
                let prepared_psi = if run_psi {
                    if *keep_in_memory {
                        *keep_in_memory = false;
                        Some(super::psi::prepare_loaded(&report, target))
                    } else {
                        Some(super::psi::prepare(&report, target))
                    }
                } else {
                    None
                };
                let prepared_native = Some(super::native::stage(report));
                (prepared_psi, prepared_native)
            } else if run_psi {
                let prepared_psi = if *keep_in_memory {
                    *keep_in_memory = false;
                    super::psi::prepare_owned_loaded(report, target)
                } else {
                    super::psi::prepare_owned(report, target)
                };
                (Some(prepared_psi), None)
            } else {
                drop(report);
                (None, None)
            };
            Ok(PreparedProduct {
                psi: prepared_psi,
                native: prepared_native,
                bindings,
            })
        };
        let product = prepare();
        Self {
            roster_index,
            cohort_id: None,
            root,
            target,
            request,
            engines,
            product,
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
