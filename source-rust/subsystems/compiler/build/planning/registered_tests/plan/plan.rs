//! Prepare the registered products and their destinations before invoking the first guest.
//! Execution consumes the same checked product used to report its bindings.
use super::observation::{EngineError, EngineRun};
use super::{
    Artifact, CompileRequest, Diagnostic, InstallationEnvironmentAssumption, ProductStage, Program,
    StageTimingStats, TargetProfile, TestExecution, run_test,
};
use source_compiler::registered_tests::{
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestInvocationInputs,
};
use source_declarations::declaration_selection::{
    DescribedProductEntry, ProductEntryBinding, RootBindingSelection,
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

#[derive(Clone, PartialEq, Eq)]
pub(super) struct PlannedTestAdapter {
    pub(super) path: String,
    pub(super) source_span: source_text::SourceSpan,
}

pub(super) struct PlannedTestRoot {
    pub(super) group: String,
    pub(super) name: String,
    pub(super) declaration: source_admission::RetainedDeclaration,
    pub(super) adapter: Option<PlannedTestAdapter>,
    pub(super) inputs: TestInvocationInputs,
    pub(super) expected: TestExpectations,
    pub(super) engines: TestEngineSelection,
    pub(super) providers: Vec<source_declarations::declaration_selection::ExecutedProductSelection>,
}

fn authorize_side_table_test_program<'a>(
    stage: &'a ProductStage<'a>,
    profile: TargetProfile,
    assumptions: &[InstallationEnvironmentAssumption],
    artifact: source_compiler::PublishedPsi,
    behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
) -> Result<Program<'a>, Vec<Diagnostic>> {
    let target = stage.native_target(profile, assumptions.to_vec())?;
    let artifact_identity = artifact.manifest().identity();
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
    Ok(Program::Psi {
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

struct CompiledSideTableTest {
    psi: source_compiler::PublishedPsi,
    behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    has_target_entry_contract: bool,
}

fn compile_side_table_single_test(
    stage: &ProductStage<'_>,
    target: TargetProfile,
    root: &PlannedTestRoot,
) -> Result<CompiledSideTableTest, Vec<Diagnostic>> {
    let mut source = stage.source();
    // A test is a separate root. Keep dependency defaults and non-provider
    // policy, but use only the overrides issued for this registration.
    let test_selections: Vec<_> = source
        .product
        .policy
        .executed
        .iter()
        .filter(|selection| selection.request.operation != super::BuildOperation::ProviderSelection)
        .chain(&root.providers)
        .cloned()
        .collect();
    source.product.policy.executed = &test_selections;
    let target_name = target.target_name();
    let target_slice = [target_name];
    let mut side_table_timings = source_compiler::CompileTimings::default();
    let test_span =
        source_text::SourceSpan::new(root.declaration.source().source_id, root.declaration.span());
    if let Some(adapter) = root.adapter.as_ref() {
        let adapter_binding = [ProductEntryBinding {
            source_span: adapter.source_span,
            slot: format!("{target_name}::ProgramEntry"),
            implementation: RootBindingSelection::AuthoredPath(adapter.path.clone()),
        }];
        source.product.calling_targets = &target_slice;
        source.product.realization_targets = &target_slice;
        source.product.root_binding_requests = &adapter_binding;
        let compiled = source_compiler::registered_tests::compile_adapted_test_via_side_tables(
            &source,
            &source_compiler::registered_tests::SideTableAdaptedTestRequest {
                test_name: &root.name,
                test_span,
                adapter_path: &adapter.path,
                adapter_span: adapter.source_span,
                target_name,
            },
            &mut side_table_timings,
        )?;
        return Ok(CompiledSideTableTest {
            psi: compiled.psi,
            behavior_exclusions: compiled.behavior_exclusions,
            has_target_entry_contract: compiled.has_target_entry_contract,
        });
    }
    // Discovery selected a declaration, so no Build path remains to resolve.
    let slot = format!("{target_name}::ProgramEntry");
    let test_binding = [ProductEntryBinding {
        source_span: test_span,
        implementation: RootBindingSelection::Described(DescribedProductEntry {
            declaration: root.declaration.clone(),
            machine_name: root.name.clone(),
            slot: slot.clone(),
        }),
        slot,
    }];
    source.product.calling_targets = &target_slice;
    source.product.realization_targets = &target_slice;
    source.product.root_binding_requests = &test_binding;
    match source_compiler::SideTablePipelineRequest::compile_stage_product(
        &source,
        None,
        None,
        &mut side_table_timings,
    ) {
        Ok(compiled) if side_table_test_product_ready(&compiled, target) => {
            return Ok(CompiledSideTableTest {
                psi: compiled.psi,
                behavior_exclusions: compiled.behavior_exclusions,
                has_target_entry_contract: true,
            });
        }
        Ok(_) => {}
        Err(diagnostics) => {
            let missing_storage_entry = diagnostics.iter().any(|diag| {
                diag.message.contains("ProgramStorageEntry::enter")
                    || diag.message.contains("has no exact core declaration")
            });
            if !missing_storage_entry {
                return Err(diagnostics);
            }
        }
    }
    let request = source_compiler::SideTablePipelineRequest::from_stage_source(
        &source,
        Some(&root.name),
        &mut side_table_timings,
    )?;
    let produced = source_compiler::publish_syntax_via_side_tables_with_timings(
        request,
        terminal_codec::TerminalPublication::Portable,
        &mut side_table_timings,
    )?;
    let sealed = produced.into_portable_publication().map_err(|error| {
        vec![
            Diagnostic::error(format!(
                "side-table registered test `{}` publication seal failed: {error:?}",
                root.name
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
    })?;
    Ok(CompiledSideTableTest {
        psi: Arc::new(sealed),
        behavior_exclusions: Vec::new(),
        has_target_entry_contract: false,
    })
}

pub(super) struct PlannedTest {
    pub(super) roster_index: usize,
    pub(super) cohort_id: Option<usize>,
    root: PlannedTestRoot,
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
    adapter: Option<String>,
    private_filesystem: bool,
    finite_input: bool,
    compile_native: bool,
    run_psi: bool,
}

impl CohortKey {
    pub(super) fn matches_root(
        &self,
        root: &PlannedTestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> bool {
        let (_, compile_native, run_psi) = PlannedTest::engines_for(root, target, request);
        self.private_filesystem == root.inputs.private_filesystem
            && self.compile_native == compile_native
            && self.run_psi == run_psi
            && self.finite_input == super::standard_input(&root.inputs, target).is_some()
            && self.providers == root.providers
            && self.adapter.as_deref() == root.adapter.as_ref().map(|a| a.path.as_str())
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
        root: &PlannedTestRoot,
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
        root: &PlannedTestRoot,
        target: TargetProfile,
        request: TestExecution,
    ) -> CohortKey {
        let (_, compile_native, run_psi) = Self::engines_for(root, target, request);
        CohortKey {
            providers: root.providers.clone(),
            adapter: root.adapter.as_ref().map(|a| a.path.clone()),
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
        _cohort_id: usize,
        items: Vec<(usize, PlannedTestRoot)>,
        target: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        keep_in_memory: &mut bool,
        stats: &mut StageTimingStats,
    ) -> Vec<Self> {
        let mut results = Vec::with_capacity(items.len());
        for (roster_index, root) in items {
            results.push(Self::prepare_single(
                stage,
                roster_index,
                root,
                target,
                assumptions,
                request,
                keep_in_memory,
                stats,
            ));
        }
        results
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn prepare_single(
        stage: &ProductStage<'_>,
        roster_index: usize,
        root: PlannedTestRoot,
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
            let compiled = compile_side_table_single_test(stage, target, &root)?;
            stats.single_source_to_psi += t_src.elapsed();
            if !compiled.has_target_entry_contract && !compile_native && run_psi {
                let producer =
                    psi_authorization::HostProducerTrust::accept("current compiler invocation");
                let authorized = psi_authorization::authorize_terminal_artifact(
                    Arc::clone(&compiled.psi),
                    Some(&producer),
                )
                .map_err(|error| {
                    vec![
                        Diagnostic::error(format!(
                            "side-table registered test authorization failed: {error:?}"
                        ))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                    ]
                })?;
                let loaded = product_publication::LoadedPsiProgram::from_authorized(authorized);
                return Ok(PreparedProduct {
                    psi: Some(super::psi::prepare_direct_loaded(loaded)),
                    native: None,
                    bindings: String::from("direct portable Psi"),
                });
            }
            let program = authorize_side_table_test_program(
                stage,
                target,
                assumptions,
                Arc::clone(&compiled.psi),
                &compiled.behavior_exclusions,
            )?;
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
