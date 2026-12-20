// Plans, compiles, and stages registered tests before any guest runs, ensuring each test
// executes the exact checked product whose provider bindings were reported in the plan.
//
// Compatible test roots (matching `CohortKey`: target, tags, provider overrides, adapter
// presence, filesystem/stdin shape, and scheduled engines) are compiled together via
// `prepare_cohort` into one shared Psi artifact and (when native is scheduled) one native
// cohort compilation. If cohort compilation fails for any reason, we fall back to
// `prepare_single` for each test in the cohort so exact per-test diagnostics and source
// spans are preserved. To keep memory bounded across large test suites, only the first
// loaded Psi artifact stays resident (`*keep_in_memory = false` after first retention);
// subsequent cohorts and single tests spill their Psi artifact to disk.

// This module owns test planning, side-table compilation, and staging. Guest execution
// lives in `super::psi`, `super::native`, and `super::wasm`, and binding-receipt
// formatting lives in `bindings.rs`.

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
    let external_providers_ready = module.interfaces.external_providers.iter().all(|row| {
        matches!(
            row.sealed_intrinsic,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::Wasm(_))
        )
    });
    module.entry.is_some()
        && module.program_entry_contract(target_name).is_ok()
        && external_providers_ready
        && provider_work_ready
}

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
    pub(super) providers: Vec<source_declarations::declaration_selection::ExecutedProductSelection>,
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

fn authorize_side_table_test_program<'a>(
    stage: &'a ProductStage<'a>,
    profile: TargetProfile,
    assumptions: &[InstallationEnvironmentAssumption],
    authorized: psi_authorization::AuthorizedTerminalArtifact,
    behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
) -> Result<Program<'a>, Vec<Diagnostic>> {
    let target = stage.native_target(profile, assumptions.to_vec())?;
    let artifact_identity = authorized.artifact().manifest().identity();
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
    entries: Vec<semantic_vocabulary::MachineId>, // Non-empty for multi-test cohorts; empty for single-entry tests.
    psi: source_compiler::PublishedPsi,
    behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    has_target_entry_contract: bool, // False when compiled as direct portable Psi without a target entry contract.
    product: Option<Arc<source_compiler::compile_product::SideTableCompiledProduct>>, // Retained so test cohorts inherit Product native bindings and suppliers.
}

fn compile_side_table_tests(
    stage: &ProductStage<'_>,
    target: TargetProfile,
    roots: &[&PlannedTestRoot],
) -> Result<CompiledSideTableTest, Vec<Diagnostic>> {
    let root = roots[0];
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
    let test_span = |root: &PlannedTestRoot| {
        source_text::SourceSpan::new(root.declaration.source().source_id, root.declaration.span())
    };
    if let Some(adapter) = root.adapter.as_ref() {
        let adapter_binding = [ProductEntryBinding {
            source_span: adapter.source_span,
            slot: format!("{target_name}::ProgramEntry"),
            implementation: RootBindingSelection::AuthoredPath(adapter.path.clone()),
        }];
        source.product.calling_targets = &target_slice;
        source.product.realization_targets = &target_slice;
        source.product.root_binding_requests = &adapter_binding;
        let requests: Vec<_> = roots
            .iter()
            .map(|root| {
                let adapter = root.adapter.as_ref().expect("adapted cohort");
                source_compiler::registered_tests::SideTableAdaptedTestRequest {
                    test_name: &root.name,
                    test_span: test_span(root),
                    adapter_path: &adapter.path,
                    adapter_span: adapter.source_span,
                    target_name,
                }
            })
            .collect();
        let compiled = source_compiler::registered_tests::compile_adapted_cohort(
            &source,
            &requests,
            &mut side_table_timings,
        )?;
        return Ok(CompiledSideTableTest {
            entries: compiled.entries,
            psi: compiled.psi,
            behavior_exclusions: compiled.behavior_exclusions,
            has_target_entry_contract: compiled.has_target_entry_contract,
            product: None,
        });
    }
    // Preserve the exact declaration selected by discovery for every root.
    let slot = format!("{target_name}::ProgramEntry");
    let test_binding: Vec<_> = roots
        .iter()
        .map(|root| ProductEntryBinding {
            source_span: test_span(root),
            implementation: RootBindingSelection::Described(DescribedProductEntry {
                declaration: root.declaration.clone(),
                machine_name: root.name.clone(),
                slot: slot.clone(),
            }),
            slot: slot.clone(),
        })
        .collect();
    source.product.calling_targets = &target_slice;
    source.product.realization_targets = &target_slice;
    source.product.root_binding_requests = &test_binding[..1];
    if roots.len() > 1 {
        let compiled = source_compiler::compile_product::compile_test_cohort(
            &source,
            &test_binding,
            &mut side_table_timings,
        )?;
        if !side_table_test_product_ready(&compiled, target) {
            return Err(vec![Diagnostic::error(
                "test cohort requires individual product admission",
            )]);
        }
        return Ok(CompiledSideTableTest {
            entries: compiled.test_entries.clone(),
            psi: Arc::clone(&compiled.psi),
            behavior_exclusions: compiled.behavior_exclusions.clone(),
            has_target_entry_contract: true,
            product: Some(Arc::new(compiled)),
        });
    }
    match source_compiler::SideTablePipelineRequest::compile_stage_product(
        &source,
        None,
        None,
        &mut side_table_timings,
    ) {
        Ok(compiled) if side_table_test_product_ready(&compiled, target) => {
            return Ok(CompiledSideTableTest {
                entries: Vec::new(),
                psi: Arc::clone(&compiled.psi),
                behavior_exclusions: compiled.behavior_exclusions.clone(),
                has_target_entry_contract: true,
                product: Some(Arc::new(compiled)),
            });
        }
        Ok(_) => {}
        Err(diagnostics) => {
            // Standalone tests without a `ProgramStorageEntry::enter` contract can still
            // run as direct portable Psi; any other compilation error fails immediately.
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
        entries: Vec::new(),
        psi: Arc::new(sealed),
        behavior_exclusions: Vec::new(),
        has_target_entry_contract: false,
        product: None,
    })
}

pub(super) struct PlannedTest {
    pub(super) roster_index: usize, // Original discovery order for deterministic reporting.
    pub(super) cohort_id: Option<usize>, // Groups tests that share one prepared Psi cohort artifact.
    root: PlannedTestRoot,
    target: TargetProfile,
    request: TestExecution,
    engines: Engines,
    product: Result<PreparedProduct, Vec<Diagnostic>>,
}

pub(super) struct PreparedProduct {
    pub(super) psi: Option<super::psi::PreparedPsiTest>,
    pub(super) native: Option<super::native::PreparedNativeTest>,
    bindings: String, // Pre-formatted binding receipt captured before dropping `CompletedProduct`.
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct CohortKey {
    providers: Vec<source_declarations::declaration_selection::ExecutedProductSelection>,
    target: TargetProfile,
    tags: Vec<String>,
    adapted: bool,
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
        self.target == target
            && self.tags == root.tags
            && self.private_filesystem == root.inputs.private_filesystem
            && self.compile_native == compile_native
            && self.run_psi == run_psi
            && self.finite_input == super::standard_input(&root.inputs, target).is_some()
            && self.providers == root.providers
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
            target,
            tags: root.tags.clone(),
            adapted: root.adapter.is_some(),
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

    pub(super) fn prepare_cohort(
        stage: &ProductStage<'_>,
        cohort_id: usize,
        items: Vec<(usize, PlannedTestRoot)>,
        target: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        request: TestExecution,
        keep_in_memory: &mut bool,
        stats: &mut StageTimingStats,
    ) -> Vec<Self> {
        let mut results = Vec::with_capacity(items.len());
        enum CohortPsiState {
            Loaded(Arc<Result<product_publication::LoadedPsiProgram, String>>),
            Spilled(Arc<product_publication::SpilledPsiProgram>),
        }
        let (_, compile_native, run_psi) = Self::engines_for(&items[0].1, target, request);
        let retain_loaded = run_psi && *keep_in_memory;
        let cohort_attempt = (|| -> Result<_, Vec<Diagnostic>> {
            if items.iter().any(|(_, root)| {
                !root.inputs.private_filesystem
                    && (!root.inputs.files.is_empty() || !root.expected.files.is_empty())
            }) {
                return Err(vec![Diagnostic::error(
                    "test files require private storage",
                )]);
            }
            let roots: Vec<_> = items.iter().map(|(_, root)| root).collect();
            let started = Instant::now();
            let compiled = compile_side_table_tests(stage, target, &roots)?;
            stats.cohort_source_to_psi += started.elapsed();
            let entries = compiled.entries;
            if entries.len() != roots.len() {
                return Err(vec![Diagnostic::error("test entry roster mismatch")]);
            }
            let mut natives: Vec<_> = (0..entries.len()).map(|_| None).collect();
            let authorized = authorize_artifact(compiled.psi)?;
            if authorized.artifact().semantic_module().entry
                != Some(terminal_psi::TargetMachineCallable::Machine(entries[0]))
            {
                return Err(vec![Diagnostic::error("cohort primary entry mismatch")]);
            }
            for &entry in &entries {
                terminal_runtime::CohortTestEntry::from_authorized(&authorized, entry)
                    .map_err(|reason| vec![Diagnostic::error(reason)])?;
            }
            if !compiled.has_target_entry_contract && !compile_native && run_psi {
                let loaded = product_publication::LoadedPsiProgram::from_authorized(authorized);
                return Ok((
                    String::from("direct portable Psi"),
                    entries,
                    natives,
                    Some(CohortPsiState::Loaded(Arc::new(Ok(loaded)))),
                    Arc::new(Ok(None)),
                ));
            }
            let program = match compiled.product {
                Some(product) => stage.published_side_table_program(
                    target,
                    product,
                    stage.source().product.subject,
                    assumptions.to_vec(),
                )?,
                None => authorize_side_table_test_program(
                    stage,
                    target,
                    assumptions,
                    authorized,
                    &compiled.behavior_exclusions,
                )?,
            };
            let started = Instant::now();
            let mut timings = Default::default();
            let mut layouts = None;
            let invalid = |reason: &str| vec![Diagnostic::error(reason.to_owned())];
            let (bindings, retained) = if compile_native {
                let retained = compiler::compile_native_cohort(
                    program,
                    &entries,
                    &mut timings,
                    |index, product| {
                        if run_psi && layouts.is_none() {
                            layouts = Some(super::psi::prepare_layouts(&product, target));
                        }
                        natives[index] =
                            Some(super::native::stage_cohort_entry(product, entries[index]));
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
                let report = compiler::compile_runtime_cohort(program, &entries, &mut timings)?;
                layouts = Some(super::psi::prepare_layouts(&report, target));
                (
                    bindings::describe(&report).map_err(invalid)?,
                    report.into_retained_psi_program(),
                )
            };
            stats.cohort_native_compile += started.elapsed();
            let shared = if run_psi {
                let retained = retained.ok_or_else(|| invalid("missing cohort Psi"))?;
                Some(if retain_loaded {
                    CohortPsiState::Loaded(Arc::new(retained.into_loaded()))
                } else {
                    CohortPsiState::Spilled(Arc::new(
                        retained
                            .spill()
                            .map_err(|_| invalid("cannot spill cohort Psi"))?,
                    ))
                })
            } else {
                None
            };
            Ok((
                bindings,
                entries,
                natives,
                shared,
                Arc::new(layouts.unwrap_or(Ok(None))),
            ))
        })();
        match cohort_attempt {
            Ok((bindings, entries, staged_natives, shared_psi, shared_layouts)) => {
                stats.cohort_count += 1;
                stats.cohort_tests += items.len();
                // Only the first loaded cohort stays resident in memory; flip the flag
                // so later cohorts spill their Psi artifact to disk instead of stacking RSS.
                if matches!(shared_psi, Some(CohortPsiState::Loaded(_))) {
                    *keep_in_memory = false;
                }
                for ((roster_index, root), (entry_id, staged)) in items
                    .into_iter()
                    .zip(entries.into_iter().zip(staged_natives))
                {
                    let (engines, ..) = Self::engines_for(&root, target, request);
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
                        items.len(),
                        first
                    );
                }
                // Cohort fallback preserves exact per-test diagnostics and source spans.
                stats.single_tests += items.len();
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
            }
        }
        results
    }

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
            let compiled = compile_side_table_tests(stage, target, &[&root])?;
            stats.single_source_to_psi += t_src.elapsed();
            let authorized = authorize_artifact(compiled.psi)?;
            if !compiled.has_target_entry_contract && !compile_native && run_psi {
                let loaded = product_publication::LoadedPsiProgram::from_authorized(authorized);
                return Ok(PreparedProduct {
                    psi: Some(super::psi::prepare_direct_loaded(loaded)),
                    native: None,
                    bindings: String::from("direct portable Psi"),
                });
            }
            let program = match compiled.product {
                Some(product) => stage.published_side_table_program(
                    target,
                    product,
                    stage.source().product.subject,
                    assumptions.to_vec(),
                )?,
                None => authorize_side_table_test_program(
                    stage,
                    target,
                    assumptions,
                    authorized,
                    &compiled.behavior_exclusions,
                )?,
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
        let mut product = prepare();
        if let Err(errors) = &mut product {
            stage.product.attribute_diagnostics(errors);
        }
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
            providers: vec![],
        };
        let target = TargetProfile::LinuxX64;
        let request = TestExecution::Interpret;
        let key = PlannedTest::cohort_key(&root, target, request);
        root.name = "second".into();
        assert!(key.matches_root(&root, target, request));
        assert!(!key.matches_root(&root, TargetProfile::LinuxArm64, request));
        root.tags.push("other".into());
        assert!(!key.matches_root(&root, target, request));
        root.tags.clear();
        root.inputs.private_filesystem = true;
        assert!(!key.matches_root(&root, target, request));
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
