// Opens a single-use `PreparedBuildExecution` with its invocation work account and freezes `ReturnedBuild` into `ComputedBuildConfig`.

use crate::build_execution::{ComputedBuildConfig, ReturnedBuild};
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::BuildEvaluationSponsorLimits;
use diagnostics::Diagnostic;
use package_compilation::build_declarations::BuildRequest;
use std::sync::Arc;

enum ExecutionArtifacts {
    Active {
        original_sources: Option<Arc<super::OriginalBuildSources>>,
        produced: Arc<source_compiler::publication::ProducedTerminalProgram>,
        accepted: Arc<source_compiler::publication::AcceptedTerminalSummary>,
        providers:
            Arc<crate::build_execution::admission::provider_execution::BuildProviderInstallation>,
        default_sources: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
        resolved_provider_backings: Vec<source_compiler::ResolvedBuildProviderBacking>,
    },
    Released {
        custody_identity: terminal_codec::TerminalExecutionIdentity,
        retained_code: terminal_codec::RetainedTerminalCode,
        selected_build_declaration: source_admission::RetainedDeclaration,
        callable_identity: String,
    },
    Empty,
}

pub struct PreparedBuildExecution {
    arguments: Arc<[String]>,
    pub(crate) network: package_compilation::build_execution::BuildNetworkInvocation,
    pub(crate) programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
    artifacts: ExecutionArtifacts,
    account: build_model::accounting::EvaluationInvocationAccount, // 100,000-work invocation account; must match `ReturnedBuild.account` on completion.
    entry_name: String,
    entry_span: source_text::SourceSpan,
    filesystem_reachable: bool,
    filesystem_scope: package_compilation::BuildMachineFilesystemScope,
    host_issued: bool, // One-shot guard so a dropped or failed activation cannot restart.
    default_source: bool,
    execution_profile: Option<target::TargetProfile>,
}

impl PreparedBuildExecution {
    pub(in crate::build_execution) fn prepare(
        invocation: source_compiler::SideTableBuildInvocation,
        filesystem_scope: package_compilation::BuildMachineFilesystemScope,
        providers: crate::build_execution::admission::provider_execution::BuildProviderInstallation,
        programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
        network: package_compilation::build_execution::BuildNetworkInvocation,
        evaluation_sponsor: Option<BuildEvaluationSponsor>,
        execution_profile: Option<target::TargetProfile>,
        default_source: bool,
        default_sources: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
        original_sources: Option<Arc<super::OriginalBuildSources>>,
        arguments: Arc<[String]>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let account = begin_invocation_account(&invocation.entry_name, evaluation_sponsor)?;
        let filesystem_reachable = invocation
            .produced
            .build_filesystem()
            .calls_for(invocation.produced.view())
            .is_some_and(|calls| !calls.is_empty());
        Ok(Self {
            arguments,
            network,
            programs,
            artifacts: ExecutionArtifacts::Active {
                original_sources,
                accepted: invocation.accepted,
                produced: Arc::new(invocation.produced),
                providers: Arc::new(providers),
                default_sources,
                resolved_provider_backings: invocation.resolved_provider_backings,
            },
            account,
            entry_name: invocation.entry_name,
            entry_span: invocation.entry_span,
            filesystem_reachable,
            filesystem_scope,
            host_issued: false,
            default_source,
            execution_profile,
        })
    }

    pub fn host(
        &mut self,
    ) -> Result<Arc<crate::build_execution::TerminalBuildHost>, Vec<Diagnostic>> {
        if self.host_issued {
            return Err(self.refuse("Build invocation already issued its execution host"));
        }
        let ExecutionArtifacts::Active {
            original_sources,
            produced,
            accepted,
            providers,
            default_sources,
            resolved_provider_backings,
        } = &self.artifacts
        else {
            return Err(self.refuse("Build invocation already released its execution host"));
        };
        self.host_issued = true;
        super::TerminalBuildHost::from_admitted_summary(
            Arc::clone(produced),
            Arc::clone(accepted),
            Arc::clone(providers),
            &self.account,
            &self.entry_name,
            self.entry_span,
            &self.filesystem_scope,
            Arc::clone(&self.programs),
            self.network,
            self.execution_profile,
            self.default_source,
            default_sources.clone(),
            original_sources.clone(),
            self.arguments.clone(),
            resolved_provider_backings.clone(),
        )
        .map_err(|reason| self.refuse(&reason))
    }

    pub(crate) fn validate_return(&self, returned: &ReturnedBuild) -> Result<(), Vec<Diagnostic>> {
        let identity_matches = match &self.artifacts {
            ExecutionArtifacts::Active { produced, .. } => {
                returned.identity == produced.view().custody_identity()
            }
            ExecutionArtifacts::Released {
                custody_identity, ..
            } => returned.identity == *custody_identity,
            ExecutionArtifacts::Empty => false,
        };
        if !self.host_issued
            || !self.account.same_invocation(&returned.account)
            || !identity_matches
        {
            return Err(self.refuse("Build completion belongs to another invocation"));
        }
        Ok(())
    }

    /// Release retained checked summaries, source maps, and host installations
    /// immediately after interpretation returns so pending settlements across
    /// a dependency graph only keep compact entry metadata and retained code.
    pub(crate) fn release_after_interpret(&mut self) -> Result<(), Vec<Diagnostic>> {
        if !self.host_issued {
            return Err(
                self.refuse("Build invocation must issue its host before releasing artifacts")
            );
        }
        if matches!(self.artifacts, ExecutionArtifacts::Released { .. }) {
            return Ok(());
        }
        let artifacts = std::mem::replace(&mut self.artifacts, ExecutionArtifacts::Empty);
        let ExecutionArtifacts::Active {
            original_sources,
            produced,
            accepted,
            providers,
            default_sources,
            resolved_provider_backings,
        } = artifacts
        else {
            self.artifacts = artifacts;
            return Err(self.refuse("Build invocation already released its execution artifacts"));
        };
        let entry_span = self.entry_span;
        let source_file = accepted
            .source_map()
            .and_then(|map| map.file_at(entry_span))
            .ok_or_else(|| self.refuse("side-table Build entry lost its source file"))?;
        let selected_build_declaration =
            source_admission::RetainedDeclaration::from_retained_parts(
                source_file.clone(),
                entry_span.span,
                symbols::SymbolKind::Machine,
            )
            .map_err(|reason| self.refuse(reason))?;
        let view = produced.view();
        let custody_identity = view.custody_identity();
        let module = view.module();
        let callable_identity = module
            .entry
            .and_then(|entry| match entry {
                semantic_vocabulary::TargetMachineCallable::Machine(id) => module.machine(id),
                _ => None,
            })
            .and_then(|body| body.declaration.as_ref())
            .and_then(|decl| module.identities.text(decl.callable))
            .map(str::to_owned)
            .unwrap_or_else(|| self.entry_name.clone());
        let retained_code = produced.retain_code();
        drop(resolved_provider_backings);
        drop(default_sources);
        drop(providers);
        drop(accepted);
        drop(original_sources);
        drop(produced);
        self.artifacts = ExecutionArtifacts::Released {
            custody_identity,
            retained_code,
            selected_build_declaration,
            callable_identity,
        };
        Ok(())
    }

    pub(crate) fn complete(
        self,
        completed: crate::build_execution::ReturnedBuild,
    ) -> Result<ComputedBuildConfig, Vec<Diagnostic>> {
        self.validate_return(&completed)?;
        if completed.successor_entry().is_some() {
            return Err(self.refuse("an interpreted successor must run before opening a Product"));
        }
        if completed.source_join.is_none()
            && completed
                .requests
                .iter()
                .any(|issued| matches!(issued.request(), BuildRequest::Dependency { .. }))
        {
            return Err(self.refuse(
                "dependency requests require coordinator settlement before Product compilation",
            ));
        }
        self.freeze(completed)
    }

    pub(crate) fn complete_successor(
        self,
        completed: ReturnedBuild,
        libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
    ) -> Result<ComputedBuildConfig, Vec<Diagnostic>> {
        self.validate_return(&completed)?;
        if completed.successor_entry().is_none() {
            return Err(self.refuse("only a Build that selected a successor can prepare its entry"));
        }
        completed
            .validate_successor_libraries(libraries)
            .map_err(|reason| self.refuse(&reason))?;
        package_compilation::build_declarations::CheckedEntrySchema::check_successor(
            &completed.root_bindings,
            &completed.product_selections,
            &completed.native_bindings,
        )
        .map_err(|reason| self.refuse(reason))?;
        if !completed.exclusions.is_empty()
            || completed.settings != Default::default()
            || completed.optimization_report != Default::default()
        {
            return Err(self.refuse(
                "this interpreted successor has an unsupported executable selection or setting",
            ));
        }
        self.freeze(completed)
    }

    fn freeze(mut self, completed: ReturnedBuild) -> Result<ComputedBuildConfig, Vec<Diagnostic>> {
        let declaration = completed.declaration().cloned();
        let entry_schema = package_compilation::build_declarations::CheckedEntrySchema::check(
            declaration.as_ref(),
            &completed.root_bindings,
            &completed.product_selections,
            &completed.native_bindings,
            &completed.native_exports,
        )
        .map_err(|reason| self.refuse(reason))?;
        let mut observations =
            package_compilation::CapturedBuildObservations::new(&self.filesystem_scope);
        if let Some(filesystem) = completed.filesystem {
            observations.retain_filesystem_effects(filesystem)?;
        }
        observations.retain_build_log(
            completed
                .output
                .log
                .publish(&self.account)
                .map_err(|reason| self.refuse(&reason))?,
        )?;
        let observation_summary =
            observations.settle(self.filesystem_reachable, &self.entry_name)?;
        if entry_schema.artifact_only()
            && observation_summary.required_output_settlements().is_empty()
        {
            return Err(self.refuse("artifact-only Build requires at least one completed output"));
        }
        let generated_sources = observation_summary.generated_sources().to_vec();
        let usage = *self
            .account
            .snapshot()
            .map_err(|error| self.refuse(&error.to_string()))?
            .record();
        let preparations = Arc::new(completed.preparations);
        let native_binding_evaluation = if completed.native_bindings.is_empty() {
            None
        } else {
            Some(Arc::new(
                build_model::receipts::NativeBuildEvaluation::from_execution(
                    completed.identity.semantic(),
                    Arc::clone(&preparations),
                    usage,
                    observation_summary.identity().digest(),
                )
                .map_err(|reason| self.refuse(&reason))?,
            ))
        };
        self.release_after_interpret()?;
        let ExecutionArtifacts::Released {
            custody_identity: _,
            retained_code,
            selected_build_declaration,
            callable_identity,
        } = std::mem::replace(&mut self.artifacts, ExecutionArtifacts::Empty)
        else {
            return Err(self.refuse("side-table Build entry lost its released artifacts"));
        };
        validate_native_export_locators(&completed.native_exports)
            .map_err(|reason| self.refuse(&reason))?;
        Ok(ComputedBuildConfig {
            entry_schema,
            dependency_preparations: preparations,
            accepted_builds: vec![retained_code],
            settings: completed.settings,
            native_binding_evaluation,
            root_binding_requests: completed.root_bindings,
            declared_product_selections: completed.declared_product_selections,
            product_selection_requests: completed.product_selections,
            native_binding_requests: completed.native_bindings,
            native_export_requests: completed.native_exports,
            native_formations: completed.native_formations,
            enabled_unsafe_atoms: completed.enabled_unsafe_atoms,
            behavior_exclusion_requests: completed.exclusions,
            project_declaration: declaration,
            optimization_report_request: completed.optimization_report,
            evaluation_usage: Some(usage),
            observation_summary: Some(observation_summary),
            executed_entry: Some(crate::build_evaluation_result::ExecutedBuildEntry {
                declaration: selected_build_declaration,
                callable_identity,
            }),
            generated_sources,
        })
    }

    fn refuse(&self, reason: &str) -> Vec<Diagnostic> {
        failed(&self.entry_name, reason)
    }
}

fn begin_invocation_account(
    machine_name: &str,
    evaluation_sponsor: Option<BuildEvaluationSponsor>,
) -> Result<build_model::accounting::EvaluationInvocationAccount, Vec<Diagnostic>> {
    let refuse = |reason: String| failed(machine_name, &reason);
    let measurement = crate::build_execution::activation::measurement();
    const INVOCATION_WORK: u64 = 100_000;
    let sponsor = match evaluation_sponsor {
        Some(sponsor) => sponsor,
        None => {
            let limits = BuildEvaluationSponsorLimits::new(
                INVOCATION_WORK,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
            )
            .ok_or_else(|| refuse("invalid standalone Build limits".into()))?;
            BuildEvaluationSponsor::new_with_measurement(limits, measurement)
                .map_err(|error| refuse(error.to_string()))?
        }
    };
    sponsor
        .begin_invocation(measurement, INVOCATION_WORK)
        .map_err(|error| refuse(error.to_string()))
}

fn failed(name: &str, reason: &str) -> Vec<Diagnostic> {
    let message = format!("Terminal Build `{name}` failed: {reason}");
    vec![
        Diagnostic::error(message)
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
    ]
}

fn export_locator_matches_target(
    locator: &semantic_vocabulary::ForeignExportCandidate,
    target: semantic_vocabulary::source_selections::ProductTarget,
) -> bool {
    use semantic_vocabulary::ForeignExportCandidate;
    use semantic_vocabulary::source_selections::ProductTarget;

    matches!(
        (locator, target),
        (
            ForeignExportCandidate::PeByName { .. } | ForeignExportCandidate::PeByOrdinal { .. },
            ProductTarget::WindowsX86_64 | ProductTarget::WindowsArm64,
        ) | (
            ForeignExportCandidate::ElfVersioned { .. },
            ProductTarget::LinuxX86_64 | ProductTarget::LinuxArm64,
        ) | (
            ForeignExportCandidate::MachOSymbol { .. },
            ProductTarget::MacosArm64
                | ProductTarget::MacosX86_64
                | ProductTarget::IosArm64
                | ProductTarget::IosArm64Simulator,
        ) | (
            ForeignExportCandidate::WasmExport { .. },
            ProductTarget::Wasm32Wasi
                | ProductTarget::Wasm32Freestanding
                | ProductTarget::Wasm32WasiP2
                | ProductTarget::Wasm64Wasi
                | ProductTarget::Wasm64Freestanding,
        )
    )
}

fn export_symbol_name(locator: &semantic_vocabulary::ForeignExportCandidate) -> Option<&[u8]> {
    use semantic_vocabulary::ForeignExportCandidate;

    match locator {
        ForeignExportCandidate::PeByName { export, .. } => Some(export.as_slice()),
        ForeignExportCandidate::PeByOrdinal { export, .. } if !export.is_empty() => {
            Some(export.as_slice())
        }
        ForeignExportCandidate::PeByOrdinal { .. } => None,
        ForeignExportCandidate::ElfVersioned { symbol, .. }
        | ForeignExportCandidate::MachOSymbol { symbol, .. } => Some(symbol.as_slice()),
        ForeignExportCandidate::WasmExport { name } => Some(name.as_slice()),
    }
}

fn export_pe_ordinal(locator: &semantic_vocabulary::ForeignExportCandidate) -> Option<u16> {
    match locator {
        semantic_vocabulary::ForeignExportCandidate::PeByOrdinal { ordinal, .. } => Some(*ordinal),
        semantic_vocabulary::ForeignExportCandidate::PeByName { .. }
        | semantic_vocabulary::ForeignExportCandidate::ElfVersioned { .. }
        | semantic_vocabulary::ForeignExportCandidate::MachOSymbol { .. }
        | semantic_vocabulary::ForeignExportCandidate::WasmExport { .. } => None,
    }
}

#[cfg(test)]
fn collect_accepted_build_bodies(
    activation: &source_admission::RetainedDeclaration,
    candidates: impl IntoIterator<
        Item = (
            semantic_vocabulary::MachineId,
            bool,
            bool,
            bool,
            source_admission::RetainedDeclaration,
        ),
    >,
) -> std::sync::Arc<
    [(
        source_admission::RetainedDeclaration,
        semantic_vocabulary::MachineId,
    )],
> {
    let entry_file = activation.source();
    candidates
        .into_iter()
        .filter_map(
            |(body, is_public, supplies_checked_body, is_instantiated, declaration)| {
                if !is_public || !supplies_checked_body || is_instantiated {
                    return None;
                }
                let file = declaration.source();
                (file.package_root == entry_file.package_root
                    && file.package_identity == entry_file.package_identity
                    && file.dependency_scope == entry_file.dependency_scope)
                    .then_some((declaration, body))
            },
        )
        .collect::<Vec<_>>()
        .into()
}

fn validate_native_export_locators(
    exports: &[source_compiler::representations::declaration_selection::ExecutedNativeExport],
) -> Result<(), String> {
    use semantic_vocabulary::ForeignExportCandidate;
    use semantic_vocabulary::source_selections::ProductTarget;

    if exports.is_empty() {
        return Ok(());
    }

    // Up to 8 exports, a linear scan over a stack array avoids heap allocations;
    // larger export tables switch to sorted tail-first vectors (sorted input
    // hits the tail check in O(1) without shifting).
    const SMALL_EXPORT_LIMIT: usize = 8;
    let use_sorted_tables = exports.len() > SMALL_EXPORT_LIMIT;
    let mut seen_small: [(ProductTarget, Option<&[u8]>, Option<u16>); SMALL_EXPORT_LIMIT] =
        [(ProductTarget::LinuxX86_64, None, None); SMALL_EXPORT_LIMIT];
    let mut seen_small_count = 0usize;
    let mut seen_names: Vec<(&'static str, &[u8])> = if use_sorted_tables {
        Vec::with_capacity(exports.len())
    } else {
        Vec::new()
    };
    let mut seen_ordinals: Vec<(&'static str, u16)> = Vec::new();

    for export in exports {
        if !export_locator_matches_target(&export.locator, export.target) {
            return Err(format!(
                "Build::export_native locator `{}` does not match target `{}`",
                export.locator.case_name(),
                export.target.canonical_name()
            ));
        }
        if let ForeignExportCandidate::WasmExport { name } = &export.locator
            && std::str::from_utf8(name).is_err()
        {
            return Err("Build::export_native WasmExport name must be valid UTF-8".into());
        }
        let current_name = export_symbol_name(&export.locator);
        let current_ordinal = export_pe_ordinal(&export.locator);

        if use_sorted_tables {
            let target_name = export.target.canonical_name();
            if let Some(name) = current_name {
                let key = (target_name, name);
                match lookup_sorted_tail_first(&seen_names, &key) {
                    Ok(_) => {
                        return Err(format!(
                            "Build::export_native repeats export symbol name on target `{target_name}`"
                        ));
                    }
                    Err(insert_index) if insert_index == seen_names.len() => seen_names.push(key),
                    Err(insert_index) => seen_names.insert(insert_index, key),
                }
            }
            if let Some(ordinal) = current_ordinal {
                let key = (target_name, ordinal);
                match lookup_sorted_tail_first(&seen_ordinals, &key) {
                    Ok(_) => {
                        return Err(format!(
                            "Build::export_native repeats PE export ordinal {ordinal} on target `{target_name}`"
                        ));
                    }
                    Err(insert_index) if insert_index == seen_ordinals.len() => {
                        seen_ordinals.push(key);
                    }
                    Err(insert_index) => seen_ordinals.insert(insert_index, key),
                }
            }
        } else {
            for &(prior_target, prior_name, prior_ordinal) in &seen_small[..seen_small_count] {
                if prior_target != export.target {
                    continue;
                }
                if current_name.is_some() && current_name == prior_name {
                    return Err(format!(
                        "Build::export_native repeats export symbol name on target `{}`",
                        export.target.canonical_name()
                    ));
                }
                if let Some(ordinal) = current_ordinal
                    && prior_ordinal == Some(ordinal)
                {
                    return Err(format!(
                        "Build::export_native repeats PE export ordinal {ordinal} on target `{}`",
                        export.target.canonical_name()
                    ));
                }
            }
            seen_small[seen_small_count] = (export.target, current_name, current_ordinal);
            seen_small_count += 1;
        }
    }
    Ok(())
}

fn lookup_sorted_tail_first<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search(target) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::validate_native_export_locators;
    use package_compilation::build_declarations::CheckedEntrySchema;
    use package_compilation::build_declarations::{
        BuildDeclaration, PackageDeclaration, ProjectName, SharedLibraryDeclaration,
    };
    use semantic_vocabulary::ForeignExportCandidate;
    use semantic_vocabulary::source_selections::ProductTarget;
    use source_compiler::representations::declaration_selection::{
        BuildOperation, ExecutedNativeExport, ProductDeclarationRequest,
    };
    use std::sync::Arc;

    fn shared_library_declaration() -> BuildDeclaration {
        BuildDeclaration::SharedLibrary(SharedLibraryDeclaration {
            name: ProjectName::parse("demo_lib").expect("valid project name"),
        })
    }

    fn export_entry(
        target: ProductTarget,
        locator: ForeignExportCandidate,
    ) -> ExecutedNativeExport {
        ExecutedNativeExport {
            request: Arc::new(ProductDeclarationRequest {
                source_span: source_text::SourceSpan::default(),
                operation: BuildOperation::NativeBinding,
                operands: Box::new([]),
            }),
            target,
            locator,
            selecting_machine: source_text::SourceSpan::default(),
        }
    }

    #[test]
    fn validate_native_exports_rejects_non_shared_library_and_target_mismatch() {
        let package = BuildDeclaration::Package(PackageDeclaration {
            name: ProjectName::parse("demo_pkg").expect("valid project name"),
        });
        let exports = vec![export_entry(
            ProductTarget::MacosArm64,
            ForeignExportCandidate::MachOSymbol {
                symbol: b"_demo".to_vec(),
                section: Vec::new(),
            },
        )];
        assert!(CheckedEntrySchema::check(Some(&package), &[], &[], &[], &exports).is_err());

        let shared = shared_library_declaration();
        assert!(CheckedEntrySchema::check(Some(&shared), &[], &[], &[], &exports).is_ok());
        let mismatched = vec![export_entry(
            ProductTarget::LinuxArm64,
            ForeignExportCandidate::MachOSymbol {
                symbol: b"_demo".to_vec(),
                section: Vec::new(),
            },
        )];
        assert!(validate_native_export_locators(&mismatched).is_err());
    }

    #[test]
    fn validate_native_exports_enforces_uniqueness_for_small_and_large_sets() {
        let distinct_targets = vec![
            export_entry(
                ProductTarget::MacosArm64,
                ForeignExportCandidate::MachOSymbol {
                    symbol: b"_demo".to_vec(),
                    section: Vec::new(),
                },
            ),
            export_entry(
                ProductTarget::MacosX86_64,
                ForeignExportCandidate::MachOSymbol {
                    symbol: b"_demo".to_vec(),
                    section: Vec::new(),
                },
            ),
        ];
        assert!(validate_native_export_locators(&distinct_targets).is_ok());

        let duplicate_ordinal = vec![
            export_entry(
                ProductTarget::WindowsX86_64,
                ForeignExportCandidate::PeByOrdinal {
                    ordinal: 7,
                    export: Vec::new(),
                    section: Vec::new(),
                },
            ),
            export_entry(
                ProductTarget::WindowsX86_64,
                ForeignExportCandidate::PeByOrdinal {
                    ordinal: 7,
                    export: b"named".to_vec(),
                    section: Vec::new(),
                },
            ),
        ];
        assert!(validate_native_export_locators(&duplicate_ordinal).is_err());

        let mut many_exports: Vec<_> = (0u16..10)
            .map(|ordinal| {
                export_entry(
                    ProductTarget::WindowsArm64,
                    ForeignExportCandidate::PeByOrdinal {
                        ordinal: ordinal + 1,
                        export: format!("fn_{ordinal}").into_bytes(),
                        section: Vec::new(),
                    },
                )
            })
            .collect();
        assert!(validate_native_export_locators(&many_exports).is_ok());

        many_exports.push(export_entry(
            ProductTarget::WindowsArm64,
            ForeignExportCandidate::PeByName {
                export: b"fn_4".to_vec(),
                section: Vec::new(),
            },
        ));
        assert!(validate_native_export_locators(&many_exports).is_err());

        let mut reversed_exports: Vec<_> = (0u16..10)
            .rev()
            .map(|ordinal| {
                export_entry(
                    ProductTarget::WindowsArm64,
                    ForeignExportCandidate::PeByOrdinal {
                        ordinal: ordinal + 1,
                        export: format!("fn_{ordinal}").into_bytes(),
                        section: Vec::new(),
                    },
                )
            })
            .collect();
        assert!(validate_native_export_locators(&reversed_exports).is_ok());

        reversed_exports.push(export_entry(
            ProductTarget::WindowsArm64,
            ForeignExportCandidate::PeByOrdinal {
                ordinal: 5,
                export: b"unique_name".to_vec(),
                section: Vec::new(),
            },
        ));
        assert!(validate_native_export_locators(&reversed_exports).is_err());
    }

    #[test]
    fn collect_accepted_build_bodies_filters_visibility_instantiation_and_package_scope() {
        use source_admission::{SourceOrigin, SourceResolutionStratum};
        use source_provenance::DependencyScope;
        use source_text::Span;
        use std::path::PathBuf;

        let owner = semantic_vocabulary::PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let other_owner = semantic_vocabulary::PackageKeyIdentity::from_digest([4; 32]).unwrap();
        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        let build_file = sources
            .add_checked_instance(
                PathBuf::from("pkg/build.omg"),
                "machine build() {}".to_owned(),
                PathBuf::from("pkg"),
                Some(owner),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .clone();
        let other_file = sources
            .add_checked_instance(
                PathBuf::from("other/build.omg"),
                "machine helper() {}".to_owned(),
                PathBuf::from("other"),
                Some(other_owner),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .clone();

        let decl = |file: &source_admission::SourceFile| {
            source_admission::RetainedDeclaration::from_source_occurrence(
                file.clone(),
                Span::new(8, 13),
                symbols::SymbolKind::Machine,
            )
        };
        let activation = decl(&build_file);
        let machine_id = |raw: u64| semantic_vocabulary::MachineId::new(raw).unwrap();
        let retained = super::collect_accepted_build_bodies(
            &activation,
            [
                (machine_id(1), true, true, false, decl(&build_file)),
                // Private machine excluded.
                (machine_id(2), false, true, false, decl(&build_file)),
                // Generic instantiation excluded.
                (machine_id(3), true, true, true, decl(&build_file)),
                // Foreign package excluded.
                (machine_id(4), true, true, false, decl(&other_file)),
            ],
        );
        assert_eq!(retained.len(), 1);
        assert_eq!(retained[0].1, machine_id(1));
    }
}
