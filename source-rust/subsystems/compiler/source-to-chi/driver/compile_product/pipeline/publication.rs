use super::super::dependency_reach::{
    SharedTargetDependencyReachInputs, close_and_check_target_dependency_reach,
    close_and_check_target_dependency_reach_shared,
};
use super::super::{
    Arc, CompletedProductSource, Diagnostic, DriverRefusalKind, LoweredExport, LoweredRequirement,
    ProductSourceInputs, SideTableAuthoredBehaviorExclusion, SideTableAuthoredRootGrant,
    SideTableBehaviorExclusionKind, SideTableCompiledProduct, SideTableProviderSelection,
    SideTableRootGrantSubject, materialize_target_native_bindings,
};

/// The checked facts that decide whether each target may use its dependencies.
/// Publication changes none of them, so the driver can decide beside it.
pub(in super::super) struct DependencyAdmissionInputs<'product> {
    pub summary: &'product crate::publication::AcceptedTerminalSummary,
    pub exports: &'product [LoweredExport],
    pub providers: &'product [SideTableProviderSelection],
    pub lowered_requirements: &'product [LoweredRequirement],
    pub reach_policy: &'product semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
    pub unsafe_services: &'product semantic_vocabulary::dependency_reach::UnsafeServices,
    pub targets: &'product [super::super::source_targets::SourceTarget],
    pub reusable_analyses:
        std::cell::Cell<Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>>,
}

impl DependencyAdmissionInputs<'_> {
    /// Validates dependency reach ceilings across `targets` (or the portable entry
    /// when `targets` is empty) against the source policy without retaining
    /// per-target `SettledTargetReach` closures or `ReusableModuleAnalyses`.
    pub(in super::super) fn admit(&self, targets: &[&str]) -> Result<(), Vec<Diagnostic>> {
        let _ = self.admit_with_options(targets, false)?;
        Ok(())
    }

    pub(in super::super) fn admit_with_reaches(
        &self,
        targets: &[&str],
    ) -> Result<Vec<super::super::SettledTargetReach>, Vec<Diagnostic>> {
        self.admit_with_options(targets, true)
    }

    pub(in super::super) fn admit_with_options(
        &self,
        targets: &[&str],
        retain_reaches: bool,
    ) -> Result<Vec<super::super::SettledTargetReach>, Vec<Diagnostic>> {
        let has_unsafe_services = self.unsafe_services.iter().any(|(_, atom)| atom.is_some());
        if self.reach_policy.edges.is_empty() && !has_unsafe_services {
            return Ok(Vec::new());
        }
        if targets.len() > 1 {
            let (admissions, reaches) = self.admit_targets_parallel(targets, retain_reaches);
            for (_, verdict) in admissions {
                verdict?;
            }
            if retain_reaches
                && let Some(analyses) = self.reusable_analyses.take()
                && let Some(last_reach) = reaches.last()
                && let Ok(mut slot) = last_reach.analyses.lock()
            {
                *slot = Some(analyses);
            }
            return Ok(reaches);
        }
        let module = self.summary.module();
        if let [target] = targets {
            return Ok(self
                .admit_single_target(module, target, retain_reaches, retain_reaches)?
                .into_iter()
                .collect());
        }
        let identity = self
            .summary
            .closure()
            .canonical_identity()
            .map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "provider closure lost its canonical identity: {error}"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ]
            })?;
        let provider_reach =
            psi_provider_selections::logical_reach::ProviderReach::with_identity_and_analyses(
                module,
                identity,
                self.reusable_analyses.take(),
            );
        let imported_calls = self.summary.dependency_calls();
        let source_reach = psi_provider_selections::dependency_reach::SourceReach {
            policy: self.reach_policy,
            unsafe_services: self.unsafe_services,
            imported_calls: &imported_calls,
        };
        if let Some(entry) = self.summary.entry() {
            let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                &provider_reach,
                semantic_vocabulary::TargetMachineCallable::Machine(entry),
                &[],
                None,
                source_reach,
                psi_provider_selections::dependency_reach::Findings::Admission,
            )?;
        }
        self.reusable_analyses
            .set(provider_reach.into_reusable_analyses());
        Ok(Vec::new())
    }

    /// Admits all `targets` concurrently over one shared pre-scanned
    /// `SharedDirectModuleCache` and one shared `ModuleAnalyses`, overlapping
    /// `canonical_identity()` with the parallel target admissions and keeping
    /// deterministic target order.
    pub(in super::super) fn admit_targets_parallel(
        &self,
        targets: &[&str],
        retain_reaches: bool,
    ) -> (
        Vec<(Box<str>, Result<(), Vec<Diagnostic>>)>,
        Vec<super::super::SettledTargetReach>,
    ) {
        let has_unsafe_services = self.unsafe_services.iter().any(|(_, atom)| atom.is_some());
        if self.reach_policy.edges.is_empty() && !has_unsafe_services {
            let admissions = targets
                .iter()
                .map(|&target| (Box::from(target), Ok(())))
                .collect();
            return (admissions, Vec::new());
        }
        let module = self.summary.module();
        let reusable = self.reusable_analyses.take();
        let mut req_by_owner: Vec<(
            symbol_resolved_trees::side_table::SymbolId,
            semantic_vocabulary::BoundaryMachineId,
        )> = self
            .lowered_requirements
            .iter()
            .filter_map(|row| {
                Some((
                    symbol_resolved_trees::side_table::SymbolId::new(row.requirement.owner_symbol)?,
                    row.boundary,
                ))
            })
            .collect();
        req_by_owner.sort_unstable_by_key(|&(owner, _)| owner);
        let imported_calls = if self.reach_policy.edges.is_empty() {
            Default::default()
        } else {
            self.summary.dependency_calls()
        };
        let placeholder_identity = terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: module.vocabulary_marker,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
        };

        let (identity_result, (target_outcomes, shared_analyses)) = worker_budget::join(
            || self.summary.closure().canonical_identity(),
            || {
                use worker_budget::prelude::*;
                let shared_direct_cache =
                    psi_provider_selections::SharedDirectModuleCache::new(module);
                let shared_analyses = reusable
                    .and_then(|bundle| {
                        terminal_semantics::module_analyses::ModuleAnalyses::from_reusable(
                            module,
                            bundle,
                            &[],
                        )
                        .ok()
                    })
                    .or_else(|| terminal_semantics::synchronous_calls::call_analyses(module).ok());
                let run_target = |target: &str| {
                    let numeric_support = self
                        .targets
                        .iter()
                        .find(|candidate| candidate.numeric_support.target == target)
                        .map(|candidate| &candidate.numeric_support);
                    let provider_reach =
                        psi_provider_selections::logical_reach::ProviderReach::with_shared(
                            module,
                            placeholder_identity,
                            shared_analyses.as_ref(),
                            shared_direct_cache.as_ref(),
                        );
                    close_and_check_target_dependency_reach_shared(
                        module,
                        &provider_reach,
                        target,
                        SharedTargetDependencyReachInputs {
                            exports: self.exports,
                            side_table_explicit_providers: self.providers,
                            req_by_owner: &req_by_owner,
                            numeric_support,
                            reach_policy: self.reach_policy,
                            unsafe_services: self.unsafe_services,
                            imported_calls: &imported_calls,
                            audit: false,
                        },
                    )
                };
                let outcomes = if targets.len() > 1 && worker_budget::current_workers() > 1 {
                    targets
                        .par_iter()
                        .map(|&target| (target, run_target(target)))
                        .collect::<Vec<_>>()
                } else {
                    targets
                        .iter()
                        .map(|&target| (target, run_target(target)))
                        .collect::<Vec<_>>()
                };
                (outcomes, shared_analyses)
            },
        );
        self.reusable_analyses.set(
            shared_analyses.map(terminal_semantics::module_analyses::ModuleAnalyses::into_reusable),
        );

        let identity = match identity_result {
            Ok(identity) => identity,
            Err(error) => {
                let diagnostic = vec![
                    Diagnostic::error(format!(
                        "provider closure lost its canonical identity: {error}"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ];
                let admissions = targets
                    .iter()
                    .map(|&target| (Box::from(target), Err(diagnostic.clone())))
                    .collect();
                return (admissions, Vec::new());
            }
        };

        let mut admissions = Vec::with_capacity(targets.len());
        let mut reaches = if retain_reaches {
            Vec::with_capacity(targets.len())
        } else {
            Vec::new()
        };
        for (target, outcome_result) in target_outcomes {
            match outcome_result {
                Ok(mut outcome) => {
                    if retain_reaches {
                        match outcome.closed.seal_for_module(module, identity) {
                            Ok(sealed) => {
                                outcome.closed = sealed;
                                reaches.push(super::super::SettledTargetReach {
                                    identity,
                                    target: Box::from(target),
                                    demand_roots: outcome.demand_roots.to_vec(),
                                    selected_requirements: outcome.selected_requirements.to_vec(),
                                    selected_covered_by_entries: outcome
                                        .selected_covered_by_entries,
                                    numeric_support: outcome.numeric_support,
                                    closed: outcome.closed,
                                    analyses: Default::default(),
                                });
                                admissions.push((Box::from(target), Ok(())));
                            }
                            Err(diagnostics) => {
                                admissions.push((Box::from(target), Err(diagnostics)));
                            }
                        }
                    } else {
                        admissions.push((Box::from(target), Ok(())));
                    }
                }
                Err(diagnostics) => {
                    admissions.push((Box::from(target), Err(diagnostics)));
                }
            }
        }
        (admissions, reaches)
    }

    pub(in super::super) fn admit_target(
        &self,
        target: &str,
        retain_reach: bool,
        retain_analyses: bool,
    ) -> Result<Option<super::super::SettledTargetReach>, Vec<Diagnostic>> {
        let has_unsafe_services = self.unsafe_services.iter().any(|(_, atom)| atom.is_some());
        if self.reach_policy.edges.is_empty() && !has_unsafe_services {
            return Ok(None);
        }
        self.admit_single_target(self.summary.module(), target, retain_reach, retain_analyses)
    }

    fn admit_single_target(
        &self,
        module: &terminal_psi::TerminalModule,
        target: &str,
        retain_reach: bool,
        retain_analyses: bool,
    ) -> Result<Option<super::super::SettledTargetReach>, Vec<Diagnostic>> {
        let numeric_support = self
            .targets
            .iter()
            .find(|candidate| candidate.numeric_support.target == target)
            .map(|candidate| &candidate.numeric_support);
        let mut carried_analyses = self.reusable_analyses.take();
        let summary = self.summary;
        let inputs = super::super::dependency_reach::TargetDependencyReachInputs {
            exports: self.exports,
            side_table_explicit_providers: self.providers,
            lowered_requirements: self.lowered_requirements,
            numeric_support,
            reach_policy: self.reach_policy,
            unsafe_services: self.unsafe_services,
            summary: self.summary,
            audit: false,
            reusable_analyses: &mut carried_analyses,
        };
        // Selection reads the module, never its fingerprint. This temporary
        // selection is private to admission and is sealed before retention.
        let (identity, result) = worker_budget::join(
            || summary.closure().canonical_identity(),
            || {
                close_and_check_target_dependency_reach(
                    module,
                    terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: module.vocabulary_marker,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
                    },
                    target,
                    inputs,
                )
            },
        );
        let identity = identity.map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        let mut outcome = match result {
            Ok(outcome) => outcome,
            Err(diagnostics) => {
                // Preserve reusable module analyses even on a target admission
                // failure so subsequent targets in the caller's loop do not
                // rebuild shared analyses from scratch.
                self.reusable_analyses.set(carried_analyses);
                return Err(diagnostics);
            }
        };
        if retain_reach {
            outcome.closed = outcome.closed.seal_for_module(module, identity)?;
            // Keep `ReusableModuleAnalyses` warm until native target lowering
            // consumes the realization target's settled reach.
            let retained_analyses = if retain_analyses {
                outcome.analyses
            } else {
                self.reusable_analyses.set(outcome.analyses);
                None
            };
            Ok(Some(super::super::SettledTargetReach {
                identity,
                target: Box::from(target),
                demand_roots: outcome.demand_roots.to_vec(),
                selected_requirements: outcome.selected_requirements.to_vec(),
                selected_covered_by_entries: outcome.selected_covered_by_entries,
                numeric_support: outcome.numeric_support,
                closed: outcome.closed,
                analyses: std::sync::Mutex::new(retained_analyses),
            }))
        } else {
            self.reusable_analyses.set(outcome.analyses);
            Ok(None)
        }
    }
}

impl SideTableCompiledProduct {
    /// Validates dependency reach ceilings across `targets` (or the portable entry
    /// when `targets` is empty) against the source policy. A verdict the driver
    /// already reached for this Product's own calling target is returned as is.
    pub fn admit_dependency_uses(
        &self,
        source: &crate::StageSource<'_>,
        targets: &[&str],
    ) -> Result<(), Vec<Diagnostic>> {
        if let [target] = targets
            && let Some((_, verdict)) = self
                .settled_admissions
                .iter()
                .find(|(settled, _)| settled.as_ref() == *target)
        {
            return verdict.clone();
        }
        DependencyAdmissionInputs {
            summary: &self.summary,
            exports: &self.exports,
            providers: &self.prepared.providers,
            lowered_requirements: &self.lowered_requirements,
            reach_policy: &self.reach_policy,
            unsafe_services: &self.unsafe_services,
            targets: source.product.targets,
            reusable_analyses: std::cell::Cell::new(None),
        }
        .admit(targets)
    }

    /// Validates dependency reach for `target` and retains the verified closure
    /// for linear handoff into `Native 00 demand` before `self` is wrapped in `Arc`.
    pub fn admit_and_settle_dependency_uses(
        &mut self,
        source: &crate::StageSource<'_>,
        target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        if let Some((_, verdict)) = self
            .settled_admissions
            .iter()
            .find(|(settled, _)| settled.as_ref() == target)
        {
            return verdict.clone();
        }
        let result = DependencyAdmissionInputs {
            summary: &self.summary,
            exports: &self.exports,
            providers: &self.prepared.providers,
            lowered_requirements: &self.lowered_requirements,
            reach_policy: &self.reach_policy,
            unsafe_services: &self.unsafe_services,
            targets: source.product.targets,
            reusable_analyses: std::cell::Cell::new(None),
        }
        .admit_with_reaches(&[target]);
        match result {
            Ok(reaches) => {
                self.settled_reaches.extend(reaches);
                self.settled_admissions.push((Box::from(target), Ok(())));
                Ok(())
            }
            Err(diagnostics) => {
                self.settled_admissions
                    .push((Box::from(target), Err(diagnostics.clone())));
                Err(diagnostics)
            }
        }
    }

    /// Retrieve the settled provider reach closure recorded for `target`, if any.
    pub fn settled_target_reach(&self, target: &str) -> Option<&super::super::SettledTargetReach> {
        self.settled_reaches
            .iter()
            .find(|reach| reach.target.as_ref() == target)
    }

    /// Returns `true` when any lowered machine in `self.psi` contains an
    /// `Unsafe` native-borrow operation that requires `SourceBuild` custody
    /// during native emission.
    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        contains_native_borrows(&self.psi)
    }

    /// Materializes this side-table Product's checked Build native bindings for
    /// `target`, anchored to the published module's canonical boundary identities.
    pub fn target_native_bindings(
        &self,
        target: &str,
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
        materialize_target_native_bindings(
            self.psi.semantic_module(),
            &self.native_supplies,
            target,
        )
    }
}

pub(in super::super) fn contains_native_borrows(psi: &crate::PublishedPsi) -> bool {
    let module = psi.semantic_module();
    module.machines.iter().any(|machine| {
        machine.operations().any(|operation| {
            !matches!(
                terminal_semantics::storage::native_borrows::required_authority(module, operation),
                Ok(None)
            )
        })
    })
}

pub(in super::super) fn publish_side_table_behavior_exclusion(
    exclusion: &SideTableAuthoredBehaviorExclusion,
) -> build_model::behavior_exclusions::PublishedBehaviorExclusion {
    let kind = match &exclusion.kind {
        SideTableBehaviorExclusionKind::CrashCause(cause) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::CrashCause(*cause)
        }
        SideTableBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::PhysicalAuthorityClass(
                *class,
            )
        }
        SideTableBehaviorExclusionKind::Service { display_name, .. } => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::Service(Box::from(
                display_name.as_ref(),
            ))
        }
    };
    build_model::behavior_exclusions::PublishedBehaviorExclusion {
        kind,
        source_span: exclusion.source_span,
    }
}

pub(in super::super) fn authored_root_grant_from_side_table<'a>(
    grant: &SideTableAuthoredRootGrant,
    selections: impl Iterator<Item = &'a super::super::SideTableProviderSelection>,
    sources: &crate::source_inputs::SourceMap,
) -> (
    symbols::root_grants::AuthoredRootGrant,
    Option<semantic_vocabulary::PackageKeyIdentity>,
) {
    // The Build capture and its returned Product may have distinct owners.
    // Use the same checked source correspondence that authenticated the
    // grant author. Only that Build can issue a grant for the returned root.
    let issuer = sources
        .get(grant.source_span.source_id)
        .and_then(|file| sources.rejoined_source_id(file))
        .and_then(|id| {
            sources.product_owner_at(source_text::SourceSpan::new(id, grant.source_span.span))
        });
    // A selected bundled conformance is instantiated in the Product, just
    // as in prepared provider selection. Never infer ownership for an
    // unnamed user file or for a foreign boundary requirement.
    let subject_package = sources
        .get(grant.declaration_span.source_id)
        .and_then(|file| {
            file.package_identity.or_else(|| {
                if file.origin.is_toolchain()
                    && matches!(grant.subject, SideTableRootGrantSubject::Provider { .. })
                {
                    issuer
                } else {
                    None
                }
            })
        });
    let mut selected_targets = Vec::new();
    let (selector, subject) = match &grant.subject {
        SideTableRootGrantSubject::Provider { symbol, path } => {
            // Match the same declaration and canonical application used by
            // package review. One unqualified row covers all targets.
            for selection in selections {
                if selection.provider.symbol != *symbol
                    || selection.provider.application != grant.application
                {
                    continue;
                }
                let Some(target) = selection.target else {
                    selected_targets.clear();
                    break;
                };
                selected_targets.push(std::sync::Arc::from(target.canonical_name()));
            }
            selected_targets.sort_unstable();
            selected_targets.dedup();
            (
                std::sync::Arc::from(path.as_ref()),
                symbols::root_grants::RootGrantSubject::Provider {
                    declaration: std::sync::Arc::from(grant.declaration_path.as_ref()),
                    application: grant.application.as_deref().map(std::sync::Arc::from),
                },
            )
        }
        SideTableRootGrantSubject::BoundaryRequirement { path, .. } => {
            let path = std::sync::Arc::from(path.as_ref());
            (
                std::sync::Arc::clone(&path),
                symbols::root_grants::RootGrantSubject::BoundaryRequirement {
                    declaration: std::sync::Arc::clone(&path),
                    callable: path,
                },
            )
        }
        SideTableRootGrantSubject::AcceptedMachine { symbol, path } => {
            let path = std::sync::Arc::from(path.as_ref());
            (
                std::sync::Arc::clone(&path),
                symbols::root_grants::RootGrantSubject::AcceptedMachine {
                    declaration: path,
                    machine: symbols::SymbolHandle::from_parts(symbol.raw(), 1),
                },
            )
        }
    };
    (
        symbols::root_grants::AuthoredRootGrant {
            selector,
            subject,
            subject_package,
            selecting_machine: symbols::SymbolHandle::from_parts(grant.selecting_machine.raw(), 1),
            source_span: grant.source_span,
            selected_targets,
        },
        issuer,
    )
}

impl CompletedProductSource {
    pub(crate) fn from_side_table_compiled(
        compiled: SideTableCompiledProduct,
        inputs: &ProductSourceInputs<'_>,
        review_package: bool,
    ) -> Self {
        let deployments: Vec<Box<str>> = if !inputs.calling_targets.is_empty() {
            inputs
                .calling_targets
                .iter()
                .copied()
                .map(Box::from)
                .collect()
        } else {
            inputs
                .targets
                .iter()
                .map(|target| Box::from(target.name))
                .collect()
        };
        let numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities> =
            inputs
                .targets
                .iter()
                .map(|target| target.numeric_support.clone())
                .collect();
        let requires_dependency_check = !inputs.reach_policy.edges.is_empty()
            || compiled
                .unsafe_services
                .iter()
                .any(|(_, atom)| atom.is_some());
        Self {
            lowered_requirements: compiled.lowered_requirements,
            native_supplies: compiled.native_supplies,
            runtime_declarations: compiled.runtime_declarations,
            exclusions: compiled.behavior_exclusions,
            deployments,
            numeric_supports,
            reach_policy: compiled.reach_policy,
            unsafe_services: compiled.unsafe_services,
            review_package,
            requires_dependency_check,
            explicit_providers: compiled.prepared.providers,
            exports: compiled.exports,
            settled_admissions: compiled.settled_admissions,
            wire_protocol_report: compiled.wire_protocol_report,
            summary: Arc::new(compiled.summary),
        }
    }

    /// Keeps native supplies for `target` owned by `package` or matching a
    /// boundary requirement declared in this Product.
    pub(crate) fn retain_package_review_bindings(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        self.native_supplies.retain(|row| {
            let selection = &row.supply.selection;
            selection.target.canonical_name() == target
                && (selection.supplier_package == package || !row.boundaries.is_empty())
        });
        Ok(())
    }

    /// Validates dependency reach policies across every selected deployment.
    pub(crate) fn admit_dependency_uses(&self) -> Result<(), Vec<Diagnostic>> {
        if !self.requires_dependency_check {
            return Ok(());
        }
        if !self.deployments.is_empty()
            && self.deployments.iter().all(|target| {
                self.settled_admissions
                    .iter()
                    .any(|(settled, _)| settled.as_ref() == target.as_ref())
            })
        {
            for target in &self.deployments {
                if let Some((_, verdict)) = self
                    .settled_admissions
                    .iter()
                    .find(|(settled, _)| settled.as_ref() == target.as_ref())
                {
                    verdict.clone()?;
                }
            }
            return Ok(());
        }
        if self.deployments.is_empty()
            && let Some((_, verdict)) = self
                .settled_admissions
                .iter()
                .find(|(settled, _)| settled.is_empty())
        {
            return verdict.clone();
        }
        let summary = &self.summary;
        let module = summary.module();
        let identity = summary.closure().canonical_identity().map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        if self.deployments.is_empty() {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity(
                    module, identity,
                );
            let imported_calls = summary.dependency_calls();
            let source_reach = psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
                imported_calls: &imported_calls,
            };
            if let Some(entry) = summary.entry() {
                let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(entry),
                    &[],
                    None,
                    source_reach,
                    psi_provider_selections::dependency_reach::Findings::Admission,
                )?;
            }
            return Ok(());
        }
        let mut reusable_analyses = None;
        for target in &self.deployments {
            let _ = self.prepare_provider_demand_for_module(
                module,
                identity,
                target,
                &mut reusable_analyses,
            )?;
        }
        Ok(())
    }

    /// Builds and seals deployment provider facts for `target` against this
    /// accepted side-table Product's published artifact.
    pub(crate) fn publish_target_providers(
        &self,
        artifact: &crate::PublishedPsi,
        target: &str,
    ) -> Result<checked_program_to_psi::PublishedTargetProviders, Vec<Diagnostic>> {
        let mut reusable_analyses = None;
        let demand = self.prepare_provider_demand_for_module(
            artifact.semantic_module(),
            artifact.view().identity(),
            target,
            &mut reusable_analyses,
        )?;
        self.summary
            .publish_target_providers(artifact, target, demand)
    }

    fn prepare_provider_demand_for_module(
        &self,
        module: &terminal_psi::TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        target: &str,
        reusable_analyses: &mut Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    ) -> Result<checked_program_to_psi::SourceProviderDemand, Vec<Diagnostic>> {
        if !self
            .deployments
            .iter()
            .any(|deployment| deployment.as_ref() == target)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let audit = self.review_package && !self.summary.is_invocation();
        let numeric_support = self
            .numeric_supports
            .iter()
            .find(|support| support.target == target);
        let super::super::dependency_reach::TargetDependencyReachOutcome {
            closed,
            admitted_paths,
            analyses,
            ..
        } = close_and_check_target_dependency_reach(
            module,
            identity,
            target,
            super::super::dependency_reach::TargetDependencyReachInputs {
                exports: &self.exports,
                side_table_explicit_providers: &self.explicit_providers,
                lowered_requirements: &self.lowered_requirements,
                numeric_support,
                reach_policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
                summary: &self.summary,
                audit,
                reusable_analyses,
            },
        )?;
        *reusable_analyses = analyses;
        let mut labels: Vec<(semantic_vocabulary::BoundaryMachineId, std::sync::Arc<str>)> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|header| {
                let label = std::sync::Arc::from(
                    module.identities.text(header.identity).unwrap_or_default(),
                );
                (header.id, label)
            })
            .collect();
        if labels.len() > 1 && !labels.is_sorted_by_key(|(boundary, _)| *boundary) {
            labels.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        let mut bindings = Vec::new();
        let mut applications = Vec::new();
        let mut unused_generic_imports = Vec::new();
        let mut emitted_boundaries: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            build_model::receipts::NativeBindingMaterialization,
        )> = Vec::new();
        for row in self
            .native_supplies
            .iter()
            .filter(|row| row.supply.selection.target.canonical_name() == target)
        {
            if row.boundaries.is_empty() {
                if audit {
                    unused_generic_imports.push(row.supply.materialization());
                }
                continue;
            }
            for &boundary in &row.boundaries {
                let label = module
                    .boundary_machine(boundary)
                    .and_then(|header| module.identities.text(header.identity))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing checked native requirement identity")
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?;
                let mut materialized = row.supply.materialization();
                materialized.requirement_identity = Box::from(label);
                if let Some((_, previous)) = emitted_boundaries
                    .iter()
                    .find(|(existing, _)| *existing == boundary)
                    && previous.target == materialized.target
                    && previous.locator == materialized.locator
                {
                    continue;
                }
                if closed.requirements().contains(&boundary) {
                    bindings.push(materialized.clone());
                }
                if audit {
                    applications.push((boundary, materialized.clone()));
                }
                emitted_boundaries.push((boundary, materialized));
            }
        }
        Ok(checked_program_to_psi::SourceProviderDemand::for_target(
            closed,
            labels,
            bindings,
            audit.then(|| admitted_paths.to_vec()),
            applications,
            unused_generic_imports,
        ))
    }
}

#[cfg(test)]
mod grant_publication_tests {
    use super::super::super::{SideTableProviderSelection, SideTableProviderSelectionIdentity};
    use super::*;
    use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
    use source_text::{SourceSpan, Span};
    use symbol_resolved_trees::side_table::SymbolId;
    use symbols::root_grants::RootGrantSubject;

    #[test]
    fn single_target_reach_and_sealed_psi_are_worker_independent() {
        use super::super::super::{DependencyAdmission, ProductEntry, compile_product};
        use semantic_vocabulary::PackageKeyIdentity;
        use semantic_vocabulary::dependency_reach::{DependencyServiceEdge, ExecutionReachPolicy};
        use std::fmt::Write;
        // A balanced call tree crosses the scan, graph and declaration thresholds.
        let mut source = String::from("machine choose(first: u64, second: u64) -> u64 { first }\n");
        for index in 1..512 {
            let body = if index >= 256 {
                format!("{index}u64")
            } else {
                format!("choose(node_{}(), node_{}())", index * 2, index * 2 + 1)
            };
            writeln!(source, "machine node_{index}() -> u64 {{ {body} }}").unwrap();
        }
        source.push_str("machine main() -> u64 { node_1() }");
        let compile = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let target = ProductTarget::LinuxX86_64;
                    let calling_targets = [target.canonical_name()];
                    let targets = [crate::driver::tests::standalone_target(target)];
                    let root = PackageKeyIdentity::from_digest([0x71; 32]).unwrap();
                    let mut stage = crate::driver::tests::standalone_stage(&source);
                    stage.product.subject = Some(root);
                    stage.product.targets = &targets;
                    stage.product.calling_targets = &calling_targets;
                    stage.product.realization_targets = &calling_targets;
                    stage.product.reach_policy = Arc::new(ExecutionReachPolicy {
                        root: Some(root),
                        edges: vec![DependencyServiceEdge {
                            requester: Some(PackageKeyIdentity::from_digest([0x72; 32]).unwrap()),
                            package: root,
                            alias: "product".into(),
                            max_reach: Default::default(),
                        }],
                        ..Default::default()
                    });
                    let product = compile_product(
                        &stage,
                        ProductEntry::Inspection("main"),
                        None,
                        &mut crate::CompileTimings::default(),
                        None,
                        &[],
                        DependencyAdmission::BesidePublication {
                            retain_reaches: true,
                        },
                    )
                    .unwrap();
                    assert!(product.summary.module().machines.len() >= 512);
                    assert_eq!(product.settled_admissions.len(), 1);
                    assert_eq!(product.settled_reaches.len(), 1);
                    let reach = &product.settled_reaches[0];
                    (
                        product.psi.to_bytes(),
                        product.settled_admissions,
                        reach.identity,
                        reach.demand_roots.clone(),
                        reach.selected_requirements.clone(),
                        reach.selected_covered_by_entries,
                        reach.closed.clone(),
                    )
                })
        };
        let serial = compile(1);
        assert!(serial.1[0].1.is_ok());
        let parallel = compile(4);
        assert!(serial.0 == parallel.0, "sealed Psi bytes differ");
        assert_eq!(serial, parallel);
    }

    #[test]
    fn grant_uses_the_selected_application_and_distinguishes_issuer_from_provider() {
        let mut sources = crate::source_inputs::SourceMap::default();
        let original = sources
            .add_checked_instance(
                "root/main.omg".into(),
                "machine entry() {}",
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let mut file = |name: &str, byte, scope| {
            let owner = semantic_vocabulary::PackageKeyIdentity::from_digest([byte; 32]).unwrap();
            let id = sources
                .add_checked_instance(
                    format!("{name}/main.omg").into(),
                    "machine entry() {}",
                    name.into(),
                    Some(owner),
                    source_admission::SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            (SourceSpan::new(id, Span::new(8, 13)), owner)
        };
        let (source_span, issuer) = file("root", 1, source_provenance::DependencyScope::Build);
        let (declaration_span, subject) =
            file("child", 2, source_provenance::DependencyScope::Product);
        let (_, product) = file("root", 3, source_provenance::DependencyScope::Product);
        let (foreign, dependency) = file("other", 4, source_provenance::DependencyScope::Build);
        let symbol = SymbolId::new(3).unwrap();
        let grant = SideTableAuthoredRootGrant {
            subject: SideTableRootGrantSubject::Provider {
                symbol,
                path: "|child|::Driver".into(),
            },
            declaration_span,
            declaration_path: "Driver".into(),
            application: Some("Driver<Word>".into()),
            source_span,
            selecting_machine: SymbolId::new(1).unwrap(),
        };
        let identity = |index, name: &str, application: &str| SideTableProviderSelectionIdentity {
            symbol: SymbolId::new(index).unwrap(),
            path: name.into(),
            application: Some(application.into()),
            application_graph: None,
        };
        let choice = |index, application: &str, target| SideTableProviderSelection {
            subject: identity(2, "Slot", "Slot<Word>"),
            provider: identity(index, "Driver", application),
            target,
            composition_mode: CompositionMode::Fused,
            source_span,
        };
        let linux = Some(ProductTarget::LinuxX86_64);
        let windows = Some(ProductTarget::WindowsX86_64);
        let mut rows = vec![
            choice(3, "Driver<Word>", windows),
            choice(4, "Driver<Word>", None),
            choice(3, "Driver<Other>", None),
            choice(3, "Driver<Word>", linux),
            choice(3, "Driver<Word>", windows),
        ];
        let (published, package) =
            authored_root_grant_from_side_table(&grant, rows.iter(), &sources);
        assert_eq!(package, Some(issuer));
        assert_eq!(published.subject_package, Some(subject));
        assert_eq!(published.selector.as_ref(), "|child|::Driver");
        assert_eq!(
            published.subject,
            RootGrantSubject::Provider {
                declaration: "Driver".into(),
                application: Some("Driver<Word>".into())
            }
        );
        let selected_targets: Vec<&str> = published
            .selected_targets
            .iter()
            .map(AsRef::as_ref)
            .collect();
        assert_eq!(selected_targets, ["linux_x86_64", "windows_x86_64"]);
        let mut captured = grant.clone();
        captured.source_span = SourceSpan::new(original, source_span.span);
        assert_eq!(
            authored_root_grant_from_side_table(&captured, rows.iter(), &sources).1,
            None
        );
        sources.retain_selected_sources(|file| file.source_id != original);
        sources
            .retain_source_rejoin(original, source_span.source_id)
            .unwrap();
        sources.retain_returned_product("root".into(), issuer, product);
        let (returned, owner) =
            authored_root_grant_from_side_table(&captured, rows.iter(), &sources);
        assert_eq!(owner, Some(product));
        assert_eq!(returned.subject_package, Some(subject));
        for (origin, expected) in [
            (source_admission::SourceOrigin::Toolchain, Some(product)),
            (source_admission::SourceOrigin::User, None),
        ] {
            let id = sources
                .add_checked_instance(
                    "library/driver.omg".into(),
                    "machine entry() {}",
                    "library".into(),
                    None,
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let mut local = captured.clone();
            local.declaration_span = SourceSpan::new(id, declaration_span.span);
            let (published, _) = authored_root_grant_from_side_table(&local, rows.iter(), &sources);
            assert_eq!(published.subject_package, expected);
        }
        let mut foreign_grant = grant.clone();
        foreign_grant.source_span = foreign;
        assert_eq!(
            authored_root_grant_from_side_table(&foreign_grant, rows.iter(), &sources).1,
            Some(dependency)
        );
        rows.push(choice(3, "Driver<Word>", None));
        assert!(
            authored_root_grant_from_side_table(&grant, rows.iter(), &sources)
                .0
                .selected_targets
                .is_empty()
        );
    }
}
