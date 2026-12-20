use super::dependency_reach::close_and_check_target_dependency_reach;
#[cfg(test)]
use super::judge_lowered_source;
use super::provider_binding::{
    collect_supplied_provider_declarations, side_table_provider_to_selection,
};
use super::{
    Arc, CompletedProductSource, Diagnostic, DriverRefusalKind, ProductSourceInputs,
    SideTableAuthoredBehaviorExclusion, SideTableAuthoredRootGrant, SideTableBehaviorExclusionKind,
    SideTableCompiledProduct, SideTableRootGrantSubject, materialize_target_native_bindings,
};

impl SideTableCompiledProduct {
    /// External providers and cross-package unsafe calls need deployment admission.
    pub fn ready_for_portable_source(&self, source: &crate::StageSource<'_>) -> bool {
        portable_source(&self.psi, &self.unsafe_services, source)
            && self.admit_dependency_uses(source, &[]).is_ok()
    }

    /// Validates dependency reach ceilings across `targets` (or the portable entry
    /// when `targets` is empty) so side-table fast paths cannot bypass `max_reach`.
    pub fn admit_dependency_uses(
        &self,
        source: &crate::StageSource<'_>,
        targets: &[&str],
    ) -> Result<(), Vec<Diagnostic>> {
        let has_unsafe_services = self.unsafe_services.iter().any(|(_, atom)| atom.is_some());
        if self.reach_policy.edges.is_empty() && !has_unsafe_services {
            return Ok(());
        }
        let module = self.summary.module();
        let identity = terminal_codec::terminal_psi_identity(module).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        if targets.is_empty() {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity(
                    module, identity,
                );
            let imported_calls = self.summary.dependency_calls();
            let source_reach = psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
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
            return Ok(());
        }
        let numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities> =
            source
                .product
                .targets
                .iter()
                .map(|target| target.numeric_support.clone())
                .collect();
        for &target in targets {
            let _ = close_and_check_target_dependency_reach(
                module,
                identity,
                target,
                &self.exports,
                &self.prepared.providers,
                &self.lowered_requirements,
                &numeric_supports,
                &self.reach_policy,
                &self.unsafe_services,
                Some(&self.summary),
                false,
            )?;
        }
        Ok(())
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

    /// Emits this compiled Product's canonical Stage 07 Section 6 interface bundle
    /// (`PSISUM\0\0` + 64-byte-aligned `PSIALN\0\0` + `abi_hash` + `content_sha256`)
    /// directly from the sealed portable Psi module without re-reading source text.
    pub fn emit_section6_interface_bundle(
        &self,
    ) -> Result<
        checked_program_to_psi::Section6InterfaceBundle,
        terminal_codec::InterfaceSummaryError,
    > {
        checked_program_to_psi::Section6InterfaceBundle::from_terminal_module(
            self.psi.semantic_module(),
        )
    }

    /// Emits and persists this compiled Product's verified Section 6 interface summary
    /// into the in-process and disk-backed [`crate::driver::interface_summary_store`].
    pub fn store_section6_interface_summary(
        &self,
        package_name: &str,
        upstream_sources: &[crate::UpstreamSourceUnit<'_>],
    ) -> Result<Arc<crate::RetainedUpstreamInterface>, crate::InterfaceStoreMissReason> {
        let bundle = self
            .emit_section6_interface_bundle()
            .map_err(crate::InterfaceStoreMissReason::SummaryVerificationFailed)?;
        crate::store_retained_upstream_interface(package_name, upstream_sources, &bundle)
    }
}

pub(super) fn portable_source(
    psi: &crate::PublishedPsi,
    unsafe_services: &semantic_vocabulary::dependency_reach::UnsafeServices,
    source: &crate::StageSource<'_>,
) -> bool {
    psi.semantic_module()
        .interfaces
        .external_providers
        .is_empty()
        && (source.product.reach_policy.edges.is_empty()
            || unsafe_services.iter().all(|(_, atom)| atom.is_none()))
}
pub(super) fn contains_native_borrows(psi: &crate::PublishedPsi) -> bool {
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

pub(super) fn publish_side_table_behavior_exclusion(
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
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::Service(
                display_name.clone(),
            )
        }
    };
    build_model::behavior_exclusions::PublishedBehaviorExclusion {
        kind,
        source_span: exclusion.source_span,
    }
}

pub(super) fn authored_root_grant_from_side_table(
    grant: &SideTableAuthoredRootGrant,
    sources: &crate::source_inputs::SourceMap,
) -> (
    symbols::root_grants::AuthoredRootGrant,
    Option<semantic_vocabulary::PackageKeyIdentity>,
) {
    let package = sources
        .get(grant.source_span.source_id)
        .and_then(|file| file.package_identity);
    let (selector, subject) = match &grant.subject {
        SideTableRootGrantSubject::Provider { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::Provider {
                declaration: path.clone(),
                application: None,
            },
        ),
        SideTableRootGrantSubject::BoundaryRequirement { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::BoundaryRequirement {
                declaration: path.clone(),
                callable: path.clone(),
            },
        ),
        SideTableRootGrantSubject::AcceptedMachine { symbol, path } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::AcceptedMachine {
                declaration: path.clone(),
                machine: symbols::SymbolHandle::from_parts(symbol.raw(), 1),
            },
        ),
    };
    (
        symbols::root_grants::AuthoredRootGrant {
            selector,
            subject,
            subject_package: package,
            selecting_machine: symbols::SymbolHandle::from_parts(grant.selecting_machine.raw(), 1),
            source_span: grant.source_span,
            selected_targets: Vec::new(),
        },
        package,
    )
}

impl CompletedProductSource {
    pub(crate) fn from_side_table(
        advisories: lowered_program_to_checked_program::AcceptedAdvisories,
        stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        #[cfg(not(test))]
        let _ = (advisories, stats);
        Self {
            grants: Vec::new(),
            declarations:
                crate::compile_product::declarations::AdmittedProductDeclarations::default(),
            #[cfg(test)]
            terminal_publication: Arc::new(
                judge_lowered_source::SourcePublication::from_side_table(advisories, stats),
            ),
            explicit_providers: Vec::new(),
            lowered_requirements: Vec::new(),
            native_supplies: Vec::new(),
            supplied_providers: Vec::new(),
            runtime_declarations: crate::RuntimePermissionDeclarations::from_parts(&[], Vec::new()),
            exclusions: Vec::new(),
            deployments: Vec::new(),
            numeric_supports: Vec::new(),
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            unsafe_services: Default::default(),
            review_package: false,
            requires_dependency_check: false,
            side_table_explicit_providers: Vec::new(),
            exports: Vec::new(),
            summary: None,
        }
    }

    pub(crate) fn from_side_table_compiled(
        compiled: SideTableCompiledProduct,
        sources: &crate::source_inputs::SourceMap,
        inputs: &ProductSourceInputs<'_>,
        review_package: bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let grants: Vec<symbols::root_grants::AuthoredRootGrant> = compiled
            .prepared
            .policy
            .grants
            .iter()
            .map(|grant| authored_root_grant_from_side_table(grant, sources).0)
            .collect();
        let declarations = crate::compile_product::declarations::AdmittedProductDeclarations {
            service_audits: compiled
                .prepared
                .policy
                .declarations
                .service_audits
                .iter()
                .map(|symbol| symbols::SymbolHandle::from_parts(symbol.raw(), 1))
                .collect(),
        };
        let explicit_providers: Vec<provider_choice_inputs::ProviderSelection> = compiled
            .prepared
            .providers
            .iter()
            .filter_map(|selection| {
                side_table_provider_to_selection(
                    selection,
                    inputs.policy.activation,
                    inputs.subject,
                )
            })
            .collect();
        let native_supplies = compiled.native_supplies;
        let supplied_providers = collect_supplied_provider_declarations(
            &compiled.prepared.providers,
            &compiled.prepared.default_providers,
        );
        let deployments: Vec<String> = if !inputs.calling_targets.is_empty() {
            inputs
                .calling_targets
                .iter()
                .copied()
                .map(str::to_owned)
                .collect()
        } else {
            inputs
                .targets
                .iter()
                .map(|target| target.name.to_owned())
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
        Ok(Self {
            grants,
            declarations,
            #[cfg(test)]
            terminal_publication: Arc::new(compiled.publication),
            explicit_providers,
            lowered_requirements: compiled.lowered_requirements,
            native_supplies,
            supplied_providers,
            runtime_declarations: compiled.runtime_declarations,
            exclusions: compiled.behavior_exclusions,
            deployments,
            numeric_supports,
            reach_policy: compiled.reach_policy,
            unsafe_services: compiled.unsafe_services,
            review_package,
            requires_dependency_check,
            side_table_explicit_providers: compiled.prepared.providers,
            exports: compiled.exports,
            summary: Some(Arc::new(compiled.summary)),
        })
    }

    #[cfg(test)]
    pub fn terminal_publication(&self) -> &Arc<judge_lowered_source::SourcePublication> {
        &self.terminal_publication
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
        let Some(summary) = self.summary.as_ref() else {
            return Ok(());
        };
        let module = summary.module();
        let identity = terminal_codec::terminal_psi_identity(module).map_err(|error| {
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
        for target in &self.deployments {
            let _ = self.prepare_provider_demand_for_module(module, identity, target)?;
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
        let demand = self.prepare_provider_demand_for_module(
            artifact.semantic_module(),
            artifact.view().identity(),
            target,
        )?;
        let summary = self.summary.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]
        })?;
        summary.publish_target_providers(artifact, target, demand)
    }

    fn prepare_provider_demand_for_module(
        &self,
        module: &terminal_psi::TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        target: &str,
    ) -> Result<checked_program_to_psi::SourceProviderDemand, Vec<Diagnostic>> {
        if !self
            .deployments
            .iter()
            .any(|deployment| deployment == target)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let audit = self.review_package
            && self
                .summary
                .as_ref()
                .is_none_or(|summary| !summary.is_invocation());
        let (closed, admitted_paths) = close_and_check_target_dependency_reach(
            module,
            identity,
            target,
            &self.exports,
            &self.side_table_explicit_providers,
            &self.lowered_requirements,
            &self.numeric_supports,
            &self.reach_policy,
            &self.unsafe_services,
            self.summary.as_deref(),
            audit,
        )?;
        let mut labels: Vec<(semantic_vocabulary::BoundaryMachineId, String)> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|header| {
                let label = module
                    .identities
                    .text(header.identity)
                    .unwrap_or_default()
                    .to_owned();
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
                materialized.requirement_identity = label.to_owned();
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
            audit.then_some(admitted_paths),
            applications,
            unused_generic_imports,
        ))
    }
}
