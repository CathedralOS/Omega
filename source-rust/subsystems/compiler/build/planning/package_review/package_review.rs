//! Collect the package findings established by one complete Product judgment and its selected target.
mod authority_review;
mod declaration_review;
mod input;
#[cfg(feature = "legacy-typed-trees")]
mod policy;
mod preparations;
mod provider_review;

#[cfg(feature = "legacy-typed-trees")]
use authority_review::{authority, hosted_services, terminal_permissions};
#[cfg(feature = "legacy-typed-trees")]
use declaration_review::{callables, contracts, numeric, representations, telescope};
use declaration_review::{carried_types, declarations, services};
use provider_review::providers;
#[cfg(feature = "legacy-typed-trees")]
use provider_review::{
    calling, native_bindings, provider_grants, provider_rows, semantic_bindings,
};

pub use authority_review::native_execution::{
    ReviewedNativeExecution, ReviewedNativeExecutionOperation,
};
pub use authority_review::unsafe_authority::{
    ReviewedUnsafeAdmission, ReviewedUnsafeAuthority, ReviewedUnsafeDependency,
    ReviewedUnsafeOrigin, ReviewedUnsafePath, ReviewedUnsafeUse,
};

pub use declaration_review::services::ReviewedServiceDeclaration as SourceFreeServiceDeclaration;
pub use preparations::ReviewedPreparation;

use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use package_compilation::BuildSourceCustody;
use package_compilation::{
    CheckedSourceCustody, IndependentComponentDescription, RestrictedBuildRequest,
};
use review_evidence::record::{PackagePolicyBaseline, SemanticBindingReviewCandidate};
use target::TargetProfile;

#[non_exhaustive]
pub struct CheckedPackagePolicy {
    pub sources: CheckedSourceCustody,
    pub source_completion_accounting:
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
    pub selected_build_machine_identity: String,
    pub preparations: Vec<ReviewedPreparation>,
    pub unsafe_authority: ReviewedUnsafeAuthority,
    pub native_execution: ReviewedNativeExecution,
    pub restricted_build_requests: Vec<RestrictedBuildRequest>,
    pub policy: PackagePolicyBaseline,
    pub semantic_binding_candidates: Vec<SemanticBindingReviewCandidate>,
    pub component_description: Option<IndependentComponentDescription>,
}

impl crate::PlannedProduct {
    /// A single host Build can serve multiple deployments. Retain the request
    /// under the deployment being reviewed while preserving the host that ran it.
    pub fn reviewed_build_requests(
        &self,
        target: TargetProfile,
    ) -> Result<Vec<RestrictedBuildRequest>, Vec<Diagnostic>> {
        self.evaluated()
            .restricted_build_requests
            .iter()
            .map(|request| {
                if request
                    .selected_target_profile()
                    .is_some_and(|selected| selected != target)
                {
                    return Err(declarations::unavailable(
                        "a restricted Build request for a different deployment",
                    ));
                }
                Ok(request.clone().for_target(Some(target)))
            })
            .collect()
    }
}

/// Source-checked package judgment (and its provider review) retained across the
/// discovery and bound passes of one candidate review so the bound pass re-runs
/// only the stages whose inputs actually changed when semantic bindings arrive.
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub struct RetainedPackageSourceReview {
    source: compiler::CheckedPackageSource,
    providers: compiler::ReviewedPackageProviders,
    accounting: source_compiler::compile_time_invocations::SourceCompletionAccounting,
}

impl crate::ProductStage<'_> {
    #[cfg(feature = "legacy-typed-trees")]
    pub fn review_policy(
        &self,
        profile: TargetProfile,
    ) -> Result<CheckedPackagePolicy, crate::build_evaluation_result::CompileFailure> {
        let mut accounting = Default::default();
        self.collect_policy(profile, &mut accounting)
            .map_err(|mut diagnostics| {
                self.product.attribute_diagnostics(&mut diagnostics);
                crate::build_evaluation_result::CompileFailure::source_completion(
                    diagnostics,
                    accounting,
                )
            })
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn review_policy_retaining_source(
        &self,
        profile: TargetProfile,
    ) -> Result<
        (CheckedPackagePolicy, RetainedPackageSourceReview),
        crate::build_evaluation_result::CompileFailure,
    > {
        let mut accounting = Default::default();
        self.collect_policy_retaining_source(profile, &mut accounting)
            .map_err(|mut diagnostics| {
                self.product.attribute_diagnostics(&mut diagnostics);
                crate::build_evaluation_result::CompileFailure::source_completion(
                    diagnostics,
                    accounting,
                )
            })
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn review_policy_from_source(
        &self,
        profile: TargetProfile,
        retained: RetainedPackageSourceReview,
        reuse_providers: bool,
    ) -> Result<CheckedPackagePolicy, crate::build_evaluation_result::CompileFailure> {
        let RetainedPackageSourceReview {
            source,
            providers,
            mut accounting,
        } = retained;
        let result = if reuse_providers {
            self.collect_policy_from_retained_providers(profile, source, providers, &mut accounting)
        } else {
            drop(providers);
            self.collect_policy_from_owned_source(profile, source, &mut accounting)
        };
        result.map_err(|mut diagnostics| {
            self.product.attribute_diagnostics(&mut diagnostics);
            crate::build_evaluation_result::CompileFailure::source_completion(
                diagnostics,
                accounting,
            )
        })
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn collect_policy(
        &self,
        profile: TargetProfile,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let inputs = self.review_package_inputs()?;
        let checked = compiler::review_package_source(self.source(), profile, inputs, accounting)?;
        self.collect_policy_from_owned_source(profile, checked, accounting)
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn collect_policy_retaining_source(
        &self,
        profile: TargetProfile,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<(CheckedPackagePolicy, RetainedPackageSourceReview), Vec<Diagnostic>> {
        let inputs = self.review_package_inputs()?;
        let checked = compiler::review_package_source(self.source(), profile, inputs, accounting)?;
        let reviewed = compiler::review_package_providers(
            &checked,
            self.native_target(profile, Vec::new())?,
            inputs,
        )?;
        let retained_accounting = accounting.clone();
        let policy = self.project_checked_policy(
            profile,
            inputs,
            checked.declarations(),
            &reviewed.providers,
            reviewed.component.clone(),
            reviewed.component_assumptions.clone(),
            accounting,
        )?;
        Ok((
            policy,
            RetainedPackageSourceReview {
                source: checked,
                providers: reviewed,
                accounting: retained_accounting,
            },
        ))
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn collect_policy_from_retained_providers(
        &self,
        profile: TargetProfile,
        checked: compiler::CheckedPackageSource,
        reviewed: compiler::ReviewedPackageProviders,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let inputs = self.review_package_inputs()?;
        self.project_checked_policy(
            profile,
            inputs,
            checked.declarations(),
            &reviewed.providers,
            reviewed.component,
            reviewed.component_assumptions,
            accounting,
        )
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn collect_policy_from_owned_source(
        &self,
        profile: TargetProfile,
        checked: compiler::CheckedPackageSource,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let inputs = self.review_package_inputs()?;
        let compiler::ReviewedPackage {
            declarations,
            providers: selected,
            component,
            component_assumptions,
        } = compiler::review_checked_package(
            checked,
            self.native_target(profile, Vec::new())?,
            inputs,
        )?;
        self.project_checked_policy(
            profile,
            inputs,
            &declarations,
            &selected,
            component,
            component_assumptions,
            accounting,
        )
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn review_package_inputs(
        &self,
    ) -> Result<&package_compilation::PackageCompilationInputs, Vec<Diagnostic>> {
        self.product.package_inputs().ok_or_else(|| {
            vec![
                Diagnostic::error("package review requires the acquired package graph")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg(feature = "legacy-typed-trees")]
    fn project_checked_policy(
        &self,
        profile: TargetProfile,
        inputs: &package_compilation::PackageCompilationInputs,
        declarations: &source_compiler::CheckedPackageDeclarations,
        selected: &compiler::SelectedProviderResult,
        component: Option<IndependentComponentDescription>,
        component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let product = self.product;
        let accepted = declarations.accepted()?;
        let source = product.source();
        let evaluation = product.evaluated();
        let sources = BuildSourceCustody {
            source_file_count: source.parsed.files.selected_files().count(),
            build_execution_profile: Some(product.build_profile()),
            generated_source_custody: source.generated_source_custody.clone(),
            base_source_consumption_commitment: evaluation.base_source_consumption_commitment,
        }
        .seal(accepted.source(), Some(inputs))?;
        let input = input::PolicySource::checked(declarations, &sources, product, inputs, profile)?;
        let package = inputs.root();
        let services = services::identities(
            input.typed(),
            input.accepted().module(),
            input.sources().exact_toolchain_sources(),
            source_provenance::DependencyScope::Product,
        )?;
        let unsafe_authority = input.unsafe_authority(inputs, selected)?;
        let native_execution = input.native_execution(inputs, selected)?;
        let mut accounted_services = unsafe_authority.services;
        accounted_services.extend(native_execution.services);
        accounted_services.extend(entry_contract_services(
            input.typed(),
            self.source().product.targets,
            &services,
        ));
        accounted_services.sort_unstable();
        accounted_services.dedup();
        let policy = policy::project(
            &services,
            &input,
            selected,
            profile,
            package,
            component_assumptions,
            &accounted_services,
        )?;
        let semantic_binding_candidates =
            semantic_bindings::candidates(&services, &input, selected, &policy, profile)?;
        let selected_build_machine_identity = evaluation
            .configuration
            .selected_machine_identity(input.typed())?
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("package review lacks the exact selected Build machine")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                ]
            })?;
        Ok(CheckedPackagePolicy {
            unsafe_authority: unsafe_authority.report,
            native_execution: native_execution.report,
            preparations: product.reviewed_preparations()?,
            restricted_build_requests: input.restricted_build_requests,
            sources,
            policy,
            source_completion_accounting: std::mem::take(accounting),
            selected_build_machine_identity,
            semantic_binding_candidates,
            component_description: component,
        })
    }
}

/// Match entry-contract boundary schemas against source-free
/// `(service_id, source_file, declaration_path)` entries without `TypedTrees`.
pub(super) fn entry_contract_services_from_entries<'a>(
    targets: &[source_compiler::compile_product::source_targets::SourceTarget],
    entries: impl IntoIterator<
        Item = (
            semantic_vocabulary::ServiceId,
            &'a source_admission::SourceFile,
            &'a str,
        ),
    >,
) -> Vec<semantic_vocabulary::ServiceId> {
    if !targets.iter().any(|target| target.entry_contract.is_some()) {
        return Vec::new();
    }
    let mut matched = Vec::new();
    for (service_id, file, declaration_path) in entries {
        let Ok(relative_path) = file.path.strip_prefix(&file.package_root) else {
            continue;
        };
        let is_entry_schema = targets.iter().any(|target| {
            let Some(contract) = &target.entry_contract else {
                return false;
            };
            file.package_identity == contract.package_owner
                && file.package_root == contract.installed_root
                && relative_path == std::path::Path::new(contract.relative_source)
                && target.owns_boundary_schema(declaration_path)
        });
        if is_entry_schema {
            matched.push(service_id);
        }
    }
    matched
}

/// Entry-contract boundary schemas for all targets checked in this product
/// (including inactive targets bound by multi-target Build rows) appear in
/// `module.interfaces.services` without being owned by the root package or
/// cited by its callable reach rows. Account for them by exact source file and
/// boundary schema path.
#[cfg(feature = "legacy-typed-trees")]
fn entry_contract_services(
    typed: &source_compiler::representations::source_state::TypedTrees,
    targets: &[source_compiler::compile_product::source_targets::SourceTarget],
    services: &[services::ReviewedService],
) -> Vec<semantic_vocabulary::ServiceId> {
    if !targets.iter().any(|target| target.entry_contract.is_some())
        || typed.symbols.source_map().is_none()
    {
        return Vec::new();
    }
    let rows: Vec<_> = services
        .iter()
        .filter_map(|reviewed| {
            let file = typed
                .symbols
                .symbol_source_span(reviewed.owner)
                .and_then(|span| typed.symbols.source_file(span))?;
            let declaration = typed.trait_definition_by_symbol(reviewed.owner)?;
            Some((reviewed.id, file, typed.trait_declaration_path(declaration)))
        })
        .collect();
    entry_contract_services_from_entries(
        targets,
        rows.iter()
            .map(|(service_id, file, path)| (*service_id, *file, path.as_str())),
    )
}

/// Source-free inputs for [`review_package_from_accepted_summary`], consuming
/// Stage 07's [`source_compiler::publication::AcceptedTerminalSummary`] and
/// source-free metadata without legacy `TypedTrees`.
#[allow(dead_code)]
pub struct SourceFreePackageReviewInputs<'a> {
    pub summary: &'a source_compiler::publication::AcceptedTerminalSummary,
    pub owner_token: [u8; 32],
    pub sources: &'a CheckedSourceCustody,
    pub service_declarations: &'a [SourceFreeServiceDeclaration],
    pub targets: &'a [source_compiler::compile_product::source_targets::SourceTarget],
    pub entry_contract_entries: &'a [(
        semantic_vocabulary::ServiceId,
        &'a source_admission::SourceFile,
        &'a str,
    )],
    pub load_identities: &'a [String],
    pub foreign_identities: &'a [String],
    pub executed_build_entry: Option<&'a crate::build_evaluation_result::ExecutedBuildEntry>,
    pub build_machine_candidates: &'a [(source_admission::SourceFile, source_text::Span, u64)],
}

/// Source-free package review findings derived from [`AcceptedTerminalSummary`]
/// without touching legacy `TypedTrees`.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFreePackageReviewReport {
    pub package: semantic_vocabulary::PackageKeyIdentity,
    pub surface_service_names: Vec<(semantic_vocabulary::ServiceId, String)>,
    pub unsafe_services: Vec<semantic_vocabulary::ServiceId>,
    pub load_services: Vec<semantic_vocabulary::ServiceId>,
    pub foreign_services: Vec<semantic_vocabulary::ServiceId>,
    pub entry_contract_services: Vec<semantic_vocabulary::ServiceId>,
    pub accounted_services: Vec<semantic_vocabulary::ServiceId>,
    pub selected_build_machine_identity: Option<String>,
}

/// End-to-end zero-`TypedTrees` package review over Stage 07's
/// [`source_compiler::publication::AcceptedTerminalSummary`] and source-free
/// [`CheckedSourceCustody`].
#[allow(dead_code)]
pub fn review_package_from_accepted_summary(
    inputs: SourceFreePackageReviewInputs<'_>,
) -> Result<SourceFreePackageReviewReport, Vec<Diagnostic>> {
    inputs
        .sources
        .require_source_free_owner(inputs.owner_token)
        .map_err(|diagnostic| vec![diagnostic])?;
    let Some(package) = inputs.sources.package_identity() else {
        return Err(vec![
            Diagnostic::error("package review requires a complete checked package")
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
        ]);
    };
    if inputs.summary.is_invocation() {
        return Err(vec![
            Diagnostic::error("package review requires a complete checked package")
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
        ]);
    }
    let module = inputs.summary.module();
    let reviewed_services =
        services::identities_from_declarations(inputs.service_declarations, module)?;
    let surface_service_names = reviewed_services
        .iter()
        .map(|reviewed| {
            (
                reviewed.id,
                providers::surface_service_name_from_reviewed(reviewed).to_owned(),
            )
        })
        .collect();
    let unsafe_services: Vec<semantic_vocabulary::ServiceId> = inputs
        .summary
        .unsafe_services()?
        .iter()
        .filter_map(|(service_id, atom)| atom.map(|_| service_id))
        .collect();
    let (load_services, foreign_services) =
        authority_review::native_execution::classify_native_execution_services(
            module,
            inputs.load_identities,
            inputs.foreign_identities,
        );
    let entry_contract_services = entry_contract_services_from_entries(
        inputs.targets,
        inputs.entry_contract_entries.iter().copied(),
    );
    let mut accounted_services = Vec::with_capacity(
        unsafe_services.len()
            + load_services.len()
            + foreign_services.len()
            + entry_contract_services.len(),
    );
    accounted_services.extend(unsafe_services.iter().copied());
    accounted_services.extend(load_services.iter().copied());
    accounted_services.extend(foreign_services.iter().copied());
    accounted_services.extend(entry_contract_services.iter().copied());
    accounted_services.sort_unstable();
    accounted_services.dedup();
    let selected_build_machine_identity = inputs
        .executed_build_entry
        .map(|entry| {
            let source_map = inputs.summary.source_map();
            let _matched = entry.rejoin_from_entries(
                inputs.build_machine_candidates.iter().cloned(),
                |source_id| source_map.is_none_or(|map| map.source_is_selected(source_id)),
            )?;
            Ok::<_, Vec<Diagnostic>>(entry.callable_identity.clone())
        })
        .transpose()?;
    Ok(SourceFreePackageReviewReport {
        package,
        surface_service_names,
        unsafe_services,
        load_services,
        foreign_services,
        entry_contract_services,
        accounted_services,
        selected_build_machine_identity,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use package_compilation::build_declarations::BuildDeclarationKind;
    use package_compilation::{PackageCompilationInputs, PackageSourceBinding};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use source_text::Span;
    use std::path::PathBuf;
    use std::sync::Arc;

    #[test]
    fn review_package_from_accepted_summary_runs_end_to_end_and_fails_closed_without_typed_trees() {
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let owner_token = [13u8; 32];
        let pkg_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let build_text = "machine build() -> u64 { 0u64 }\n";
        let product_text = "public machine main() -> u64 { 42u64 }\n";

        let mut source_map = source_compiler::representations::source_inputs::SourceMap::default();
        let build_file = source_map
            .add_checked_instance(
                pkg_root.join("build.omg"),
                build_text.to_owned(),
                pkg_root.clone(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .clone();
        let product_file = source_map
            .add_checked_instance(
                pkg_root.join("main.omg"),
                product_text.to_owned(),
                pkg_root.clone(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .clone();
        let source_map = Arc::new(source_map);

        // Compile real Omega source end-to-end through Stages 00 -> 06 via side tables (zero TypedTrees).
        let parsed = source_compiler::ParsedStageSources::parse(
            Arc::clone(&source_map),
            vec![product_file.source_id],
            Vec::new(),
        )
        .unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut resolution =
            source_compiler::test_support::resolution::ResolutionRequest::new(syntax);
        resolution.sources = Some(Arc::clone(&source_map));
        let request = source_compiler::SideTablePipelineRequest {
            resolution,
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            entry_specialization: None,
            entry_machine_name: Some("main".to_owned()),
            optimization: Default::default(),
            proof_policy: Default::default(),
        };
        let checked = source_compiler::check_syntax_via_side_tables(request)
            .expect("side-table Stage 02 -> 06 check succeeds");
        let portable_summary =
            source_compiler::publication::AcceptedTerminalSummary::from_checked_program(
                Arc::clone(checked.checked.program()),
                terminal_codec::TerminalPublication::Portable,
            )
            .with_source_map(Arc::clone(&source_map));

        let custody = BuildSourceCustody {
            source_file_count: 2,
            build_execution_profile: None,
            generated_source_custody: Vec::new(),
            base_source_consumption_commitment: None,
        }
        .seal_source_free(source_map.files(), Vec::new(), owner_token, None)
        .unwrap();

        // Missing package identity fails closed.
        let unowned_err = review_package_from_accepted_summary(SourceFreePackageReviewInputs {
            summary: &portable_summary,
            owner_token,
            sources: &custody,
            service_declarations: &[],
            targets: &[],
            entry_contract_entries: &[],
            load_identities: &[],
            foreign_identities: &[],
            executed_build_entry: None,
            build_machine_candidates: &[],
        })
        .unwrap_err();
        assert!(
            unowned_err[0].message.contains("complete checked package"),
            "{unowned_err:?}"
        );

        // Wrong owner token fails closed.
        let wrong_owner_err = review_package_from_accepted_summary(SourceFreePackageReviewInputs {
            summary: &portable_summary,
            owner_token: [99u8; 32],
            sources: &custody,
            service_declarations: &[],
            targets: &[],
            entry_contract_entries: &[],
            load_identities: &[],
            foreign_identities: &[],
            executed_build_entry: None,
            build_machine_candidates: &[],
        })
        .unwrap_err();
        assert!(
            wrong_owner_err[0]
                .message
                .contains("another source-free owner"),
            "{wrong_owner_err:?}"
        );

        // Invocation summary fails closed even with an owned custody record.
        let invocation_summary =
            source_compiler::publication::AcceptedTerminalSummary::from_checked_program(
                Arc::clone(checked.checked.program()),
                terminal_codec::TerminalPublication::Invocation,
            )
            .with_source_map(Arc::clone(&source_map));
        let pkg_inputs = PackageCompilationInputs::new(
            package,
            BuildDeclarationKind::Application,
            vec![PackageSourceBinding::new(package, "pkg", pkg_root)],
            Vec::new(),
        )
        .unwrap();
        let owned_custody = BuildSourceCustody {
            source_file_count: 2,
            build_execution_profile: None,
            generated_source_custody: Vec::new(),
            base_source_consumption_commitment: None,
        }
        .seal_source_free(
            source_map.files(),
            Vec::new(),
            owner_token,
            Some(&pkg_inputs),
        )
        .unwrap();
        assert!(
            review_package_from_accepted_summary(SourceFreePackageReviewInputs {
                summary: &invocation_summary,
                owner_token,
                sources: &owned_custody,
                service_declarations: &[],
                targets: &[],
                entry_contract_entries: &[],
                load_identities: &[],
                foreign_identities: &[],
                executed_build_entry: None,
                build_machine_candidates: &[],
            })
            .is_err()
        );

        // Complete portable summary succeeds end-to-end without TypedTrees.
        let entry_span = Span::new(8, 13);
        let executed_entry = crate::build_evaluation_result::ExecutedBuildEntry {
            declaration: source_admission::RetainedDeclaration::from_source_occurrence(
                build_file.clone(),
                entry_span,
                symbols::SymbolKind::Machine,
            ),
            callable_identity: "pkg::build".to_owned(),
        };
        let report = review_package_from_accepted_summary(SourceFreePackageReviewInputs {
            summary: &portable_summary,
            owner_token,
            sources: &owned_custody,
            service_declarations: &[],
            targets: &[],
            entry_contract_entries: &[],
            load_identities: &[],
            foreign_identities: &[],
            executed_build_entry: Some(&executed_entry),
            build_machine_candidates: &[(build_file, entry_span, 1u64)],
        })
        .unwrap();
        assert_eq!(report.package, package);
        assert!(report.surface_service_names.is_empty());
        assert!(report.accounted_services.is_empty());
        assert_eq!(
            report.selected_build_machine_identity.as_deref(),
            Some("pkg::build")
        );
    }
}
