//! Collect the package findings established by one complete Product judgment and its selected target.
mod authority_review;
mod declaration_review;
mod input;
mod policy;
mod preparations;
mod provider_review;

use authority_review::{authority, hosted_services, terminal_permissions};
use declaration_review::{
    callables, carried_types, contracts, declarations, numeric, representations, services,
    telescope,
};
use provider_review::{
    calling, native_bindings, provider_grants, provider_rows, providers, semantic_bindings,
};

pub use authority_review::native_execution::{
    ReviewedNativeExecution, ReviewedNativeExecutionOperation,
};
pub use authority_review::unsafe_authority::{
    ReviewedUnsafeAdmission, ReviewedUnsafeAuthority, ReviewedUnsafeDependency,
    ReviewedUnsafeOrigin, ReviewedUnsafePath, ReviewedUnsafeUse,
};

pub use preparations::ReviewedPreparation;

use diagnostics::Diagnostic;
use package_compilation::{
    BuildSourceCustody, CheckedSourceCustody, IndependentComponentDescription,
    RestrictedBuildRequest,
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
pub struct RetainedPackageSourceReview {
    source: compiler::CheckedPackageSource,
    providers: compiler::ReviewedPackageProviders,
    accounting: source_compiler::compile_time_invocations::SourceCompletionAccounting,
}

impl crate::ProductStage<'_> {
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

    fn collect_policy(
        &self,
        profile: TargetProfile,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let inputs = self.review_package_inputs()?;
        let checked = compiler::review_package_source(self.source(), profile, inputs, accounting)?;
        self.collect_policy_from_owned_source(profile, checked, accounting)
    }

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
