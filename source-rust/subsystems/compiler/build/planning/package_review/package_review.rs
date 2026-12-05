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

impl crate::ProductStage<'_> {
    pub fn review_policy(
        &self,
        profile: TargetProfile,
    ) -> Result<CheckedPackagePolicy, build_evaluation_result::CompileFailure> {
        let mut accounting = Default::default();
        self.collect_policy(profile, &mut accounting)
            .map_err(|mut diagnostics| {
                self.product.attribute_diagnostics(&mut diagnostics);
                build_evaluation_result::CompileFailure::source_completion(diagnostics, accounting)
            })
    }

    fn collect_policy(
        &self,
        profile: TargetProfile,
        accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
    ) -> Result<CheckedPackagePolicy, Vec<Diagnostic>> {
        let product = self.product;
        let inputs = product.package_inputs().ok_or_else(|| {
            vec![
                Diagnostic::error("package review requires the acquired package graph")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })?;
        let compiler::ReviewedPackage {
            declarations,
            providers: selected,
            component,
            component_assumptions,
        } = compiler::review_package(
            self.source(),
            self.native_target(profile, Vec::new())?,
            inputs,
            accounting,
        )?;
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
        let input =
            input::PolicySource::checked(&declarations, &sources, product, inputs, profile)?;
        let package = inputs.root();
        let services = services::identities(
            input.typed(),
            input.accepted().module(),
            input.sources().exact_toolchain_sources(),
            source_provenance::DependencyScope::Product,
        )?;
        let unsafe_authority = input.unsafe_authority(inputs, &selected)?;
        let native_execution = input.native_execution(inputs, &selected)?;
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
            &selected,
            profile,
            package,
            component_assumptions,
            &accounted_services,
        )?;
        let semantic_binding_candidates =
            semantic_bindings::candidates(&services, &input, &selected, &policy, profile)?;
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
    let Some(source_map) = typed.symbols.source_map() else {
        return Vec::new();
    };
    let mut matched = Vec::new();
    for reviewed in services {
        let Some(span) = typed.symbols.symbol_source_span(reviewed.owner) else {
            continue;
        };
        let Some(file) = source_map
            .files()
            .find(|file| file.source_id == span.source_id)
        else {
            continue;
        };
        let Some(declaration) = typed.traits().iter().find(|t| t.symbol == reviewed.owner) else {
            continue;
        };
        let path = typed.trait_declaration_path(declaration);
        let is_entry_schema = targets.iter().any(|target| {
            let Some(contract) = &target.entry_contract else {
                return false;
            };
            target.owns_boundary_schema(path.as_str())
                && file.package_identity == contract.package_owner
                && file.package_root == contract.installed_root
                && file.path.strip_prefix(&file.package_root).ok()
                    == Some(std::path::Path::new(contract.relative_source))
        });
        if is_entry_schema {
            matched.push(reviewed.id);
        }
    }
    matched
}
