//! Collect the package findings established by one complete Product judgment and its selected target.
mod authority_review;
mod declaration_review;
mod input;
mod preparations;
mod provider_review;

use declaration_review::{carried_types, declarations, services};
use provider_review::providers;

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
pub struct RetainedPackageSourceReview;

impl crate::ProductStage<'_> {}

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

/// Source-free inputs for [`review_package_from_accepted_summary`], consuming
/// Stage 07's [`source_compiler::publication::AcceptedTerminalSummary`] and
/// source-free metadata without legacy `TypedTrees`.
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
