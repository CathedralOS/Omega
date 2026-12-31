// Package policy review collects the complete, fail-closed policy baseline for one
// checked Product on a selected target deployment. Starting from `ProductStage::review_policy`,
// we run (or reuse) side-table source checking and provider review, verify that provider
// selections match the exact published Psi program fingerprint and target profile, seal
// `CheckedSourceCustody` to that fingerprint, and project the accepted declarations and
// checked bodies into `CheckedPackagePolicy`.
//
// Candidate reviews run in two passes (discovery, then bound). To avoid redoing full
// source checking when semantic bindings arrive, `RetainedPackageSourceReview` carries the
// checked source and provider review between passes and re-runs only provider review if
// the provider inputs changed while source inputs and the `Arc<SourceMap>` stayed identical.

// Package review reads only accepted source declarations and published Terminal Psi via
// side tables — never legacy `TypedTrees`. It does not re-check source semantics or run
// Build; any declaration, contract, or effect inventory that cannot be retained cleanly
// fails closed with `BuildRefusalKind::PackageReviewInvalid`.

mod authority_review;
mod callables;
mod contracts;
mod declaration_review;
mod domains;
mod extent;
mod input;
mod opaque;
mod policy;
mod preparations;
mod provider_review;
mod traits;

use declaration_review::{carried_types, declarations, services};
use provider_review::providers;

pub use authority_review::native_execution::{
    ReviewedNativeExecution, ReviewedNativeExecutionOperation,
};
pub use authority_review::unsafe_authority::{
    ReviewedUnsafeAdmission, ReviewedUnsafeAuthority, ReviewedUnsafeDependency,
    ReviewedUnsafeOrigin, ReviewedUnsafePath, ReviewedUnsafeUse,
};

pub use declaration_review::services::ReviewedServiceDeclaration;
pub use preparations::ReviewedPreparation;

use diagnostics::Diagnostic;
use package_compilation::{
    CheckedSourceCustody, IndependentComponentDescription, RestrictedBuildRequest,
};
use review_evidence::record::{PackagePolicyBaseline, SemanticBindingReviewCandidate};
use std::sync::Arc;
use target::TargetProfile;

#[non_exhaustive]
pub struct CheckedPackagePolicy {
    pub sources: CheckedSourceCustody, // Sealed to the published Psi program fingerprint.
    pub source_completion_accounting:
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
    pub selected_build_machine_identity: Arc<str>,
    pub preparations: Vec<ReviewedPreparation>,
    pub unsafe_authority: ReviewedUnsafeAuthority,
    pub native_execution: ReviewedNativeExecution,
    pub restricted_build_requests: Vec<RestrictedBuildRequest>, // Normalized to the reviewed deployment target.
    pub policy: PackagePolicyBaseline,
    pub semantic_binding_candidates: Vec<SemanticBindingReviewCandidate>,
    pub component_description: Option<IndependentComponentDescription>,
    pub native_bindings: Arc<[build_model::receipts::NativeBindingMaterialization]>,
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
    checked: compiler::CheckedPackageSource,
    providers: compiler::ReviewedPackageProviders,
    target: TargetProfile, // Must match the second pass's profile or we fail closed.
    inputs: package_compilation::PackageCompilationInputs, // Used to detect whether source or provider inputs changed.
}

impl crate::ProductStage<'_> {
    pub fn review_policy(
        &self,
        profile: TargetProfile,
        retained: Option<RetainedPackageSourceReview>,
        retain: bool,
    ) -> Result<
        (CheckedPackagePolicy, Option<RetainedPackageSourceReview>),
        crate::build_evaluation_result::CompileFailure,
    > {
        let accounting = &self.product.evaluated().source_completion_accounting;
        self.collect_policy(profile, retained, retain)
            .map_err(|mut diagnostics| {
                self.product.attribute_diagnostics(&mut diagnostics);
                crate::build_evaluation_result::CompileFailure::source_completion(
                    diagnostics,
                    accounting.clone(),
                )
            })
    }

    fn collect_policy(
        &self,
        profile: TargetProfile,
        retained: Option<RetainedPackageSourceReview>,
        retain: bool,
    ) -> Result<(CheckedPackagePolicy, Option<RetainedPackageSourceReview>), Vec<Diagnostic>> {
        let product = self.product;
        let inputs = product
            .package_inputs()
            .ok_or_else(|| declarations::unavailable("the acquired package graph"))?;
        if self.deployment_targets() != [profile.target_name()] {
            return Err(declarations::unavailable("the exact requested deployment"));
        }
        let evaluation = product.evaluated();
        let files = &product.source().parsed.files;
        let (checked, providers) = match retained {
            Some(previous) => {
                // Pointer equality on the `Arc<SourceMap>` guarantees the second pass
                // sees the exact same admitted source table, not just an equivalent graph.
                if previous.target != profile
                    || !previous.inputs.same_source_review_inputs(inputs)
                    || !previous
                        .checked
                        .accepted_summary()
                        .source_map()
                        .is_some_and(|map| std::sync::Arc::ptr_eq(map, files))
                {
                    return Err(declarations::unavailable(
                        "the original checked source and target",
                    ));
                }
                let providers = if previous.inputs.same_provider_review_inputs(inputs) {
                    previous.providers
                } else {
                    compiler::review_package_providers(
                        &previous.checked,
                        self.native_target(profile, Vec::new())?,
                        inputs,
                    )?
                };
                (previous.checked, providers)
            }
            None => {
                let checked = compiler::review_package_source(
                    &self.source(),
                    inputs,
                    &mut source_compiler::CompileTimings::default(),
                )?;
                let providers = compiler::review_package_providers(
                    &checked,
                    self.native_target(profile, Vec::new())?,
                    inputs,
                )?;
                (checked, providers)
            }
        };
        let publication = checked.psi().view().identity();
        if providers.providers.original_program() != publication
            || providers.providers.target_profile() != Some(profile)
            || providers.providers.native_target() != Some(profile.native_target())
        {
            return Err(declarations::unavailable(
                "provider selections for the exact checked Product and deployment",
            ));
        }
        let owner = *publication.program_fingerprint.as_bytes();
        let sources = package_compilation::BuildSourceCustody {
            source_file_count: files.selected_files().count(),
            build_execution_profile: Some(product.build_profile()),
            generated_source_custody: product.source().generated_source_custody.clone(),
            base_source_consumption_commitment: evaluation.base_source_consumption_commitment,
        }
        .seal_source_free(
            files.selected_files(),
            source_admission::source_identity::toolchain_source_identities(files.selected_files())
                .map_err(declarations::unavailable)?,
            owner,
            Some(inputs),
        )?;
        let input = input::SourceFreePolicySource::from_accepted_summary(
            checked.accepted_summary(),
            owner,
            &sources,
            product,
            inputs,
            profile,
        )?;
        let (
            policy,
            unsafe_authority,
            native_execution,
            selected_build_machine_identity,
            semantic_binding_candidates,
        ) = policy::project(
            &input,
            checked.compiled(),
            &checked.declarations,
            inputs,
            profile,
            &providers,
        )?;
        let native_bindings = Arc::from(
            checked
                .compiled()
                .package_owned_native_bindings(profile.target_name())?,
        );
        let checked_policy = CheckedPackagePolicy {
            policy,
            unsafe_authority,
            native_execution,
            selected_build_machine_identity,
            preparations: product.reviewed_preparations()?,
            restricted_build_requests: input.restricted_build_requests,
            sources,
            source_completion_accounting: evaluation.source_completion_accounting.clone(),
            semantic_binding_candidates,
            component_description: providers.component.clone(),
            native_bindings,
        };
        Ok((
            checked_policy,
            retain.then(|| RetainedPackageSourceReview {
                checked,
                providers,
                target: profile,
                inputs: inputs.clone(),
            }),
        ))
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

/// Source-free inputs for [`review_package_from_accepted_summary`], consuming
/// Stage 07's [`source_compiler::publication::AcceptedTerminalSummary`] and
/// source-free metadata without legacy `TypedTrees`.
pub struct SourceFreePackageReviewInputs<'a> {
    pub summary: &'a source_compiler::publication::AcceptedTerminalSummary,
    pub owner_token: [u8; 32], // Program fingerprint that must match `sources`'s custody seal.
    pub sources: &'a CheckedSourceCustody,
    pub service_declarations: &'a [ReviewedServiceDeclaration],
    pub targets: &'a [source_compiler::compile_product::source_targets::SourceTarget],
    pub entry_contract_entries: &'a [(
        semantic_vocabulary::ServiceId,
        &'a source_admission::SourceFile,
        &'a str,
    )],
    pub native_image_load_roots: &'a [semantic_vocabulary::ServiceId], // Direct load authorities in this accepted summary.
    pub executed_build_entry: Option<&'a crate::build_evaluation_result::ExecutedBuildEntry>,
    pub build_machine_candidates: &'a [(source_admission::SourceFile, source_text::Span, u64)],
}

/// Source-free package review findings derived from [`AcceptedTerminalSummary`]
/// without touching legacy `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFreePackageReviewReport {
    pub package: semantic_vocabulary::PackageKeyIdentity,
    pub surface_service_names: Vec<(semantic_vocabulary::ServiceId, Arc<str>)>,
    pub unsafe_services: Vec<semantic_vocabulary::ServiceId>,
    pub load_services: Vec<semantic_vocabulary::ServiceId>,
    pub foreign_services: Vec<semantic_vocabulary::ServiceId>,
    pub entry_contract_services: Vec<semantic_vocabulary::ServiceId>,
    pub accounted_services: Vec<semantic_vocabulary::ServiceId>, // Sorted, deduplicated union of unsafe, load, foreign, and entry-contract services.
    pub selected_build_machine_identity: Option<Arc<str>>,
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
                Arc::from(providers::surface_service_name_from_reviewed(reviewed)),
            )
        })
        .collect();
    let unsafe_atoms: Vec<_> = inputs
        .summary
        .unsafe_services()?
        .iter()
        .filter_map(|(id, atom)| atom.map(|atom| (id, atom)))
        .collect();
    let unsafe_services: Vec<_> = unsafe_atoms.iter().map(|row| row.0).collect();
    let (load_services, foreign_services) =
        authority_review::native_execution::classify_native_execution_services(
            module,
            inputs.native_image_load_roots.to_vec(),
            &unsafe_atoms,
        )?;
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
            Ok::<_, Vec<Diagnostic>>(Arc::clone(&entry.callable_identity))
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
