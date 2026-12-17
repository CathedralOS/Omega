//! Review the Product selected by this package Build.
use super::{
    BuildSnapshotRequest, CompileResolvedPackageReviewsError, CompletedOccurrence,
    PackageCompilationInputs, PackageReviewOccurrence, PackageReviewRound,
};
#[cfg(feature = "legacy-typed-trees")]
use super::{CompilerIssuedPackageReview, OccurrenceFacts};

impl PackageReviewRound<'_> {
    pub(super) fn retain_product(
        &mut self,
        occurrence: PackageReviewOccurrence<'_>,
        inputs: PackageCompilationInputs,
        build_snapshot: BuildSnapshotRequest,
        product: project_build::PlannedProduct,
        reusable_source: Option<(project_build::RetainedPackageSourceReview, bool)>,
        bundled_review_store_key: Option<[u8; 32]>,
    ) -> Result<(), CompileResolvedPackageReviewsError> {
        let mut checked = self.compile_occurrence(&occurrence, &product, reusable_source)?;
        if let Some(store_key) = bundled_review_store_key {
            super::super::bundled_review_store::store_verified_occurrence(store_key, &checked);
        }
        if self.retain_source_reviews {
            checked.retained_product = Some(product);
        }
        self.retain_occurrence(&occurrence, inputs, build_snapshot, checked)
    }

    #[cfg(not(feature = "legacy-typed-trees"))]
    fn compile_occurrence(
        &mut self,
        occurrence: &PackageReviewOccurrence<'_>,
        _product: &project_build::PlannedProduct,
        _reusable_source: Option<(project_build::RetainedPackageSourceReview, bool)>,
    ) -> Result<CompletedOccurrence, CompileResolvedPackageReviewsError> {
        Err(occurrence.compilation_error(
            self.execution_profile,
            vec![
                diagnostics::Diagnostic::error(
                    "legacy TypedTrees package policy review requires the `legacy-typed-trees` feature",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
            .into(),
        ))
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn compile_occurrence(
        &mut self,
        occurrence: &PackageReviewOccurrence<'_>,
        product: &project_build::PlannedProduct,
        reusable_source: Option<(project_build::RetainedPackageSourceReview, bool)>,
    ) -> Result<CompletedOccurrence, CompileResolvedPackageReviewsError> {
        let key = occurrence.key;
        let profile = occurrence.checked_target;
        let invalid = || {
            CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::IdentityMismatch {
                    package: key.clone(),
                },
            )
        };
        let compilation_error =
            |failure| occurrence.compilation_error(self.execution_profile, failure);
        let stage = product
            .product_stage(&[profile])
            .map_err(|diagnostics| compilation_error(diagnostics.into()))?;
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = (stage, reusable_source, invalid, product, key);
            return Err(compilation_error(
                vec![diagnostics::Diagnostic::error(
                    "package review policy requires legacy-typed-trees",
                )]
                .into(),
            ));
        }
        #[cfg(feature = "legacy-typed-trees")]
        {
            let (checked, retained_source) =
                if let Some((source, reuse_providers)) = reusable_source {
                    let checked = stage
                        .review_policy_from_source(profile, source, reuse_providers)
                        .map_err(compilation_error)?;
                    self.reused_source_occurrences += 1;
                    (checked, None)
                } else if self.retain_source_reviews {
                    let (checked, retained) = stage
                        .review_policy_retaining_source(profile)
                        .map_err(compilation_error)?;
                    (checked, Some(retained))
                } else {
                    let checked = stage.review_policy(profile).map_err(compilation_error)?;
                    (checked, None)
                };
            self.accounting.append(checked.source_completion_accounting);
            let subject = checked.sources.package_subject().ok_or_else(invalid)?;
            let handoff_subject = product.handoff_subject().map_err(compilation_error)?;
            let build_handoff = product.build_handoff(profile).map_err(compilation_error)?;
            let evaluated = product.evaluated();
            let build = &evaluated.configuration;
            let source_consumption_commitment = subject.source_consumption_commitment();
            let handoff_source_consumption_commitment =
                handoff_subject.source_consumption_commitment();
            if subject.root() != key.identity()
                || handoff_subject.root() != subject.root()
                || (occurrence.purpose.is_product()
                    && handoff_source_consumption_commitment != source_consumption_commitment)
                || build_handoff.package() != subject.root()
                || build_handoff.source_consumption_commitment()
                    != handoff_source_consumption_commitment
                || build_handoff.target() != profile
                || build_handoff.purpose() != occurrence.purpose
                || build_handoff.build_execution_profile() != self.execution_profile
                || build_handoff
                    .selection_observation()
                    .is_some_and(|selected| {
                        Some(selected)
                            != build
                                .observation_summary
                                .as_ref()
                                .map(|summary| summary.identity().digest())
                    })
            {
                return Err(invalid());
            }
            let semantic_bindings = checked.sources.accepted_semantic_bindings().to_vec();
            let encoding = |error| {
                CompileResolvedPackageReviewsError::new(
                    crate::review::CompileResolvedPackageReviewCause::Encoding {
                        package: key.clone(),
                        error,
                    },
                )
            };
            let policy =
                super::super::review_set::encode_policy(&checked.policy).map_err(encoding)?;
            let policy_bytes = policy.byte_len;
            let facts = OccurrenceFacts {
                consumed_units: subject.consumed_units().to_vec(),
                handoff_consumed_units: (!occurrence.purpose.is_product())
                    .then(|| handoff_subject.consumed_units().to_vec()),
                component_description: checked.component_description,
            };
            let review = CompilerIssuedPackageReview {
                preparations: checked.preparations,
                unsafe_authority: checked.unsafe_authority,
                native_execution: checked.native_execution,
                key: key.clone(),
                resolution: occurrence.resolution.clone(),
                source_consumption_commitment,
                handoff_source_consumption_commitment,
                selected_build_machine_identity: checked.selected_build_machine_identity,
                build_evaluation_usage: build.evaluation_usage,
                build_observation_summary: build.observation_summary.clone(),
                restricted_build_requests: checked.restricted_build_requests,
                semantic_bindings,
                semantic_binding_candidates: checked.semantic_binding_candidates,
                build_handoff,
                policy: checked.policy,
                policy_rows: policy.rows,
                policy_commitment: policy.commitment,
            };
            Ok(CompletedOccurrence {
                review,
                facts: std::sync::Arc::new(facts),
                policy_bytes,
                retained_source,
                retained_product: None,
            })
        }
    }
}
