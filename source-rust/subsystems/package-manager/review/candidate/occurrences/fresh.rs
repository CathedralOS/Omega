// Checks a single occurrence's planned Product, verifies its source-consumption and handoff commitments, and encodes its canonical policy.
//! Review the Product selected by this package Build.
use super::{
    BuildSnapshotRequest, CompileResolvedPackageReviewsError, CompletedOccurrence,
    PackageCompilationInputs, PackageReviewOccurrence, PackageReviewRound,
};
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
        let retained = reusable_source.map(|(source, _)| source);
        let reused = retained.is_some();
        let (checked, retained_source) = stage
            .review_policy(profile, retained, self.retain_source_reviews)
            .map_err(compilation_error)?;
        self.reused_source_occurrences += usize::from(reused);
        self.accounting.append(checked.source_completion_accounting);
        let subject = checked.sources.package_subject().ok_or_else(invalid)?;
        let handoff_subject = product.handoff_subject().map_err(compilation_error)?;
        let build_handoff = product.build_handoff(profile).map_err(compilation_error)?;
        let evaluated = product.evaluated();
        let build = &evaluated.configuration;
        let source_consumption_commitment = subject.source_consumption_commitment();
        let handoff_source_consumption_commitment = handoff_subject.source_consumption_commitment();
        // Verify both the compiled subject and handoff subject match the expected
        // package, target, purpose, execution profile, and observation summary
        // before accepting the review or caching it in `bundled-review-store/v1`.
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
        let policy = super::super::review_set::encode_policy(&checked.policy).map_err(encoding)?;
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
