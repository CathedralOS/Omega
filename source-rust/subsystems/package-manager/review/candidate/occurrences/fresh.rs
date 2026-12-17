//! Review the Product selected by this package Build.
use super::{
    BuildSnapshotRequest, CompileResolvedPackageReviewsError, CompletedOccurrence,
    PackageCompilationInputs, PackageReviewOccurrence, PackageReviewRound,
};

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
}
