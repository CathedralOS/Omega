// Runs full-package Product checks for every dependency a Build explicitly marked for validation.
//! Check the complete inventory of each dependency the Build explicitly selected.
use super::services::HandoffSources;
use diagnostics::Diagnostic;
use project_build::SettledDependency;
use project_build::build_execution::CompileFailure;
use target::TargetProfile;

impl HandoffSources<'_> {
    pub(super) fn validate_dependencies(
        &self,
        settled: &SettledDependency,
        target: TargetProfile,
        parent_products: &mut super::services::DependencyProducts,
    ) -> Result<(), CompileFailure> {
        for subject in &settled.evaluated().dependency_validation {
            // Match by `Arc::ptr_eq` on the evaluated configuration plus exact inputs
            // so validation always checks the specific Build execution the parent selected.
            let supplier = self
                .settled
                .iter()
                .find(|candidate| {
                    std::sync::Arc::ptr_eq(
                        &candidate.build.evaluated().configuration,
                        &subject.configuration,
                    ) && candidate.build.inputs() == &subject.inputs
                })
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "validation lost the original Build of the selected package",
                        )
                        .with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        ),
                    ]
                })?;
            let deployment = if subject.purpose.is_product() {
                target
            } else {
                self.profile
            };
            let mut dependencies = self.deployment_products(&supplier.build, deployment);
            let (validated, rechecks) = self.dependency_product(
                &supplier.build,
                subject.purpose,
                deployment,
                &mut dependencies,
                project_build::DependencyCheck::FullPackage,
                false,
            )?;
            let recheck_timings = rechecks.settle()?;
            parent_products.extend_timings(&recheck_timings);
            parent_products.extend_timings(&dependencies.take_timings());
            let validated = validated.with_component_suppliers(dependencies.into_suppliers());
            let mut timings = super::planning_timings(self.timings);
            let result = validated
                .product_stage(&[deployment])?
                .check(deployment, &mut timings);
            parent_products.extend_timings(&timings);
            if let Err(mut diagnostics) = result {
                validated.attribute_diagnostics(&mut diagnostics);
                return Err(diagnostics.into());
            }
        }
        Ok(())
    }
}
