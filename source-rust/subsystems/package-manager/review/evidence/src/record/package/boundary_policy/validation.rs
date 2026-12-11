// Structural validation for `PackagePolicyBoundaryApplications` against the
// package's selected provider plans.

use crate::record::PackagePolicyBoundaryApplicationRealization;
use crate::record::PackagePolicyBoundaryApplications;
use crate::record::PackagePolicyBoundaryRealization;
use crate::record::PackageReviewBoundaryApplication;
use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewOperatorCoordinate;
use crate::record::PackageReviewSymbolicBoundaryApplicationArgument;
use crate::record::package::callable_policy::validation::signature::owned_pair;
use crate::record::validation::{ordered, ordered_by};
use crate::record::{
    PackagePolicyProviderBinding, PackagePolicySelectedProviders,
    PackageReviewBoundaryApplicationArgument, PackageReviewNominalOwner,
};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

impl PackagePolicyBoundaryApplicationRealization {
    pub fn application_key(
        &self,
    ) -> (
        &PackageReviewOperatorCoordinate,
        &str,
        &PackageReviewBoundaryApplication,
    ) {
        (
            &self.operator_coordinate,
            &self.requirement_identity,
            &self.application,
        )
    }
}

impl PackagePolicyBoundaryApplications {
    pub(crate) fn validate_canonical_structure(
        &self,
        package: PackageKeyIdentity,
        target: TargetProfile,
        providers: &PackagePolicySelectedProviders,
        provider_rows_sorted: bool,
    ) -> Result<(), &'static str> {
        if providers.package() != package || providers.target() != target {
            return Err("D29 provider policy has a different package or target");
        }
        if !provider_rows_sorted {
            for plan in providers.plans() {
                ordered_by(plan.rows(), |a, b| a.requirement().cmp(b.requirement()))?;
            }
        }
        ordered(&self.demands)?;
        for demand in &self.demands {
            demand.operator_coordinate.identity().validate_resolved()?;
            demand.producer_callable.validate_resolved()?;
            if demand.producer_callable.owner != PackageReviewNominalOwner::Package(package)
                || demand.arguments.is_empty()
            {
                return Err("symbolic demand has no exact producer, requirement, or application");
            }
            for (ordinal, argument) in demand.arguments.iter().enumerate() {
                let PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                    requirement_binder_ordinal,
                    ..
                } = argument;
                if usize::try_from(*requirement_binder_ordinal).ok() != Some(ordinal) {
                    return Err("symbolic demand does not retain declaration-ordered binders");
                }
            }
        }
        ordered_by(&self.realizations, |a, b| {
            a.application_key().cmp(&b.application_key())
        })?;
        for realization in &self.realizations {
            realization
                .operator_coordinate
                .identity()
                .validate_resolved()?;
            if realization.requirement_identity.is_empty() {
                return Err("closed application has no requirement identity");
            }
            if !realization
                .operator_coordinate
                .matches_policy_requirement(&realization.requirement_identity)
            {
                return Err(
                    "internal compiler error: closed application requirement does not match its operator ID",
                );
            }
            validate_application(&realization.application)?;
            let plan = usize::try_from(realization.selected_plan_index)
                .ok()
                .and_then(|index| providers.plans().get(index))
                .ok_or("closed application is outside the selected plans")?;
            if plan.schema_declaration() != realization.operator_coordinate.identity() {
                return Err("closed application selects a different operator declaration");
            }
            let index = plan
                .rows()
                .binary_search_by(|row| {
                    row.requirement()
                        .owner()
                        .cmp(&realization.operator_coordinate.identity().owner())
                        .then_with(|| {
                            row.requirement()
                                .path()
                                .cmp(&realization.requirement_identity)
                        })
                })
                .map_err(|_| "closed application has no unique exact selected requirement")?;
            let row = &plan.rows()[index];
            match &realization.realization {
                PackagePolicyBoundaryRealization::NongenericCheckedBody {
                    declaration,
                    realization: callable,
                } => {
                    if !matches!(
                        realization.application,
                        PackageReviewBoundaryApplication::Empty
                    ) {
                        return Err("nongeneric body has a nonempty application");
                    }
                    checked_body(row, declaration, callable)?;
                }
                PackagePolicyBoundaryRealization::SpecializedCheckedBody {
                    declaration,
                    template,
                } => {
                    if !matches!(
                        realization.application,
                        PackageReviewBoundaryApplication::Exact(_)
                    ) {
                        return Err("specialized body has no exact application");
                    }
                    checked_body(row, declaration, template)?;
                }
                PackagePolicyBoundaryRealization::ExactCompilerIntrinsic { execution } => {
                    if !matches!(
                        realization.application,
                        PackageReviewBoundaryApplication::Empty
                    ) || !matches!(
                        row.binding(),
                        PackagePolicyProviderBinding::CompilerIntrinsic { .. }
                    ) || row.compiler_intrinsic_execution() != Some(*execution)
                    {
                        return Err(
                            "intrinsic application differs from its closed selected execution",
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

fn checked_body(
    row: &crate::record::PackagePolicyProviderRow,
    declaration: &PackageReviewNominalIdentity,
    callable: &PackageReviewNominalIdentity,
) -> Result<(), &'static str> {
    owned_pair(declaration, callable)?;
    if row.realization() != Some(declaration)
        || !matches!(
            row.binding(),
            PackagePolicyProviderBinding::CheckedAdapter { .. }
        )
        || row.compiler_intrinsic_execution().is_some()
    {
        return Err(
            "internal compiler error: checked application does not match its selected declaration",
        );
    }
    Ok(())
}

fn validate_application(
    application: &PackageReviewBoundaryApplication,
) -> Result<(), &'static str> {
    let PackageReviewBoundaryApplication::Exact(arguments) = application else {
        return Ok(());
    };
    if arguments.is_empty() {
        return Err("empty application uses the wrong variant");
    }
    for (ordinal, argument) in arguments.iter().enumerate() {
        let binder = match argument {
            PackageReviewBoundaryApplicationArgument::Type {
                binder_ordinal,
                type_identity,
            } => {
                if type_identity.canonical.is_empty() {
                    return Err("application has an empty type identity");
                }
                binder_ordinal
            }
            PackageReviewBoundaryApplicationArgument::Const {
                binder_ordinal,
                declared_carrier,
                value_type,
                value_encoding,
            } => {
                if declared_carrier.canonical.is_empty()
                    || value_type.is_empty()
                    || value_encoding.is_empty()
                {
                    return Err("const application has incomplete evaluated meaning");
                }
                binder_ordinal
            }
        };
        if usize::try_from(*binder).ok() != Some(ordinal) {
            return Err("closed application is not declaration ordered");
        }
    }
    Ok(())
}
