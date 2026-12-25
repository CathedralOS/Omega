// Structural validation for `PackagePolicyBoundaryApplications` against the package's selected provider plans.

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
                ordered_by(plan.rows(), |left, right| {
                    left.requirement().cmp(right.requirement())
                })?;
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
        ordered_by(&self.realizations, |left, right| {
            left.application_key().cmp(&right.application_key())
        })?;
        // Realizations are sorted by `(operator_coordinate, requirement_identity, application)`.
        // When consecutive realizations hit the same plan and operator, we either reuse the
        // previous row index directly or resume searching strictly after `previous_row_index`
        // instead of binary-searching the whole plan from scratch.
        let mut last_matched: Option<(usize, usize)> = None;
        for (realization_index, realization) in self.realizations.iter().enumerate() {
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
            let plan_index = usize::try_from(realization.selected_plan_index)
                .ok()
                .filter(|&index| index < providers.plans().len())
                .ok_or("closed application is outside the selected plans")?;
            let plan = &providers.plans()[plan_index];
            if plan.schema_declaration() != realization.operator_coordinate.identity() {
                return Err("closed application selects a different operator declaration");
            }
            let row_index = if let Some((previous_realization_index, previous_row_index)) =
                last_matched
                && self.realizations[previous_realization_index].selected_plan_index
                    == realization.selected_plan_index
                && self.realizations[previous_realization_index].operator_coordinate
                    == realization.operator_coordinate
            {
                if self.realizations[previous_realization_index].requirement_identity
                    == realization.requirement_identity
                {
                    previous_row_index
                } else {
                    let search_start = previous_row_index + 1;
                    let offset = lookup_sorted_by(&plan.rows()[search_start..], |row| {
                        row.requirement()
                            .owner()
                            .cmp(&realization.operator_coordinate.identity().owner())
                            .then_with(|| {
                                row.requirement()
                                    .path()
                                    .cmp(&realization.requirement_identity)
                            })
                    })
                    .ok_or("closed application has no unique exact selected requirement")?;
                    search_start + offset
                }
            } else {
                lookup_sorted_by(plan.rows(), |row| {
                    row.requirement()
                        .owner()
                        .cmp(&realization.operator_coordinate.identity().owner())
                        .then_with(|| {
                            row.requirement()
                                .path()
                                .cmp(&realization.requirement_identity)
                        })
                })
                .ok_or("closed application has no unique exact selected requirement")?
            };
            last_matched = Some((realization_index, row_index));
            let row = &plan.rows()[row_index];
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

// :EndpointFirstBinarySearch
// Check the first and last elements before invoking `binary_search_by` so
// cursor-resumed scans and 1-2 element plans resolve in 1-2 comparisons without
// midpoint arithmetic.
// @Copypasta: duplicated in `provider_policy/validation.rs` and `terminal_permissions.rs`.
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
