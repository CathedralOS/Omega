// Canonical structure validation for selected provider plans, realization rows, and provider families without compiler replay.
use super::binding_validation::matches_owner;
use crate::record::PackagePolicyProviderPlan;
use crate::record::PackagePolicySelectedProviders;
use crate::record::package::callable_policy::validation::service_set;
use crate::record::validation::{is_sorted_subset, ordered, ordered_by};
use std::cmp::Ordering;

// A lifetime partition is alpha-normalized when each new equivalence class
// introduces the next consecutive integer starting from 0 (no skipped IDs).
fn is_normalized_lifetime_partition(partition: &[u32]) -> bool {
    let mut next_fresh = 0u32;
    for &ordinal in partition {
        if ordinal > next_fresh {
            return false;
        }
        if ordinal == next_fresh {
            let Some(next) = next_fresh.checked_add(1) else {
                return false;
            };
            next_fresh = next;
        }
    }
    true
}

impl PackagePolicyProviderPlan {
    pub fn compare_canonical(&self, other: &Self) -> Ordering {
        self.plan_name
            .cmp(&other.plan_name)
            .then_with(|| self.realizing_package.cmp(&other.realizing_package))
            .then_with(|| {
                self.provider_type_declaration
                    .cmp(&other.provider_type_declaration)
            })
            .then_with(|| self.provider_application.cmp(&other.provider_application))
            .then_with(|| self.schema_declaration.cmp(&other.schema_declaration))
            .then_with(|| self.schema_application.cmp(&other.schema_application))
            .then_with(|| self.target.cmp(&other.target))
    }
}

impl PackagePolicySelectedProviders {
    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        ordered_by(&self.plans, PackagePolicyProviderPlan::compare_canonical)?;
        ordered(&self.boundary_grants)?;
        for grant in &self.boundary_grants {
            grant.issuer.validate_resolved()?;
            grant.subject.validate_resolved()?;
            if grant.issuer.owner != crate::record::PackageReviewNominalOwner::Package(self.package)
                || grant.application.as_ref().is_some_and(String::is_empty)
            {
                return Err(
                    "boundary acceptance needs a local Build issuer and complete arguments",
                );
            }
        }
        ordered_by(&self.exports, |left, right| {
            left.service.cmp(&right.service)
        })?;
        for export in &self.exports {
            export.service.validate_resolved()?;
            export.provider.validate_resolved()?;
            if export.provider.owner
                != crate::record::PackageReviewNominalOwner::Package(self.package)
                || export.members.is_empty()
            {
                return Err("provider export lacks local checked members");
            }
            ordered_by(&export.members, |left, right| left.0.cmp(&right.0))?;
            for (requirement, callable) in &export.members {
                callable.validate_resolved()?;
                let Some((provider, method)) = callable.path.rsplit_once("::") else {
                    return Err("exported callable has no provider");
                };
                let Some((service, operation)) = requirement.rsplit_once("::") else {
                    return Err("exported member lacks a service requirement");
                };
                let declaration = export.service.path();
                if callable.owner != export.provider.owner
                    || provider != export.provider.path
                    || method.is_empty()
                    || operation != method
                    || service.is_empty()
                    || !(service == declaration || Some(service) == declaration.rsplit("::").next())
                {
                    return Err("exported member does not belong to this provider and requirement");
                }
            }
        }
        for plan in &self.plans {
            plan.schema_declaration.validate_resolved()?;
            if let Some(application) = &plan.schema_application
                && !plan
                    .schema_declaration
                    .matches_applied_trait_declaration(&application.canonical)
            {
                return Err("provider plan has another service's receiver application");
            }
            if plan.plan_name.is_empty()
                || (plan.provider_type.is_empty() != plan.provider_type_declaration.is_none()
                    && !(plan.provider_type_declaration.is_none()
                        && (plan.realizing_package.is_none()
                            || !plan.rows.is_empty()
                                && plan.rows.iter().all(|row| row.native_build.is_some()))))
                || plan.target != self.target.target_name()
                || plan.methods.is_empty()
                || plan.methods.len() != plan.rows.len()
            {
                return Err("provider plan has an invalid name, target, or method coverage");
            }
            if let Some(provider) = &plan.provider_type_declaration {
                provider.validate_resolved()?;
                if let Some(application) = &plan.provider_application
                    && !provider.matches_applied_provider_declaration(&application.canonical)
                {
                    return Err("provider plan has another provider's static application");
                }
            } else if plan.provider_application.is_some() {
                return Err("applied provider plan omits its provider declaration");
            }
            ordered(&plan.grants)?;
            for grant in &plan.grants {
                if let crate::record::PackageReviewProviderGrantSelectorKind::ProviderApplication(
                    application,
                ) = grant
                    && !self.boundary_grants.iter().any(|accepted| {
                        accepted.kind == crate::record::PackagePolicyBoundaryGrantKind::Provider
                            && Some(&accepted.subject) == plan.provider_type_declaration.as_ref()
                            && accepted.application == *application
                    })
                {
                    return Err(
                        "a provider application grant needs its exact executed boundary acceptance",
                    );
                }
            }
            let methods_strictly_ascending = super::validate_service_methods(
                &plan.methods,
                &plan.schema_declaration,
                self.target,
            )?;
            ordered_by(&plan.rows, |left, right| {
                left.requirement.cmp(&right.requirement)
            })?;
            if methods_strictly_ascending {
                for (method, row) in plan.methods.iter().zip(&plan.rows) {
                    if row.requirement != method.requirement {
                        return Err("provider method does not have one exact realization row");
                    }
                    if row.method != method.name {
                        return Err("provider row changes its method spelling");
                    }
                }
            } else {
                for method in &plan.methods {
                    let Some(row_index) = lookup_sorted_by(&plan.rows, |row| {
                        row.requirement.cmp(&method.requirement)
                    }) else {
                        return Err("provider method does not have one exact realization row");
                    };
                    if plan.rows[row_index].method != method.name {
                        return Err("provider row changes its method spelling");
                    }
                }
            }
            for row in &plan.rows {
                row.requirement.validate_resolved()?;
                match &row.realization {
                    Some(realization) => {
                        realization.validate_resolved()?;
                        if !matches_owner(realization.owner, plan.realizing_package) {
                            return Err(
                                "provider realization disagrees with its plan's realizing owner",
                            );
                        }
                    }
                    None if row.native_build.as_ref().is_some_and(|producer| {
                        producer.package == plan.realizing_package
                            && producer.package.is_some()
                            && matches_owner(producer.declaration.owner, producer.package)
                    }) => {}
                    None if plan.realizing_package.is_none() && row.native_build.is_none() => {}
                    None => {
                        return Err("provider row omits its realization under a realizing package");
                    }
                }
                if let Some(producer) = &row.native_build {
                    producer.declaration.validate_resolved()?;
                    if row.realization.is_some()
                        || row.compiler_intrinsic_execution.is_some()
                        || !row.requirement_lifetime_partition.is_empty()
                    {
                        return Err(
                            "internal compiler error: native Build row mixes declaration or binder origins",
                        );
                    }
                    match &row.binding {
                        crate::record::PackagePolicyProviderBinding::Import {
                            producer: bound,
                            ..
                        } if bound == producer => {}
                        crate::record::PackagePolicyProviderBinding::Syscall {
                            evaluated: Some(bound),
                            ..
                        } if &bound.producer == producer => {}
                        crate::record::PackagePolicyProviderBinding::FunctionField {
                            producer: bound,
                            ..
                        } if bound == producer => {}
                        crate::record::PackagePolicyProviderBinding::FunctionField { .. }
                        | crate::record::PackagePolicyProviderBinding::Import { .. }
                        | crate::record::PackagePolicyProviderBinding::Syscall { .. }
                        | crate::record::PackagePolicyProviderBinding::CompilerIntrinsic {
                            ..
                        }
                        | crate::record::PackagePolicyProviderBinding::CheckedAdapter { .. } => {
                            return Err(
                                "native Build row has a different binding producer or mechanism",
                            );
                        }
                    }
                }
                if !is_normalized_lifetime_partition(&row.requirement_lifetime_partition) {
                    return Err("provider lifetime partition is not normalized");
                }
                if let Some(reach) = &row.installation_reach {
                    for declarations in [&reach.upper_bound, &reach.resolved] {
                        service_set(declarations)?;
                    }
                    if !is_sorted_subset(&reach.resolved, &reach.upper_bound) {
                        return Err("provider installation reach exceeds its upper bound");
                    }
                }
                row.binding.validate_canonical_structure(self.target, row)?;
            }
        }
        self.validate_families()
    }

    fn validate_families(&self) -> Result<(), &'static str> {
        if self.families.is_empty() {
            return Ok(());
        }
        ordered_by(&self.families, |left, right| {
            (
                &left.family_identity,
                &left.provider_type_declaration,
                left.target.target_name(),
                left.authority,
                left.coverage,
            )
                .cmp(&(
                    &right.family_identity,
                    &right.provider_type_declaration,
                    right.target.target_name(),
                    right.authority,
                    right.coverage,
                ))
        })?;
        // When a package has more than 4 plans, build a sorted index keyed by
        // `(schema_declaration, provider_type_declaration)` so family coverage
        // checks partition-point into matching plans instead of scanning every plan.
        let indexed_plans = if self.plans.len() > 4 {
            let mut entries = self
                .plans
                .iter()
                .enumerate()
                .filter_map(|(plan_index, plan)| {
                    plan.provider_type_declaration
                        .as_ref()
                        .map(|provider| (&plan.schema_declaration, provider, plan_index))
                })
                .collect::<Vec<_>>();
            if entries.len() > 1
                && !entries.is_sorted_by(|left, right| {
                    (left.0, left.1, left.2) <= (right.0, right.1, right.2)
                })
            {
                entries.sort_unstable_by(|left, right| {
                    (left.0, left.1, left.2).cmp(&(right.0, right.1, right.2))
                });
            }
            Some(entries)
        } else {
            None
        };
        for family in &self.families {
            family.family_identity.validate_resolved()?;
            family.provider_type_declaration.validate_resolved()?;
            if family.target != self.target || family.coordinates.is_empty() {
                return Err(
                    "internal compiler error: provider family has an invalid target or ID order",
                );
            }
            ordered_by(&family.coordinates, |left, right| {
                (&left.requirement_identity, &left.operator_declaration)
                    .cmp(&(&right.requirement_identity, &right.operator_declaration))
            })?;
            for coordinate in &family.coordinates {
                coordinate.operator_declaration.validate_resolved()?;
                let Some(plan) = self.plans.get(coordinate.plan_index as usize) else {
                    return Err("provider family references a missing plan");
                };
                if coordinate.requirement_identity.is_empty()
                    || coordinate.operator_declaration != family.family_identity
                    || plan.provider_type_declaration.as_ref()
                        != Some(&family.provider_type_declaration)
                    || plan.schema_declaration != coordinate.operator_declaration
                    || lookup_sorted_by(&plan.rows, |row| {
                        row.requirement
                            .owner
                            .cmp(&coordinate.operator_declaration.owner)
                            .then_with(|| {
                                row.requirement
                                    .path
                                    .as_str()
                                    .cmp(coordinate.requirement_identity.as_str())
                            })
                    })
                    .is_none()
                {
                    return Err(
                        "internal compiler error: provider family ID is not linked to its selected plan",
                    );
                }
            }
            let check_plan = |plan_index: usize, plan: &PackagePolicyProviderPlan| {
                // Every coordinate in `family.coordinates` already matched `family.family_identity == plan.schema_declaration`
                // and is strictly sorted by `requirement_identity`.
                let row_paths_strictly_ascending = plan
                    .rows
                    .windows(2)
                    .all(|pair| pair[0].requirement.path < pair[1].requirement.path);
                if row_paths_strictly_ascending && family.coordinates.len() == plan.rows.len() {
                    for (row, coordinate) in plan.rows.iter().zip(&family.coordinates) {
                        if coordinate.requirement_identity != row.requirement.path
                            || coordinate.plan_index as usize != plan_index
                        {
                            return Err(
                                "internal compiler error: provider family is missing a selected declaration ID",
                            );
                        }
                    }
                } else if row_paths_strictly_ascending {
                    let mut coordinate_cursor = 0usize;
                    for row in &plan.rows {
                        let remaining = &family.coordinates[coordinate_cursor..];
                        let Some(offset) = lookup_sorted_by(remaining, |coordinate| {
                            coordinate.requirement_identity.cmp(&row.requirement.path)
                        }) else {
                            return Err(
                                "internal compiler error: provider family is missing a selected declaration ID",
                            );
                        };
                        let matched_index = coordinate_cursor + offset;
                        if family.coordinates[matched_index].plan_index as usize != plan_index {
                            return Err(
                                "internal compiler error: provider family is missing a selected declaration ID",
                            );
                        }
                        coordinate_cursor = matched_index + 1;
                    }
                } else {
                    for row in &plan.rows {
                        if !lookup_sorted_by(&family.coordinates, |coordinate| {
                            coordinate.requirement_identity.cmp(&row.requirement.path)
                        })
                        .is_some_and(|coordinate_index| {
                            family.coordinates[coordinate_index].plan_index as usize == plan_index
                        }) {
                            return Err(
                                "internal compiler error: provider family is missing a selected declaration ID",
                            );
                        }
                    }
                }
                Ok(())
            };
            if let Some(entries) = &indexed_plans {
                let target_key = (&family.family_identity, &family.provider_type_declaration);
                let start = first_sorted_index_by(entries, |&(schema, provider, _)| {
                    (schema, provider) < target_key
                });
                for &(schema, provider, plan_index) in &entries[start..] {
                    if (schema, provider) != target_key {
                        break;
                    }
                    check_plan(plan_index, &self.plans[plan_index])?;
                }
            } else {
                for (plan_index, plan) in self.plans.iter().enumerate().filter(|(_, plan)| {
                    plan.schema_declaration == family.family_identity
                        && plan.provider_type_declaration.as_ref()
                            == Some(&family.provider_type_declaration)
                }) {
                    check_plan(plan_index, plan)?;
                }
            }
        }
        Ok(())
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

// :EndpointFirstBinarySearch
// @Copypasta: duplicated from `boundary_policy/validation.rs`.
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

#[cfg(test)]
mod function_field_native_build_tests {
    use crate::record::*;
    use semantic_vocabulary::{
        BoundaryCompletion, FieldInfoDescription, FunctionFieldBinding, PackageKeyIdentity,
        ParameterDescription,
    };
    use target::TargetProfile;

    fn sample_selector() -> FunctionFieldBinding {
        FunctionFieldBinding {
            table: ParameterDescription {
                requirement_identity: b"main.omg::TableOps::call".to_vec(),
                requirement_application: b"main.omg::TableOps::call".to_vec(),
                parameter_identity: b"table".to_vec(),
                qualified_type: b"named(name(Table))".to_vec(),
                declaration_position: 0,
                source_revision: b"rev1".to_vec(),
            },
            field: FieldInfoDescription {
                member_identity: b"Table::entry".to_vec(),
                case_identity: Vec::new(),
                owner_identity: b"Table".to_vec(),
                owner_application: b"Table".to_vec(),
                name: b"entry".to_vec(),
                qualified_type: b"u64".to_vec(),
                declaration_position: 0,
                has_stable_number: false,
                is_erased: false,
                stable_number: 0,
                source_revision: b"rev1".to_vec(),
            },
        }
    }

    #[test]
    fn native_build_function_field_validates_matching_producer_and_refuses_mismatch() {
        let package = PackageKeyIdentity::from_digest([0x41; 32]).unwrap();
        let target = TargetProfile::LinuxX64;
        let producer = PackagePolicyEvaluatedBindingProducer {
            declaration: PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Package(package),
                path: "build.omg::build".into(),
            },
            package: Some(package),
            callable_identity: "build.omg::build".into(),
        };
        let other_producer = PackagePolicyEvaluatedBindingProducer {
            declaration: PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Package(package),
                path: "build.omg::other".into(),
            },
            package: Some(package),
            callable_identity: "build.omg::other".into(),
        };
        let schema_declaration = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "main.omg::TableOps".into(),
        };
        let requirement = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "main.omg::TableOps::call".into(),
        };
        let method = PackagePolicyServiceMethod {
            completion: BoundaryCompletion::NormalReturn,
            name: "call".into(),
            requirement_owner: schema_declaration.clone(),
            requirement: requirement.clone(),
            signature: PackagePolicyServiceSignature {
                schema_arguments: Vec::new(),
                schema_lifetime_parameter_count: 0,
                schema_lifetime_arguments: Vec::new(),
                application_lifetime_parameter_count: 0,
                requirement_arguments: Vec::new(),
                requirement_lifetime_arguments: Vec::new(),
                requirement_lifetime_parameter_count: 0,
                static_parameters: Vec::new(),
                parameters: vec![PackageReviewSignatureParameter {
                    name: "table".into(),
                    type_identity: PackageReviewTypeIdentity {
                        canonical: "u64".into(),
                    },
                    is_const: false,
                    is_mutable: false,
                }],
                result: None,
            },
            authority: PackagePolicyServiceAuthority {
                service_reach: Vec::new(),
                synchronous_invocations: Vec::new(),
                progress_premises: Vec::new(),
            },
            parameter_count: 1,
            parameter_type_identities: vec!["u64".into()],
            entry_claims: Vec::new(),
            has_result: false,
            result_type_identity: None,
            domain_memberships: Vec::new(),
            result_claims: Vec::new(),
            service_reach: Vec::new(),
            synchronous_invocations: Vec::new(),
            may_suspend: false,
            may_block: false,
            admitted_same_stack_bytes: 0,
            terminates_guarantee: true,
            termination_premises: Vec::new(),
            identities: Default::default(),
            calling: Vec::new(),
        };
        let make_selected =
            |row_producer: PackagePolicyEvaluatedBindingProducer,
             binding_producer: PackagePolicyEvaluatedBindingProducer| {
                PackagePolicySelectedProviders {
                    package,
                    target,
                    plans: vec![PackagePolicyProviderPlan {
                        plan_name: "native-table-plan".into(),
                        realizing_package: Some(package),
                        schema_declaration: schema_declaration.clone(),
                        schema_application: None,
                        provider_type: String::new(),
                        provider_type_declaration: None,
                        provider_application: None,
                        target: target.target_name().into(),
                        methods: vec![method.clone()],
                        rows: vec![PackagePolicyProviderRow {
                            method: "call".into(),
                            requirement: requirement.clone(),
                            requirement_application: None,
                            realization: None,
                            native_build: Some(row_producer),
                            requirement_lifetime_partition: Vec::new(),
                            admitted_same_stack_bytes: 0,
                            binding: PackagePolicyProviderBinding::FunctionField {
                                target: target.identity().as_str().into(),
                                selector: Box::new(sample_selector()),
                                producer: binding_producer,
                            },
                            compiler_intrinsic_execution: None,
                            installation_reach: None,
                        }],
                        grants: Vec::new(),
                    }],
                    families: Vec::new(),
                    boundary_grants: Vec::new(),
                    exports: Vec::new(),
                }
            };

        let valid = make_selected(producer.clone(), producer.clone());
        assert_eq!(valid.validate_canonical_structure(), Ok(()));

        let mismatched = make_selected(producer, other_producer);
        assert!(mismatched.validate_canonical_structure().is_err());
    }
}
