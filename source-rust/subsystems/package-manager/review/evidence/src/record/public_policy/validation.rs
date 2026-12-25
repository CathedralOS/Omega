// Canonical structure validation for `PackagePolicyPublicApi` and shared
// strict-order / sorted-subset primitives (`ordered`, `ordered_by`,
// `is_sorted_subset`, `is_sorted_subset_by`, `scope`) used across `record/`.
//
// `validate_canonical_structure` verifies that every public declaration family
// is strictly ordered, owned by the baseline package, and closed over its
// declared static and lifetime binder telescopes. Declaration-specific checks
// live in `declarations`, `data`, `behavior`, and `signatures`.

use crate::record::{
    PackagePolicyConformanceShape, PackagePolicyPublicApi, PackagePolicyTypeParameter,
    PackageReviewConstMeaning, PackageReviewNominalIdentity, PackageReviewNominalOwner,
};
mod behavior;
mod data;
mod declarations;
pub(in crate::record) mod signatures;
#[cfg(test)]
mod tests;

use crate::record::package::callable_policy::validation::{
    signature::{self as shared, *},
    signature_contracts as contracts, signature_expressions as expressions,
};
use semantic_vocabulary::PackageKeyIdentity;

pub(in crate::record) fn validate_conformance_shape(
    value: &PackagePolicyConformanceShape,
) -> Result {
    declarations::conformance_scope(value)
}

impl PackagePolicyPublicApi {
    pub(crate) fn validate_canonical_structure(&self, package: PackageKeyIdentity) -> Result {
        roots(&self.traits, package, |value| &value.identity)?;
        roots(&self.conformances, package, |value| &value.identity)?;
        roots(&self.domains, package, |value| &value.identity)?;
        roots(&self.propositions, package, |value| &value.identity)?;
        roots(&self.consts, package, |value| &value.identity)?;
        roots(&self.data, package, |value| &value.identity)?;
        roots(&self.mathematical_definitions, package, |definition| {
            &definition.identity
        })?;
        for definition in &self.mathematical_definitions {
            for parameter in &definition.parameter_types {
                value_type(parameter)?;
            }
            value_type(&definition.result_type)?;
            let mut inputs = scope(&[], 0);
            inputs.parameters = definition.parameter_types.len();
            expressions::expression(&definition.body, &inputs, 0)?;
        }
        roots(&self.type_aliases, package, |alias| &alias.identity)?;
        for alias in &self.type_aliases {
            let scope = scope(&alias.type_parameters, alias.lifetime_parameter_count);
            signatures::parameters(&scope, 0)?;
            signatures::evidence_parameters(
                &alias.type_parameters,
                &alias.conformance_bounds,
                &scope,
            )?;
            value_type(&alias.expansion)?;
        }
        ordered_by(&self.operators, |left, right| {
            left.coordinate.cmp(&right.coordinate)
        })?;
        for value in &self.operators {
            root(&value.coordinate.identity, package)?;
            shared::operator(&value.coordinate)?;
            declarations::operator(value)?;
        }
        for value in &self.traits {
            declarations::trait_shape(value, self)?;
        }
        for value in &self.conformances {
            declarations::conformance(value, self)?;
        }
        for value in &self.domains {
            declarations::domain(value)?;
        }
        for value in &self.propositions {
            declarations::proposition(value)?;
        }
        for value in &self.consts {
            value_type(&value.declared_type)?;
            validate_const_meaning(&value.meaning, 0)?;
        }
        for value in &self.data {
            data::validate(value)?;
        }
        Ok(())
    }
}

pub(in crate::record) fn validate_const_meaning(
    meaning: &PackageReviewConstMeaning,
    nesting: usize,
) -> Result {
    match meaning {
        PackageReviewConstMeaning::Evaluated(encoding) => text(encoding),
        PackageReviewConstMeaning::TargetDependent(initializer) => {
            expressions::expression(initializer, &scope(&[], 0), nesting)
        }
    }
}

fn roots<T>(
    values: &[T],
    package: PackageKeyIdentity,
    identity: impl Fn(&T) -> &PackageReviewNominalIdentity,
) -> Result {
    ordered_by(values, |left, right| identity(left).cmp(identity(right)))?;
    for value in values {
        root(identity(value), package)?;
    }
    Ok(())
}

fn root(identity: &PackageReviewNominalIdentity, package: PackageKeyIdentity) -> Result {
    identity.validate_resolved()?;
    if identity.owner != PackageReviewNominalOwner::Package(package) {
        return Err("public declaration is not owned by its baseline package");
    }
    Ok(())
}

pub(in crate::record) fn ordered_by<T>(
    values: &[T],
    compare: impl Fn(&T, &T) -> std::cmp::Ordering,
) -> Result {
    if values
        .windows(2)
        .any(|pair| compare(&pair[0], &pair[1]).is_ge())
    {
        Err("policy set repeats or changes canonical order")
    } else {
        Ok(())
    }
}

pub(in crate::record) fn ordered<T: Ord>(values: &[T]) -> Result {
    ordered_by(values, T::cmp)
}

/// Checks whether strictly ordered `subset` is contained in strictly ordered
/// `superset` in a single `O(|subset| + |superset|)` merge scan with O(1)
/// remaining-length early exit.
pub(in crate::record) fn is_sorted_subset_by<T>(
    subset: &[T],
    superset: &[T],
    mut compare: impl FnMut(&T, &T) -> std::cmp::Ordering,
) -> bool {
    let mut subset_index = 0usize;
    let mut superset_index = 0usize;
    while subset_index < subset.len() {
        // Early exit once fewer elements remain in `superset` than we still need
        // to match in `subset`.
        if superset.len() - superset_index < subset.len() - subset_index {
            return false;
        }
        match compare(&superset[superset_index], &subset[subset_index]) {
            std::cmp::Ordering::Less => superset_index += 1,
            std::cmp::Ordering::Equal => {
                subset_index += 1;
                superset_index += 1;
            }
            std::cmp::Ordering::Greater => return false,
        }
    }
    true
}

pub(in crate::record) fn is_sorted_subset<T: Ord>(subset: &[T], superset: &[T]) -> bool {
    is_sorted_subset_by(subset, superset, T::cmp)
}

pub(in crate::record) fn scope(
    parameters: &[PackagePolicyTypeParameter],
    lifetimes: usize,
) -> Scope<'_> {
    Scope {
        outer: None,
        policy_statics: parameters,
        proposition_binders: &[],
        static_offset: 0,
        lifetimes,
        parameters: 0,
        result: false,
        domain_subject: false,
    }
}

#[cfg(test)]
mod constant_dependency_tests {
    use super::*;
    use crate::record::{
        PackageReviewConstShape, PackageReviewContractExpression as Expression,
        PackageReviewLayoutQueryKind, PackageReviewTypeIdentity,
    };

    #[test]
    fn constant_dependency_receiving_rejects_runtime_scope_and_missing_identity() {
        let package = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let api = |meaning| PackagePolicyPublicApi {
            traits: Vec::new(),
            conformances: Vec::new(),
            domains: Vec::new(),
            propositions: Vec::new(),
            operators: Vec::new(),
            data: Vec::new(),
            type_aliases: Vec::new(),
            mathematical_definitions: Vec::new(),
            consts: vec![PackageReviewConstShape {
                identity: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(package),
                    path: "RAW_SIZE".to_owned(),
                },
                declared_type: PackageReviewTypeIdentity {
                    canonical: "named(name(u64))".to_owned(),
                },
                meaning,
            }],
        };
        let query = |canonical: &str| Expression::LayoutQuery {
            kind: PackageReviewLayoutQueryKind::Size,
            operand: PackageReviewTypeIdentity {
                canonical: canonical.to_owned(),
            },
        };
        api(PackageReviewConstMeaning::TargetDependent(query(
            "named(name(u8))",
        )))
        .validate_canonical_structure(package)
        .unwrap();
        for expression in [
            Expression::Constant {
                declared_type: PackageReviewTypeIdentity {
                    canonical: "named(name(u8))".to_string(),
                },
                meaning: Box::new(PackageReviewConstMeaning::TargetDependent(
                    Expression::Result,
                )),
            },
            Expression::Result,
            Expression::Parameter(0),
            Expression::GenericBinder(0),
            query(""),
            Expression::Nominal(PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Unresolved,
                path: "Main".to_owned(),
            }),
        ] {
            assert!(
                api(PackageReviewConstMeaning::TargetDependent(expression))
                    .validate_canonical_structure(package)
                    .is_err()
            );
        }
        assert!(
            api(PackageReviewConstMeaning::Evaluated(String::new()))
                .validate_canonical_structure(package)
                .is_err()
        );
    }
}
