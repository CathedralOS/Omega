// Structural validation for public traits, operators, conformances, domains, propositions, and evidence interfaces.

use super::{Result, Scope};
use crate::record::PackagePolicyConformanceShape;
use crate::record::PackagePolicyDomainShape;
use crate::record::PackagePolicyOperatorShape;
use crate::record::PackagePolicyPublicApi;
use crate::record::PackagePolicyTraitShape;
use crate::record::PackageReviewDomainAccessCallerRule;
use crate::record::PackageReviewDomainAccessPlan;
use crate::record::PackageReviewDomainAccessRegion;
use crate::record::PackageReviewDomainEstablishmentRoute;
use crate::record::PackageReviewDomainRequirements;
use crate::record::PackageReviewEvidenceInterface;
use crate::record::PackageReviewPropositionBinderKind;
use crate::record::PackageReviewPropositionShape;
use crate::record::PackageReviewPublicPropositionBody;
use crate::record::PackageReviewTypeIdentity;
use crate::record::package::callable_policy::validation::signature::lifetimes;
use crate::record::package::callable_policy::validation::signature::owned_pair;
use crate::record::package::callable_policy::validation::signature::value_type;
use crate::record::validation::behavior;
use crate::record::validation::contracts;
use crate::record::validation::ordered;
use crate::record::validation::signatures;
use crate::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};

// Rejects duplicate keys while avoiding allocation for small slices (<= 16) and already-sorted inputs.
fn check_unique_keys<T, K: Ord>(
    items: &[T],
    key: impl Fn(&T) -> &K,
    duplicate_error: &'static str,
) -> Result {
    if items.len() <= 1 {
        return Ok(());
    }
    if items.len() <= 16 {
        for (index, item) in items.iter().enumerate() {
            let item_key = key(item);
            if items[..index].iter().any(|prior| key(prior) == item_key) {
                return Err(duplicate_error);
            }
        }
        return Ok(());
    }
    if items.windows(2).all(|pair| key(&pair[0]) < key(&pair[1])) {
        return Ok(());
    }
    let mut keys: Vec<&K> = items.iter().map(key).collect();
    keys.sort_unstable();
    if keys.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(duplicate_error);
    }
    Ok(())
}

pub(super) fn trait_shape(value: &PackagePolicyTraitShape, api: &PackagePolicyPublicApi) -> Result {
    let scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::parameters(&scope, 0)?;
    signatures::evidence_parameters(&value.type_parameters, &value.conformance_bounds, &scope)?;
    for parent in &value.parents {
        application(
            &parent.identity,
            &parent.lifetime_arguments,
            &parent.arguments,
            &scope,
            api,
            &value.identity.owner,
        )?;
    }
    let mut projected_result_paths: Vec<&[terminal_psi::LifetimeMember]> = Vec::new();
    let mut requirements_strictly_ascending = true;
    for (requirement_index, requirement) in value.requirements.iter().enumerate() {
        owned_pair(&value.identity, &requirement.identity)?;
        if requirement_index > 0 {
            let previous_identity = &value.requirements[requirement_index - 1].identity;
            if requirements_strictly_ascending && previous_identity < &requirement.identity {
                // Strictly ascending identities guarantee uniqueness in O(1).
            } else if previous_identity == &requirement.identity {
                return Err("public trait repeats an exact requirement");
            } else {
                requirements_strictly_ascending = false;
            }
        }
        // Only a bodyless boundary requirement crosses into foreign code and can declare foreign stack demand.
        if requirement.admitted_same_stack_bytes != 0
            && (!value.is_boundary || requirement.has_default_realization)
        {
            return Err("only a bodyless boundary requirement can declare foreign stack demand");
        }
        let mut scope = signatures::child(
            &scope,
            &requirement.type_parameters,
            requirement.lifetime_parameter_count,
        )?;
        signatures::evidence_parameters(
            &requirement.type_parameters,
            &requirement.conformance_bounds,
            &scope,
        )?;
        signatures::formals(&mut scope, &requirement.parameters, |value| {
            (&value.name, &value.type_identity)
        })?;
        signatures::result(&mut scope, requirement.return_type.as_ref())?;
        signatures::parameters(&scope, 0)?;
        contracts::roster(&requirement.contracts, &scope, 0)?;
        behavior::validate(
            requirement.published_crash.as_deref().unwrap_or_default(),
            requirement.service_reach.as_deref().unwrap_or_default(),
            &requirement.synchronous_invocations,
            &requirement.termination,
            &scope,
            0,
        )?;
        if requirement.service_reach_is_installation_bound && requirement.service_reach.is_none() {
            return Err("installation-bound public requirement has no declared service limit");
        }
        let positions = requirement.structural_parameter_positions();
        ordered(positions)?;
        if positions
            .last()
            .is_some_and(|&position| position as usize >= requirement.parameters.len())
        {
            return Err("structural parameter names an unknown source parameter");
        }
        ordered(&requirement.returned_borrow_origins)?;
        let mut has_root_borrow = false;
        let mut has_empty_projected_result = false;
        let mut projected_origin_count = 0usize;
        projected_result_paths.clear();
        for origin in &requirement.returned_borrow_origins {
            if origin.parameter_index().is_some() {
                // A root result can name several entire parameters.
                has_root_borrow = true;
            }
            if let crate::record::PackageReviewBorrowOrigin::Projected(lifetime) = &origin.origin {
                use terminal_psi::{
                    BoundaryLifetimeDependency as Input, LifetimeMember, StructuralAccess,
                };
                projected_origin_count += 1;
                ordered(&lifetime.inputs)?;
                ordered(&lifetime.results)?;
                if requirement.return_type.is_none()
                    || lifetime.inputs.is_empty()
                    || lifetime.results.is_empty()
                    || !crate::record::PackageReviewReturnedBorrowOrigin::has_projected_paths(
                        lifetime,
                    )
                {
                    return Err(
                        "projected returned borrow requires an input, a result and a member path",
                    );
                }
                let valid_path = |path: &[LifetimeMember]| {
                    path.iter().all(|member| match member {
                        LifetimeMember::Field(name) | LifetimeMember::Case(name) => {
                            !name.is_empty()
                        }
                        LifetimeMember::AllElements
                        | LifetimeMember::Referent
                        | LifetimeMember::FixedIndex(_) => true,
                    })
                };
                for path in &lifetime.results {
                    if path.is_empty() {
                        has_empty_projected_result = true;
                    }
                    // A root borrow already claims the entire return value, so an empty projected path collides with it.
                    if !valid_path(path) || (has_root_borrow && path.is_empty()) {
                        return Err(
                            "projected returned borrow has an invalid or repeated result path",
                        );
                    }
                    projected_result_paths.push(path);
                }
                for input in &lifetime.inputs {
                    let (index, access) = match input {
                        Input::Referent {
                            argument_index,
                            access,
                        } => (argument_index, access),
                        Input::Stored {
                            argument_index,
                            access,
                            path,
                        } => {
                            if !valid_path(path) {
                                return Err("projected returned borrow has an invalid input path");
                            }
                            (argument_index, access)
                        }
                    };
                    if *index as usize >= positions.len() || *access == StructuralAccess::Owned {
                        return Err("projected returned borrow has an invalid structural input");
                    }
                }
            }
            if origin
                .parameter_index()
                .is_some_and(|index| index as usize >= positions.len())
            {
                return Err("returned borrow names an unknown structural parameter");
            }
            if let Some(carrier) = origin.invocation_carrier() {
                value_type(carrier)?;
            }
        }
        if !projected_result_paths.is_empty() {
            if has_root_borrow && has_empty_projected_result {
                return Err("projected returned borrow has an invalid or repeated result path");
            }
            if projected_origin_count > 1
                && projected_result_paths.len() > 1
                && !projected_result_paths
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
            {
                projected_result_paths.sort_unstable();
                if projected_result_paths
                    .windows(2)
                    .any(|pair| pair[0] == pair[1])
                {
                    return Err("projected returned borrow has an invalid or repeated result path");
                }
            }
        }
        ordered(&requirement.parameter_qualification_preconditions)?;
        for qualification in &requirement.parameter_qualification_preconditions {
            if qualification.structural_index() as usize >= positions.len() {
                return Err("qualification names an unknown structural parameter");
            }
            qualification.domain().validate_resolved()?;
        }
    }
    if !requirements_strictly_ascending {
        check_unique_keys(
            &value.requirements,
            |requirement| &requirement.identity,
            "public trait repeats an exact requirement",
        )?;
    }
    Ok(())
}

pub(super) fn operator(value: &PackagePolicyOperatorShape) -> Result {
    let mut scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::formals(&mut scope, &value.parameters, |value| {
        (&value.name, &value.type_identity)
    })?;
    signatures::result(&mut scope, value.return_type.as_ref())?;
    signatures::parameters(&scope, 0)?;
    contracts::roster(&value.contracts, &scope, 0)?;
    behavior::crash(&value.published_crash, &scope, 0)
}

pub(super) fn conformance(
    value: &PackagePolicyConformanceShape,
    api: &PackagePolicyPublicApi,
) -> Result {
    let scope = validate_conformance_scope(value)?;
    evidence(&value.interface, &scope, api, &value.identity.owner)
}

pub(super) fn conformance_scope(value: &PackagePolicyConformanceShape) -> Result {
    validate_conformance_scope(value).map(|_| ())
}

fn validate_conformance_scope(
    value: &PackagePolicyConformanceShape,
) -> std::result::Result<Scope<'_>, &'static str> {
    value.identity.validate_resolved()?;
    let scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::parameters(&scope, 0)?;
    contracts::evidence(&value.interface, &scope)?;
    Ok(scope)
}

pub(super) fn domain(value: &PackagePolicyDomainShape) -> Result {
    let scope = Scope {
        domain_subject: true,
        ..super::scope(&value.type_parameters, 0)
    };
    signatures::parameters(&scope, 0)?;
    value_type(&value.target_type)?;
    for value in &value.index_arguments {
        value_type(value)?;
    }
    ordered(&value.predicate_facts)?;
    for fact in &value.predicate_facts {
        contracts::fact(fact, &scope, 0)?;
    }
    if value.predicate_presence == language_core::DomainPredicatePresence::Absent
        && !value.predicate_facts.is_empty()
    {
        return Err("bodyless public domain retains predicate facts");
    }
    match &value.requirements {
        PackageReviewDomainRequirements::Inherited(atoms)
        | PackageReviewDomainRequirements::Alias(atoms) => {
            // Transparent domain aliases delegate all semantics to their constituent atoms and cannot
            // attach their own predicates, roles, issuance restrictions, or access plans.
            if matches!(
                value.requirements,
                PackageReviewDomainRequirements::Alias(_)
            ) && (atoms.is_empty()
                || value.issuance.is_some()
                || value.access_plan.is_some()
                || value.classification.is_some()
                || !value.semantic_roles.is_empty()
                || value.predicate_presence.is_present()
                || !value.predicate_facts.is_empty())
            {
                return Err(
                    "a transparent domain alias needs constituents and cannot declare predicates, roles, issuance or access rules",
                );
            }
            super::ordered_by(atoms, |left, right| {
                (&left.declaration, &left.arguments).cmp(&(&right.declaration, &right.arguments))
            })?;
            for atom in atoms {
                atom.declaration.validate_resolved()?;
                for argument in &atom.arguments {
                    value_type(argument)?;
                }
                domain_issuance(atom.issuance.as_deref())?;
                if let Some(access_plan) = &atom.access_plan {
                    domain_access_plan(access_plan)?;
                }
            }
        }
    }
    ordered(&value.semantic_roles)?;
    domain_issuance(value.issuance.as_deref())?;
    if let Some(access_plan) = &value.access_plan {
        domain_access_plan(access_plan)?;
    }
    ordered(&value.uses)?;
    for use_site in &value.uses {
        use_site.owner.validate_resolved()?;
    }
    Ok(())
}

fn domain_issuance(routes: Option<&[PackageReviewDomainEstablishmentRoute]>) -> Result {
    let routes = routes.unwrap_or_default();
    ordered(routes)?;
    for route in routes {
        domain_establishment_route(route)?;
    }
    Ok(())
}

fn domain_establishment_route(route: &PackageReviewDomainEstablishmentRoute) -> Result {
    match route {
        PackageReviewDomainEstablishmentRoute::CheckedRequirement {
            trait_identity,
            requirement_identity,
        }
        | PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
            trait_identity,
            requirement_identity,
        } => owned_pair(trait_identity, requirement_identity),
        PackageReviewDomainEstablishmentRoute::ExactMachine { machine_identity } => {
            machine_identity.validate_resolved()
        }
    }
}

fn domain_access_plan(plan: &PackageReviewDomainAccessPlan) -> Result {
    plan.policy.validate_resolved()?;
    if plan.readers.is_empty()
        && plan.writers.is_empty()
        && plan.consumers.is_empty()
        && plan.auto_cleanup.is_none()
        && plan.observations.is_empty()
    {
        return Err("reviewed domain access plan must retain at least one rule");
    }
    for rules in [&plan.readers, &plan.writers] {
        ordered(rules)?;
        for rule in rules {
            domain_access_caller_rule(rule)?;
        }
    }
    ordered(&plan.consumers)?;
    for row in &plan.consumers {
        ordered(row)?;
        for caller in row {
            domain_access_caller(caller)?;
        }
    }
    if let Some(cleanup) = &plan.auto_cleanup {
        domain_access_caller(cleanup)?;
        if plan.consumers.is_empty() || !plan.consumers.iter().all(|row| row.contains(cleanup)) {
            return Err(
                "reviewed domain auto_cleanup requires every consumer rule to authorize the cleanup caller",
            );
        }
    }
    ordered(&plan.observations)?;
    for observation in &plan.observations {
        if observation.field_name.is_empty()
            || observation.case_name.as_deref().is_some_and(str::is_empty)
        {
            return Err("reviewed domain observation has an empty field or case name");
        }
    }
    Ok(())
}

fn domain_access_caller(caller: &crate::record::PackageReviewDomainAccessCaller) -> Result {
    domain_establishment_route(&caller.route)?;
    if caller.application.as_deref().is_some_and(str::is_empty) {
        return Err("reviewed domain caller has an empty application identity");
    }
    Ok(())
}

fn domain_access_caller_rule(rule: &PackageReviewDomainAccessCallerRule) -> Result {
    if let PackageReviewDomainAccessRegion::Field {
        case_name,
        field_name,
    } = &rule.region
        && (field_name.is_empty() || case_name.as_deref().is_some_and(str::is_empty))
    {
        return Err("reviewed domain caller rule has an empty field or case name");
    }
    ordered(&rule.callers)?;
    for caller in &rule.callers {
        domain_access_caller(caller)?;
    }
    Ok(())
}

pub(super) fn proposition(value: &PackageReviewPropositionShape) -> Result {
    let scope = Scope {
        proposition_binders: &value.binders,
        parameters: value.parameter_types.len(),
        ..super::scope(&[], 0)
    };
    signatures::parameters(&scope, 0)?;
    for binder in &value.binders {
        if let PackageReviewPropositionBinderKind::Const(value) = &binder.kind {
            value_type(value)?;
        }
    }
    for value in &value.parameter_types {
        value_type(value)?;
    }
    match &value.body {
        PackageReviewPublicPropositionBody::Primitive => Ok(()),
    }
}

fn application<'a>(
    identity: &PackageReviewNominalIdentity,
    lifetime_arguments: &[u32],
    arguments: &[PackageReviewTypeIdentity],
    scope: &Scope<'_>,
    api: &'a PackagePolicyPublicApi,
    local_owner: &PackageReviewNominalOwner,
) -> std::result::Result<Option<&'a PackagePolicyTraitShape>, &'static str> {
    identity.validate_resolved()?;
    lifetimes(lifetime_arguments, scope)?;
    for argument in arguments {
        value_type(argument)?;
    }
    if identity.owner != *local_owner {
        return Ok(None);
    }
    let declaration = lookup_sorted_by(&api.traits, |value| value.identity.cmp(identity))
        .map(|index| &api.traits[index])
        .ok_or("public trait application lacks its local declaration")?;
    if lifetime_arguments.len() != declaration.lifetime_parameter_count
        || arguments.len() != declaration.type_parameters.len()
    {
        return Err(
            "internal compiler error: public trait application changed its saved parameter list",
        );
    }
    Ok(Some(declaration))
}

fn evidence(
    value: &PackageReviewEvidenceInterface,
    scope: &Scope<'_>,
    api: &PackagePolicyPublicApi,
    local_owner: &PackageReviewNominalOwner,
) -> Result {
    application(
        &value.trait_identity,
        &value.lifetime_arguments,
        &value.arguments,
        scope,
        api,
        local_owner,
    )?;
    let mut requirements_strictly_ascending = true;
    // Cache the last-seen declaring trait by pointer so consecutive requirements from the same
    // trait reuse its sortedness check and optional sorted identity index.
    let mut cached_declaring_trait: Option<(
        &PackagePolicyTraitShape,
        bool,
        Option<Vec<&PackageReviewNominalIdentity>>,
    )> = None;
    for (requirement_index, requirement) in value.requirements.iter().enumerate() {
        if requirement_index > 0 {
            let previous_requirement = &value.requirements[requirement_index - 1];
            if requirements_strictly_ascending && previous_requirement < requirement {
                // Strictly ascending requirements guarantee uniqueness in O(1).
            } else if previous_requirement == requirement {
                return Err("public evidence repeats an exact inherited requirement");
            } else {
                requirements_strictly_ascending = false;
            }
        }
        let declaring_trait = application(
            &requirement.declaring_trait,
            &requirement.declaring_trait_lifetime_arguments,
            &requirement.declaring_trait_arguments,
            scope,
            api,
            local_owner,
        )?;
        if let Some(declaration) = declaring_trait {
            let (_, sorted, sorted_requirements) = match cached_declaring_trait {
                Some((cached, _, _)) if std::ptr::eq(cached, declaration) => {
                    cached_declaring_trait.as_ref().unwrap()
                }
                _ => {
                    let sorted = declaration
                        .requirements
                        .windows(2)
                        .all(|pair| pair[0].identity < pair[1].identity);
                    let sorted_requirements = if !sorted
                        && declaration.requirements.len() > 16
                        && value.requirements.len() > 2
                    {
                        let mut identities: Vec<&PackageReviewNominalIdentity> = declaration
                            .requirements
                            .iter()
                            .map(|entry| &entry.identity)
                            .collect();
                        identities.sort_unstable();
                        Some(identities)
                    } else {
                        None
                    };
                    cached_declaring_trait.insert((declaration, sorted, sorted_requirements))
                }
            };
            let present = if *sorted {
                lookup_sorted_by(&declaration.requirements, |entry| {
                    entry.identity.cmp(&requirement.requirement)
                })
                .is_some()
            } else if let Some(sorted_identities) = sorted_requirements {
                lookup_sorted(sorted_identities, &&requirement.requirement).is_some()
            } else {
                declaration
                    .requirements
                    .iter()
                    .any(|entry| entry.identity == requirement.requirement)
            };
            if !present {
                return Err(
                    "internal compiler error: public evidence requirement is missing from its saved declaring trait",
                );
            }
        }
    }
    if !requirements_strictly_ascending {
        check_unique_keys(
            &value.requirements,
            |requirement| requirement,
            "public evidence repeats an exact inherited requirement",
        )?;
    }
    Ok(())
}

fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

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
mod tests {
    use super::*;
    use crate::record::{
        PackagePolicyTermination, PackagePolicyTraitRequirement, PackageReviewEvidenceRequirement,
    };
    use semantic_vocabulary::PackageKeyIdentity;

    fn owner() -> PackageReviewNominalOwner {
        PackageReviewNominalOwner::Package(
            PackageKeyIdentity::from_digest([7; 32]).expect("non-zero package digest"),
        )
    }

    fn nominal(path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: owner(),
            path: path.to_string(),
        }
    }

    fn requirement_shape(path: &str) -> PackagePolicyTraitRequirement {
        PackagePolicyTraitRequirement {
            identity: nominal(path),
            spelling: None,
            native_callback_parameters: vec![],
            suspends: false,
            blocks: false,
            has_default_realization: false,
            admitted_same_stack_bytes: 0,
            type_parameters: vec![],
            lifetime_parameter_count: 0,
            conformance_bounds: vec![],
            parameters: vec![],
            return_type: None,
            structural_parameter_positions: vec![],
            returned_borrow_origins: vec![],
            parameter_qualification_preconditions: vec![],
            contracts: vec![],
            published_crash: None,
            service_reach: None,
            service_reach_is_installation_bound: false,
            synchronous_invocations: vec![],
            termination: PackagePolicyTermination::NoGuarantee,
        }
    }

    fn empty_api(traits: Vec<PackagePolicyTraitShape>) -> PackagePolicyPublicApi {
        PackagePolicyPublicApi {
            traits,
            conformances: vec![],
            propositions: vec![],
            consts: vec![],
            data: vec![],
            type_aliases: vec![],
            mathematical_definitions: vec![],
            domains: vec![],
            operators: vec![],
        }
    }

    #[test]
    fn trait_and_evidence_validation_handle_large_sorted_and_unsorted_requirements() {
        let trait_id = nominal("pkg::BigTrait");
        // 20 requirements (> 16 threshold), reversed to exercise unsorted BTreeSet paths.
        let mut reqs: Vec<_> = (0..20)
            .rev()
            .map(|operation_index| {
                requirement_shape(&format!("pkg::BigTrait::op_{operation_index:02}"))
            })
            .collect();
        let big_trait = PackagePolicyTraitShape {
            identity: trait_id.clone(),
            is_boundary: false,
            type_parameters: vec![],
            lifetime_parameter_count: 0,
            conformance_bounds: vec![],
            parents: vec![],
            requirements: reqs.clone(),
        };
        let api = empty_api(vec![big_trait.clone()]);
        assert!(trait_shape(&big_trait, &api).is_ok());

        // Non-adjacent duplicate in >16 unsorted trait requirements must be rejected.
        let mut dup_trait = big_trait.clone();
        dup_trait.requirements.push(reqs[0].clone());
        assert!(trait_shape(&dup_trait, &api).is_err());

        // Valid evidence referencing all 20 requirements (in unsorted order).
        let ev_reqs: Vec<_> = (0..20)
            .rev()
            .map(|operation_index| PackageReviewEvidenceRequirement {
                declaring_trait: trait_id.clone(),
                declaring_trait_lifetime_arguments: vec![],
                declaring_trait_arguments: vec![],
                requirement: nominal(&format!("pkg::BigTrait::op_{operation_index:02}")),
            })
            .collect();
        let ev = PackageReviewEvidenceInterface {
            trait_identity: trait_id.clone(),
            lifetime_arguments: vec![],
            arguments: vec![],
            requirements: ev_reqs.clone(),
        };
        let scope = super::super::scope(&[], 0);
        assert!(evidence(&ev, &scope, &api, &owner()).is_ok());

        // Sorted trait requirements hit the binary-search fast path.
        reqs.sort_by(|left_requirement, right_requirement| {
            left_requirement.identity.cmp(&right_requirement.identity)
        });
        let sorted_api = empty_api(vec![PackagePolicyTraitShape {
            requirements: reqs,
            ..big_trait
        }]);
        assert!(evidence(&ev, &scope, &sorted_api, &owner()).is_ok());

        // Missing requirement must be rejected in both sorted and unsorted trait paths.
        let mut missing_ev = ev.clone();
        missing_ev.requirements[10].requirement = nominal("pkg::BigTrait::op_missing");
        assert!(evidence(&missing_ev, &scope, &api, &owner()).is_err());
        assert!(evidence(&missing_ev, &scope, &sorted_api, &owner()).is_err());

        // Non-adjacent duplicate evidence requirement (>16 unsorted) must be rejected.
        let mut dup_ev = ev;
        dup_ev.requirements.push(ev_reqs[0].clone());
        assert!(evidence(&dup_ev, &scope, &sorted_api, &owner()).is_err());
    }
}
