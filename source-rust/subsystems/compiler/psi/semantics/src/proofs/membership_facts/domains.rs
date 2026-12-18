// Resolves scalar and structural domain implication closures, declared field domains, and storage observation dependency sets for membership facts.

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Domain {
    Scalar(ScalarDomainId),
    Structural(StructuralDomainId),
}

pub(super) fn required_domains(module: &TerminalModule, domain: Domain) -> Option<Vec<Domain>> {
    match domain {
        Domain::Scalar(id) => crate::scalar_qualifications::scalar_domain(module, id)
            .and_then(|domain| {
                domain.required_domain_closure(&module.types.scalar_qualifications.domains)
            })
            .map(|closure| {
                closure
                    .into_iter()
                    .map(|domain| Domain::Scalar(domain.id))
                    .collect()
            }),
        Domain::Structural(id) => module
            .structural_domain(id)
            .and_then(|domain| domain.required_domain_closure(&module.types.structural_domains))
            .map(|closure| {
                closure
                    .into_iter()
                    .map(|domain| Domain::Structural(domain.id))
                    .collect()
            }),
    }
}

pub(super) fn domain_supplies(module: &TerminalModule, actual: Domain, required: Domain) -> bool {
    if actual == required {
        return true;
    }
    if matches!(actual, Domain::Scalar(_)) != matches!(required, Domain::Scalar(_)) {
        return false;
    }
    required_domains(module, actual).is_some_and(|closure| closure.contains(&required))
}

/// A declared scalar field or primitive contributes its existing type facts.
/// Missing metadata contributes nothing; it cannot supply a new membership.
pub(super) fn declared_scalar_domains<'module>(
    module: &'module TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    carrier: StructuralTypeId,
    location: &DescriptorLocation,
) -> Option<&'module [ScalarDomainId]> {
    let path = type_index.descriptor_path(carrier, &location.path)?;
    let set = if let Some(field) = crate::runtime_structural_field(type_index, carrier, &path) {
        crate::scalar_qualifications::field_qualifications(module, field.id)
    } else {
        let tip = crate::runtime_structural_path_tip(type_index, carrier, &path)?;
        crate::scalar_qualifications::primitive_qualifications(module, tip.id)
    };
    crate::scalar_qualifications::qualification_domains(module, set)
}

pub(super) fn observe(
    _module: &TerminalModule,
    machine: &TerminalMachine,
    storage: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    mut fact: Fact,
) -> Option<(Fact, Dependencies)> {
    let Subject::Storage {
        version: ContentPlaceVersion::Current,
        location,
    } = &mut fact.subject
    else {
        return Some((fact, Some(DependencySet::new())));
    };
    *location = storage.location(machine.id, position, location)?;
    for (ordinal, step) in location.path.iter().enumerate() {
        if let DescriptorPathSegment::Case(case) = step {
            let subject = DescriptorLocation {
                root: location.root,
                path: location.path[..ordinal].to_vec(),
            };
            if !storage.case_is_established(
                machine.id,
                position,
                &crate::descriptor_results::DescriptorCasePredicate {
                    subject: subject.into(),
                    case: *case,
                },
            ) {
                return None;
            }
        }
    }
    let root_type = machine.structural_place_type(location.root)?;
    let Some(inventory) = crate::descriptor_results::DescriptorSlotKind::References
        .inventory_indexed(storage.type_index(), location.root, root_type)
    else {
        return Some((fact, None));
    };
    if inventory
        .unknown_contents
        .iter()
        .any(|opaque| location.contains(&opaque.location))
    {
        return Some((fact, None));
    }
    let mut dependencies = DependencySet::from([Dependency::ValueImage(location.clone())]);
    for mut slot in inventory
        .slots
        .into_iter()
        .filter(|slot| location.contains(slot))
    {
        slot.path.push(DescriptorPathSegment::Referent);
        let Some(backing) = storage.location(machine.id, position, &slot) else {
            return Some((fact, None));
        };
        dependencies.insert(Dependency::Referent(backing));
    }
    Some((fact, Some(dependencies)))
}

pub(super) fn introduce(
    module: &TerminalModule,
    machine: &TerminalMachine,
    storage: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    facts: impl IntoIterator<Item = Fact>,
    state: &mut Facts,
) {
    for fact in facts {
        if let Some((fact, dependencies)) = observe(module, machine, storage, position, fact) {
            state.insert_with_requirements(module, fact, dependencies);
        }
    }
}
