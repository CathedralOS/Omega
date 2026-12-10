use semantic_vocabulary::{StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    StructuralDomainDeclaration, StructuralPathQualification, StructuralTypeDeclaration,
};

pub fn present_structural_memberships<'types, 'domains>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    domains: impl Iterator<Item = &'domains StructuralDomainDeclaration> + Clone,
    destination: StructuralTypeId,
    whole: &mut Vec<StructuralDomainId>,
    projected: &mut Vec<StructuralPathQualification>,
) -> Result<(), &'static str> {
    present_structural_membership_contract(
        types,
        domains,
        destination,
        whole,
        projected,
        &mut Vec::new(),
    )
}

pub(crate) fn present_structural_membership_contract<'types, 'domains>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    domains: impl Iterator<Item = &'domains StructuralDomainDeclaration> + Clone,
    destination: StructuralTypeId,
    whole: &mut Vec<StructuralDomainId>,
    projected: &mut Vec<StructuralPathQualification>,
    additional_input: &mut Vec<StructuralPathQualification>,
) -> Result<(), &'static str> {
    if whole.is_empty() && projected.is_empty() && additional_input.is_empty() {
        return Ok(());
    }
    let present = |domain: StructuralDomainId, carrier: StructuralTypeId| {
        let source = domains
            .clone()
            .find(|row| row.id == domain)
            .ok_or("membership presentation has no source domain")?;
        if source.carrier == carrier {
            return Ok(domain);
        }
        if crate::borrowed_referent_presentation(types.clone(), source.carrier, carrier)
            != Some(crate::BorrowedReferentPresentation::Unchanged)
        {
            return Err("membership presentation changes its observed carrier");
        }
        let mut matches = domains.clone().filter(|row| {
            row.carrier == carrier
                && row.semantic_domain == source.semantic_domain
                && same_presented_theory(domains.clone(), source, row)
        });
        let destination = matches
            .next()
            .ok_or("membership presentation has no identical destination theory")?;
        if matches.next().is_some() {
            return Err("membership presentation has ambiguous destination theories");
        }
        Ok(destination.id)
    };
    for domain in whole.iter_mut() {
        *domain = present(*domain, destination)?;
    }
    for row in projected.iter_mut().chain(additional_input.iter_mut()) {
        let carrier = crate::qualification_path_carrier(types.clone(), destination, &row.path)
            .ok_or("membership presentation has no destination path carrier")?;
        row.domain = present(row.domain, carrier)?;
    }
    if whole.len() > 1 {
        whole.sort_unstable();
        whole.dedup();
    }
    if projected.len() > 1 {
        projected.sort_unstable();
        projected.dedup();
    }
    if additional_input.len() > 1 {
        additional_input.sort_unstable();
        additional_input.dedup();
    }
    Ok(())
}

fn domains_have_same_local_theory<'a>(
    source: &'a StructuralDomainDeclaration,
    destination: &StructuralDomainDeclaration,
) -> Option<&'a [semantic_vocabulary::DomainSemanticId]> {
    if source.semantic_domain != destination.semantic_domain
        || source.complete_predicate_theory != destination.complete_predicate_theory
        || source.predicate != destination.predicate
        || source.content_projection != destination.content_projection
        || source.byte_predicate != destination.byte_predicate
        || source.establishment_routes != destination.establishment_routes
        || source.access_policy != destination.access_policy
    {
        return None;
    }
    let (Some(source_required), Some(destination_required)) = (
        &source.required_memberships,
        &destination.required_memberships,
    ) else {
        return None;
    };
    if source_required != destination_required
        || !source_required.windows(2).all(|pair| pair[0] < pair[1])
    {
        return None;
    }
    Some(source_required.as_slice())
}

fn same_presented_theory<'domains>(
    domains: impl Iterator<Item = &'domains StructuralDomainDeclaration> + Clone,
    source: &'domains StructuralDomainDeclaration,
    destination: &'domains StructuralDomainDeclaration,
) -> bool {
    let Some(root_required) = domains_have_same_local_theory(source, destination) else {
        return false;
    };
    let resolve = |semantic_domain, carrier| {
        let mut matches = domains
            .clone()
            .filter(|row| row.semantic_domain == semantic_domain && row.carrier == carrier);
        let row = matches.next()?;
        matches.next().is_none().then_some(row)
    };
    if resolve(source.semantic_domain, source.carrier).map(|row| row.id) != Some(source.id)
        || resolve(destination.semantic_domain, destination.carrier).map(|row| row.id)
            != Some(destination.id)
    {
        return false;
    }
    if root_required.is_empty() {
        return true;
    }
    let mut pending = Vec::with_capacity(root_required.len() + 1);
    pending.push((source, destination, true));
    for required in root_required.iter().rev() {
        let Some(source_parent) = resolve(*required, source.carrier) else {
            return false;
        };
        let Some(destination_parent) = resolve(*required, destination.carrier) else {
            return false;
        };
        pending.push((source_parent, destination_parent, false));
    }
    let mut active = vec![source.id];
    let mut visited = Vec::new();
    while let Some((source, destination, completed)) = pending.pop() {
        if completed {
            if active.pop() != Some(source.id) {
                return false;
            }
            visited.push(source.id);
            continue;
        }
        if active.contains(&source.id) {
            return false;
        }
        if visited.contains(&source.id) {
            continue;
        }
        let Some(source_required) = domains_have_same_local_theory(source, destination) else {
            return false;
        };
        active.push(source.id);
        pending.push((source, destination, true));
        for required in source_required.iter().rev() {
            let Some(source_parent) = resolve(*required, source.carrier) else {
                return false;
            };
            let Some(destination_parent) = resolve(*required, destination.carrier) else {
                return false;
            };
            pending.push((source_parent, destination_parent, false));
        }
    }
    true
}
