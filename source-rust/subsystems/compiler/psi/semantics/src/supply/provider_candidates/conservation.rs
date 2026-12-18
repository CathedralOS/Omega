// Support file for `provider_candidates`: verifies that a provider candidate
// promises the boundary's declared content-conservation equations in its own
// formal place namespace and proves them over its normal returns.
use semantic_vocabulary::{CanonicalStructuralPathSegment, PlaceId, Proposition};
use terminal_psi::{
    BoundaryContentGuarantee, BoundaryMachineDeclaration, ProviderCandidateConformance,
    TerminalMachine, TerminalModule,
};

use crate::content_transformations::{declarations, forwarding};

/// A candidate's declared guarantee is in its own formal namespace. Check the
/// required equation there, then replay the owned input and each actual return.
pub fn verify(
    module: &TerminalModule,
    candidate: &ProviderCandidateConformance,
) -> Result<(), &'static str> {
    if let Some(machine) = match_declared_guarantees(module, candidate)? {
        forwarding::checked_returns(module, machine).map_err(|refusal| refusal.detail)?;
    }
    Ok(())
}

/// Match a provider's promised equations to the boundary's formal places.
/// A module receiver checks the returned machine's actual returns alongside every other body.
pub(crate) fn match_declared_guarantees<'m>(
    module: &'m TerminalModule,
    candidate: &ProviderCandidateConformance,
) -> Result<Option<&'m TerminalMachine>, &'static str> {
    let boundary = module
        .boundary_machine(candidate.boundary)
        .ok_or("content provider requirement is missing")?;
    if boundary.content_guarantees.is_empty()
        || !boundary
            .content_guarantees
            .iter()
            .any(|row| matches!(row, BoundaryContentGuarantee::Conservation(_)))
    {
        return Ok(None);
    }
    let machine = module
        .machine(candidate.candidate)
        .ok_or("content provider body is missing")?;
    declarations::boundary(module, boundary)?;
    let substitution = formal_places(boundary, machine, candidate)?;
    for row in &boundary.content_guarantees {
        let BoundaryContentGuarantee::Conservation(report) = row else {
            continue;
        };
        let required = crate::substitution::substitute_proposition_structural_places_with(
            &Proposition::ContentConservation(report.conservation.clone()),
            &|place| {
                substitution
                    .binary_search_by_key(&place, |(formal, _)| *formal)
                    .ok()
                    .map(|index| &substitution[index].1)
            },
        )?;
        if !machine
            .ensures
            .iter()
            .any(|clause| clause.proposition == required)
        {
            return Err("selected provider does not promise the exact declared content equation");
        }
    }
    Ok(Some(machine))
}

type FormalPlace = (PlaceId, (PlaceId, Vec<CanonicalStructuralPathSegment>));

fn formal_places(
    boundary: &BoundaryMachineDeclaration,
    body: &TerminalMachine,
    candidate: &ProviderCandidateConformance,
) -> Result<Vec<FormalPlace>, &'static str> {
    let inputs = &boundary.structural_parameters;
    if candidate.refinement.positional_parameters.len() != inputs.len()
        || body.structural_parameters.len() != inputs.len()
    {
        return Err("content provider mapping does not cover its structural parameters");
    }
    let mut places = Vec::with_capacity(inputs.len() + 1);
    let mut strictly_increasing = true;
    for (index, row) in candidate
        .refinement
        .positional_parameters
        .iter()
        .enumerate()
    {
        // Checked satisfies clauses match the authored parameter order. A
        // serialized permutation cannot change which input the provider owes.
        if row.boundary_index as usize != index || row.candidate_index as usize != index {
            return Err("content provider mapping changes a declared structural parameter");
        }
        let actual = &body.structural_parameters[index];
        if actual.structural_type != inputs[index].structural_type
            || actual.position != inputs[index].position
        {
            return Err("content provider input differs from the required carrier or position");
        }
        if let Some((previous, _)) = places.last() {
            strictly_increasing &= *previous < inputs[index].place;
        }
        places.push((inputs[index].place, (actual.place, Vec::new())));
    }
    let (formal, carrier) = boundary
        .structural_contract_result()
        .ok_or("content provider has no structural result")?;
    let actual = body
        .result
        .structural()
        .filter(|result| result.structural_type == carrier)
        .ok_or("content provider result has a different carrier")?;
    if let Some((previous, _)) = places.last() {
        strictly_increasing &= *previous < formal;
    }
    places.push((formal, (actual.place, Vec::new())));
    if !strictly_increasing && places.len() > 1 {
        places.sort_unstable_by_key(|(formal, _)| *formal);
        if places.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("content provider repeats a declared structural place");
        }
    }
    Ok(places)
}
