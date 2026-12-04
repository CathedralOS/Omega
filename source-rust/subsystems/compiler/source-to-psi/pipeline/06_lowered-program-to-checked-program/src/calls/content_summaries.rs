/*
A caller in the same package may rely on the content a private helper's body
conserves, not only on the conservation law its author wrote. For example, a
machine that hands both halves of an interval to its nested state

    machine forward(left: Region in Held, right: Region in Held) -> Pair
    ensures |proof|::Identity::<…>(separate(Held::content(old(@left)), …), …)
    {
        transition { _ -> carry(left, right) }
        machine carry(left: Region in Held, right: Region in Held) -> Pair
        { Pair { left: left, right: right } }
    }

writes no law on `carry`. Without one, the law proof of `forward` cannot
follow the content into the call and refuses it. `carry`'s body returns its
two inputs as the two fields of its result, so its content is conserved.

state_contracts.md, "Local call summaries": an exact checked call inside the
same verification unit may use checked body-derived facts. This pass gives
such a machine the conservation law its body proves, as one more `ensures`
clause, the way `result_summaries` adds a scalar result summary. The same
machines qualify (`Elaboration::local_results`: private machines whose bodies
this compilation reads), so a public machine keeps its written contract.

Only one law is proposed for each content projection: every owned input that
carries the projection, on the left, against every place of the result that
carries it, on the right. The semantic checker proves the proposal against
the body exactly as it proves an authored law (`checked_returns`). A proposal
it refuses is not added, and nothing about the machine changes; a caller
that needs the content then fails as it did before. Callees are summarized
first, so a summary may compose the summaries of the machines it calls.
*/

use semantic_vocabulary::{
    ContentConservation, ContentPlaceVersion, ContentStructuralPlace, ContentTerm, EdgeId,
    ObligationId, PlaceId, Proposition,
};
use terminal_check_tables::{Checked, program::Elaboration};
use terminal_psi::{
    ContractClause, InvocationReturnValue, StructuralAccess, StructuralDomainDeclaration,
    StructuralPathSegment, TerminalMachine, TerminalModule,
};

/// Adds a proved conservation law to each private machine whose body conserves
/// content from its owned inputs into its result and that states no law of its own.
///
/// This runs before the structural qualifications are validated, because a
/// summarized body that rebuilds its pieces casts them under the summary.
pub(crate) fn infer(elaboration: &mut Elaboration) -> Checked<()> {
    if elaboration.local_results.is_empty() {
        return Ok(());
    }
    for id in crate::result_summaries::callees_first(elaboration)? {
        let Some(machine) = elaboration
            .module
            .machines
            .iter()
            .find(|machine| machine.id == id)
        else {
            continue;
        };
        for (law, exits) in propose(&elaboration.module, machine) {
            crate::result_summaries::publish(
                elaboration,
                crate::result_summaries::ResultProposal::new(
                    id,
                    Proposition::ContentConservation(law),
                    exits,
                ),
            )?;
        }
    }
    Ok(())
}

fn propose(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Vec<(ContentConservation, Vec<EdgeId>)> {
    let Some(result) = machine.result.structural() else {
        return Vec::new();
    };
    let exits = machine
        .blocks
        .iter()
        .filter_map(|block| InvocationReturnValue::at(&block.terminator))
        .map(|(edge, _)| edge)
        .collect::<Vec<_>>();
    if exits.is_empty() {
        return Vec::new();
    }
    let mut proposals = Vec::new();
    for domain in &module.types.structural_domains {
        let Some(owner) = &domain.content_projection else {
            continue;
        };
        // A written law over this projection is the machine's whole contract
        // for it; a summary never adds a second equation beside it.
        let stated = machine.ensures.iter().any(|clause| {
            let Proposition::ContentConservation(law) = &clause.proposition else {
                return false;
            };
            let mut names = false;
            let _ = law.try_for_each_projection(|projection, _| {
                names |= projection == owner.identity;
                Ok::<(), ()>(())
            });
            names
        });
        if stated {
            continue;
        }
        let inputs = machine
            .structural_parameters
            .iter()
            .filter(|formal| {
                formal.access == StructuralAccess::Owned
                    && formal.structural_type == domain.carrier
                    && formal.qualifications.contains(&domain.id)
            })
            .map(|formal| place(formal.place, ContentPlaceVersion::Entry, Vec::new()))
            .collect::<Vec<_>>();
        let Some(outputs) = outputs(module, domain, result) else {
            continue;
        };
        if inputs.is_empty() || outputs.is_empty() {
            continue;
        }
        let term = |places: Vec<ContentStructuralPlace>| {
            let mut terms = places
                .into_iter()
                .map(|subject| ContentTerm::Projection {
                    projection: owner.identity,
                    subject,
                })
                .collect::<Vec<_>>();
            if terms.len() == 1 {
                terms.pop()
            } else {
                ContentTerm::separate(terms).ok()
            }
        };
        let (Some(left), Some(right)) = (term(inputs), term(outputs)) else {
            continue;
        };
        let law = ContentConservation::new(owner.algebra.clone(), left, right);
        let mut candidate = machine.clone();
        candidate.contract.ensures.push(ContractClause {
            obligation: ObligationId::new(1).expect("nonzero diagnostic identity"),
            proposition: Proposition::ContentConservation(law.clone()),
        });
        if terminal_semantics::content_transformations::forwarding::checked_returns(
            module, &candidate,
        )
        .is_ok()
        {
            proposals.push((law, exits.clone()));
        }
    }
    proposals
}

/// The places of the declared result that carry `domain`: the whole result,
/// or each field whose declared type does. A field reached through a case or
/// an index has no single static place, so such a result gets no summary.
fn outputs(
    module: &TerminalModule,
    domain: &StructuralDomainDeclaration,
    result: &terminal_psi::StructuralResultDeclaration,
) -> Option<Vec<ContentStructuralPlace>> {
    let mut places = Vec::new();
    if result.qualifications.contains(&domain.id) {
        if result.structural_type != domain.carrier {
            return None;
        }
        places.push(place(
            result.place,
            ContentPlaceVersion::Current,
            Vec::new(),
        ));
    }
    for qualification in &result.projected_qualifications {
        if qualification.domain != domain.id {
            continue;
        }
        if !qualification
            .path
            .iter()
            .all(|step| matches!(step, StructuralPathSegment::Field(_)))
        {
            return None;
        }
        let segments = terminal_semantics::content_transformations::content_path(
            module.types.structural_types.iter(),
            &module.identities,
            result.structural_type,
            &qualification.path,
        )?;
        places.push(place(result.place, ContentPlaceVersion::Current, segments));
    }
    Some(places)
}

fn place(
    root: PlaceId,
    version: ContentPlaceVersion,
    segments: Vec<semantic_vocabulary::ContentPlaceSegment>,
) -> ContentStructuralPlace {
    ContentStructuralPlace {
        root,
        version,
        segments,
    }
}
