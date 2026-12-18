// Records Tarjan-SCC recursive call evidence in `ProofApplicationScope` for discharged, strictly ranked proof callables while preserving original call ordinals.

/// Only discharged, strictly ranked bodies may supply new recursive evidence.
/// A call leaving its SCC still owes the ordinary callee contract.
pub(super) fn record_ranked_calls(
    scope: &mut terminal_psi::ProofApplicationScope,
    mut ranked: Vec<terminal_psi::ProofDeclarationId>,
) -> Result<(), &'static str> {
    use crate::control_flow::csr_scc::CsrGraph;
    use terminal_psi::{
        ProofCheckedRecursiveCall, ProofCheckedRecursiveComponent, ProofDeclarationId,
    };

    // Declaration coordinates are one-based. Headers were checked unique and
    // in range above. Keep existing components and their evidence untouched.
    let count = scope.declarations.len() + 1;
    let mut recorded = vec![false; count];
    for (_, component) in scope.recursive_components.iter() {
        for member in scope
            .recursive_members
            .span(component.members)
            .ok_or("invalid recursive member span")?
        {
            *recorded
                .get_mut(member.0 as usize)
                .ok_or("invalid recursive declaration")? = true;
        }
    }
    ranked.retain(|declaration| !recorded[declaration.0 as usize]);
    if ranked.is_empty() {
        return Ok(());
    }
    let mut node_of = vec![None; count];
    for (node, declaration) in ranked.iter().enumerate() {
        node_of[declaration.0 as usize] = Some(node);
    }

    // Match the wire validator's first machine-or-state match, including
    // owners outside this ranked set. Never redirect an unranked owner's call.
    let mut owners = vec![None; count];
    for (_, row) in scope.plan.machines.iter() {
        let states = scope
            .plan
            .symbols
            .span(row.states)
            .ok_or("invalid ranked state span")?;
        for symbol in std::iter::once(&row.machine).chain(states) {
            owners
                .get_mut(symbol.0 as usize)
                .ok_or("invalid ranked call symbol")?
                .get_or_insert(row.machine);
        }
    }
    let mut summaries = vec![None; ranked.len()];
    for (_, row) in scope.calls.machines().iter() {
        if let Some(&Some(node)) = node_of.get(row.machine.0 as usize) {
            summaries[node].get_or_insert(row.calls);
        }
    }

    // Source order and stable CSR scatter keep ordinals aligned even when
    // parallel calls have different evidence or skip an external call.
    let mut edges = Vec::new();
    let mut ordinals = Vec::new();
    for (source, summary) in summaries.into_iter().enumerate() {
        let Some(summary) = summary else { continue };
        let calls = scope
            .calls
            .calls
            .span(summary)
            .ok_or("invalid ranked call span")?;
        for (ordinal, edge) in calls.iter().enumerate() {
            let Some(&Some(ProofDeclarationId(owner))) = owners.get(edge.callee.0 as usize) else {
                continue;
            };
            if let Some(&Some(target)) = node_of.get(owner as usize) {
                edges.push((source, target));
                ordinals.push(u32::try_from(ordinal).map_err(|_| "invalid ranked call ordinal")?);
            }
        }
    }
    if edges.is_empty() {
        return Ok(());
    }
    let graph = CsrGraph::from_edges(ranked.len(), &edges).ok_or("invalid ranked call graph")?;
    let ranked = ranked.as_slice();
    let mut internal = vec![false; ranked.len()];
    graph.tarjan_scc(|nodes| {
        for &node in nodes {
            internal[node as usize] = true;
        }
        let members = scope
            .recursive_members
            .insert_many(nodes.iter().map(|&node| ranked[node as usize]));
        let calls = scope
            .recursive_calls
            .insert_many(nodes.iter().flat_map(|&node| {
                let source = node as usize;
                graph
                    .neighbors(source)
                    .iter()
                    .zip(&ordinals[graph.row(source)])
                    .filter(|&(&target, _)| internal[target as usize])
                    .map(move |(&target, &call_ordinal)| ProofCheckedRecursiveCall {
                        caller: ranked[source],
                        call_ordinal,
                        callee: ranked[target as usize],
                    })
            }));
        scope
            .recursive_components
            .insert(ProofCheckedRecursiveComponent { members, calls });
        for &node in nodes {
            internal[node as usize] = false;
        }
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{ProofApplicationScope, ProofDeclarationId};

    #[test]
    fn recursive_evidence_is_local_to_each_cycle_and_keeps_original_call_ordinals() {
        fn empty_row<Row: Default>(_: &arena::Arena<Row>) -> Row {
            Row::default()
        }
        let mut scope = ProofApplicationScope::default();
        scope
            .declarations
            .insert_many((1..=6).map(|_| Default::default()));
        for (caller, targets) in [
            (1, &[5, 6, 3, 2][..]),
            (2, &[1]),
            (3, &[3]),
            (4, &[1]),
            (5, &[1]),
        ] {
            let mut plan = empty_row(&scope.plan.machines);
            plan.machine = ProofDeclarationId(caller);
            if caller == 2 {
                plan.states = scope.plan.symbols.insert_many([ProofDeclarationId(6)]);
            }
            scope.plan.machines.insert(plan);
            let mut row = empty_row(scope.calls.machines());
            row.machine = ProofDeclarationId(caller);
            let mut call = empty_row(&scope.calls.calls);
            row.calls = scope.calls.calls.insert_many(targets.iter().map(|&callee| {
                call.callee = ProofDeclarationId(callee);
                call.clone()
            }));
            scope.calls.insert_machine(row);
        }
        // 5 is unranked, 6 is a state of 2. The bridge 1 -> 3 and the
        // incoming tail 4 -> 1 cannot become recursive evidence.
        let ranked = (1..=4).map(ProofDeclarationId).collect::<Vec<_>>();
        record_ranked_calls(&mut scope, ranked.clone()).unwrap();
        record_ranked_calls(&mut scope, ranked).unwrap();
        assert_eq!(scope.recursive_components.len(), 2);
        let mut calls = Vec::new();
        for (_, component) in scope.recursive_components.iter() {
            let members = scope.recursive_members.span(component.members).unwrap();
            for call in scope.recursive_calls.span(component.calls).unwrap() {
                assert!(members.contains(&call.caller) && members.contains(&call.callee));
                calls.push((call.caller.0, call.call_ordinal, call.callee.0));
            }
        }
        calls.sort_unstable();
        assert_eq!(calls, [(1, 1, 2), (1, 3, 2), (2, 0, 1), (3, 0, 3)]);
        assert_eq!(scope.recursive_members.len(), 3);
    }
}
