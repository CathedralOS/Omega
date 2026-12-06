/*
    Evidence forwardings bound to the exact machine, state, and source
    conformance they name.

    Forwardings are recorded by root index and state name while machines
    lower; once every state has a symbol they bind to it, and a source that
    is not an incoming `requires` binding resolves to the named
    implementation it names.
*/

use crate::source_resolved::SymbolResolvedTrees;

pub(crate) fn bind_evidence_forwarding_owners(
    program: &mut SymbolResolvedTrees,
    first_forwarding: usize,
) {
    if program.evidence_forwardings.len() <= first_forwarding {
        return;
    }
    let named_implementations = program
        .conformances
        .iter()
        .filter_map(|conformance| {
            conformance
                .alias
                .as_ref()
                .map(|alias| (alias.as_str().to_owned(), conformance.symbol))
        })
        .collect::<Vec<_>>();
    let resolved: Vec<_> = program.evidence_forwardings[first_forwarding..]
        .iter()
        .map(|forwarding| {
            let mut machine_symbol = forwarding.machine_symbol;
            let mut state_symbol = forwarding.state_symbol;
            if let Some(machine) = program.machines.iter().nth(forwarding.machine_root_index)
                && let Some(state_handle) = program
                    .machine_state_handles(machine.states)
                    .iter()
                    .find(|&&handle| {
                        program.machine_state(handle).name.as_str()
                            == forwarding.state_name.as_str()
                    })
            {
                machine_symbol = machine.symbol;
                state_symbol = program.machine_state(*state_handle).symbol;
            }
            let is_incoming = program
                .machine(machine_symbol)
                .into_iter()
                .flat_map(|machine| program.machine_contracts(machine))
                .any(|contract| {
                    contract.kind
                        == crate::source_resolved::signature::SignatureContractKind::Requires
                        && contract
                            .binding
                            .as_ref()
                            .is_some_and(|binding| binding.as_str() == forwarding.source.as_str())
                });
            let source_conformance = if is_incoming {
                forwarding.source_conformance
            } else {
                named_implementations.iter().find_map(|(alias, symbol)| {
                    (alias == forwarding.source.as_str()).then_some(*symbol)
                })
            };
            (machine_symbol, state_symbol, source_conformance)
        })
        .collect();
    for (forwarding, (machine_symbol, state_symbol, source_conformance)) in program
        .evidence_forwardings[first_forwarding..]
        .iter_mut()
        .zip(resolved)
    {
        forwarding.machine_symbol = machine_symbol;
        forwarding.state_symbol = state_symbol;
        forwarding.source_conformance = source_conformance;
    }
}
