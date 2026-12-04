//! A condition cannot justify arithmetic needed to state that condition.
//! Form declarations before their clauses enter proof knowledge. These local
//! logical observations have no runtime representation or transferable receipt;
//! every partial computation uses the ordinary scalar goal and proof kernel.

mod checking;
mod clause_applications;
mod clauses;
mod content_projections;
mod replay;
mod scope;

use semantic_vocabulary::{ContentPlaceVersion as Version, MachineId, PlaceId, Proposition};
use std::cell::OnceCell;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{MachineContract, StructuralAccess, TerminalModule};
use terminal_semantics::content_transformations::declarations as content_guarantees;
use terminal_semantics::substitution::clauses::ClauseBindings;

use scope::{BindingError, Facts, Scope};

#[cfg(test)]
pub(crate) use checking::module;
use checking::{add_contract_root_defaults, crash_clauses, owes};
pub(crate) use replay::FormedModule;
pub use replay::{ReplayScope, prepare_replay};

pub(crate) fn contract(
    module: &TerminalModule,
    diagnostic: MachineId,
    contract: &MachineContract,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    content_guarantees::contract(module, contract).map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    })?;
    let guards: Vec<_> = crash_clauses(&contract.crash_routes)
        .chain(
            contract
                .declared_crash_routes
                .iter()
                .flat_map(|routes| crash_clauses(routes)),
        )
        .collect();
    if !owes(
        contract
            .requires
            .iter()
            .chain(&contract.source_checked_requires)
            .chain(contract.ensures.iter().map(|clause| &clause.proposition))
            .chain(
                contract
                    .outcome_specific_ensures
                    .iter()
                    .map(|clause| &clause.proposition),
            )
            .chain(guards.iter().copied()),
    ) {
        return Ok(());
    }
    let mut scope = Scope::for_signature(
        module,
        diagnostic,
        contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .copied()
            .collect(),
        &contract.structural_parameters,
        &contract.result,
        activity,
    );
    let ensures_clauses: Vec<Proposition> = contract
        .ensures
        .iter()
        .map(|clause| clause.proposition.clone())
        .collect();
    let all_clauses: Vec<Proposition> = contract
        .requires
        .iter()
        .chain(&contract.source_checked_requires)
        .chain(&ensures_clauses)
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .chain(guards.iter().copied())
        .cloned()
        .collect();
    let ordered = OnceCell::new();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if !root.result && root.access != StructuralAccess::WriteOnlyBorrow {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &all_clauses)?;
        }
    }
    scope.clauses(&contract.requires, "callable requires")?;
    // Source-checked contracts are independently retained interfaces, not an
    // additional premise that can establish the executable input contract.
    let entry = scope.facts.clone();
    scope.clauses(&contract.source_checked_requires, "source requires")?;
    scope.facts = entry.clone();
    for guard in guards {
        scope.clauses(std::slice::from_ref(guard), "crash guard")?;
        scope.facts = entry.clone();
    }
    scope.completion = true;
    let completion_clauses: Vec<Proposition> = ensures_clauses
        .iter()
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .cloned()
        .collect();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if root.result || root.access != StructuralAccess::Owned {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &completion_clauses)?;
        }
    }
    scope.clauses(&ensures_clauses, "normal ensures")?;
    let normal = scope.facts.clone();
    for clause in &contract.outcome_specific_ensures {
        scope.clauses(std::slice::from_ref(&clause.proposition), "outcome ensures")?;
        scope.facts = normal.clone();
    }
    Ok(())
}
