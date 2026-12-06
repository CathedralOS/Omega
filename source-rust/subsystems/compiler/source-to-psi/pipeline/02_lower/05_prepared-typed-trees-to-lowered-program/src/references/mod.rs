//! Preserve reference lifetimes, returned origins and borrowed defaults in the lowered program.

pub(crate) mod default_obligations;
pub(crate) mod ends;
pub(crate) mod results;

use semantic_vocabulary::MachineId;
use terminal_check_tables::{Construct, Refusal, RefusalReason, RefusalSite};

pub(super) fn identity(machine: MachineId, detail: &'static str) -> Refusal {
    identity_at(machine, Construct::Machine, detail)
}

pub(super) fn identity_at(
    machine: MachineId,
    concerns: Construct,
    detail: &'static str,
) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: detail.to_owned(),
        obligation: None,
    }
}

#[cfg(test)]
pub(super) fn empty_machine(id: MachineId) -> terminal_psi::TerminalMachine {
    terminal_psi::TerminalMachine {
        call_formations: Vec::new(),
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        entry: semantic_vocabulary::BlockId::new(1).unwrap(),
        blocks: Vec::new(),
        contract: terminal_psi::MachineContract::empty(
            semantic_vocabulary::ContractId::new(id.get()).unwrap(),
        ),
    }
}
