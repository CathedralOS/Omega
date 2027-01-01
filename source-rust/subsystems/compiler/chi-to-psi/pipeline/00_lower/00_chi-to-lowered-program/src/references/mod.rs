// Publishes reference origins, lifetime dispositions, and borrowed-default
// obligations on the lowered program across three ordered passes:
// 1. `results`: derives returned-reference source mappings, mints narrower
//    retained call loans and edge-reborrow successor loans, and fills each
//    loan's immediate lender column from the shared descriptor closure.
// 2. `ends`: turns the descriptor lifetime frontier into explicit
//    `ReleaseReference` operations after last use and relocates any preceding
//    obligations or collection contracts past the inserted releases.
// 3. `default_obligations`: installs `DataDomain` obligations and resolved
//    backing storage contents so every write through a borrow preserves the
//    lent storage's default domains.
//
// Scope boundary: these passes publish contracts, source-coordinate mappings,
// and explicit release sites only — they never grant loan authority or waive
// proof obligations. Stage 06 reconstructs loan formation, completion, and
// every domain obligation independently.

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
        detail: Box::from(detail),
        obligation: None,
    }
}

#[cfg(test)]
pub(super) fn empty_machine(id: MachineId) -> terminal_psi::TerminalMachine {
    terminal_psi::TerminalMachine {
        call_formations: Default::default(),
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
        assembly_verbatim: false,
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: semantic_vocabulary::BlockId::new(1).unwrap(),
        blocks: Default::default(),
        contract: terminal_psi::MachineContract::empty(
            semantic_vocabulary::ContractId::new(id.get()).unwrap(),
        ),
    }
}
