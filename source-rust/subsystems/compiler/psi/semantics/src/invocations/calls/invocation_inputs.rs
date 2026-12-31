// Rejects external invocations with empty erased-input lanes whenever the target machine declares membership, evidence, or erased proof requirements.

use semantic_vocabulary::MachineId;
use terminal_psi::{EvidenceContractLaneKind, TerminalModule};

pub fn validate_empty_erased_invocation_inputs(
    module: &TerminalModule,
    target: MachineId,
) -> Result<(), &'static str> {
    let mut targets = module
        .machines
        .iter()
        .enumerate()
        .filter(|(_, machine)| machine.id == target);
    let (machine_slot, machine) = targets
        .next()
        .ok_or("empty erased invocation target is absent")?;
    if targets.next().is_some() {
        return Err("empty erased invocation target is ambiguous");
    }
    if !machine.contract.membership_requires.is_empty() {
        return Err(
            "external invocation supplied no evidence of the required input domain memberships",
        );
    }
    if module.proofs.evidence_contract_lanes.iter().any(|lane| {
        lane.owner == terminal_psi::EvidenceCallableOwner::Machine(target)
            && lane.kind == EvidenceContractLaneKind::Requires
    }) {
        return Err("empty erased actual lane cannot supply declared requires evidence");
    }
    if !machine.contract.erased_scalar_formals.is_empty()
        || !machine.contract.erased_proof_formals.is_empty()
    {
        return Err("empty erased actual lane cannot supply declared proof formals");
    }
    let body =
        crate::module_analyses::body_cursor::MachineBodyRef::from_module(module, machine_slot);
    let mut entries = (0..body.len()).filter(|&slot| body.block_id(slot) == machine.entry);
    let entry_slot = entries
        .next()
        .ok_or("empty erased invocation has no exact entry block")?;
    if entries.next().is_some() {
        return Err("empty erased invocation entry block is ambiguous");
    }
    if !body.block_erased_scalar_formals(entry_slot).is_empty()
        || !body.block_erased_proof_formals(entry_slot).is_empty()
    {
        return Err("empty erased actual lane cannot supply entry proof formals");
    }
    Ok(())
}
