// Checked POSIX import contract verification and mechanism refinement.
//
// Some libSystem and glibc imports (such as `_poll` and `socket`) are only safe
// to classify with a narrow authority disposition when every selected call site
// in the program satisfies an argument contract (for example, `poll` with
// `nfds == 0` as a pure sleep, or `socket` creating an unconnected UDP socket).
// `classify_checked_calls` inspects each unclassified `NormalizedForeign` leaf
// whose locator matches a `contracts::Contract`, verifies its boundary
// signature and calling plan, then walks every selected call site in the
// abstract operation plan in lockstep with the original Terminal Psi block to
// confirm the constant argument values and fold every call site's coordinate
// into a domain-separated `CheckedSyscallArgumentContractIdentity` digest.
//
// Because the digest commits to the artifact manifest, entry machine, boundary,
// raw mechanism identity, and every verified call-site coordinate, the
// resulting policy row admits only this exact checked program closure and
// cannot be replayed against a modified call site.

// Scope boundary: this module only refines imports whose `argument_contract` is
// still `AdmittedPlan` and that the caller's supplied policy did not already
// classify. Unconstrained imports are handled by `posix_operations`.
mod contracts;
use super::{TerminalAuthorityPolicy, TerminalAuthorityPolicyRow};
use crate::{
    AdmittedBoundarySettlement, AdmittedTerminalMechanism, digest_encoder::DomainDigestEncoder,
};
pub(super) use contracts::Contract;
use semantic_vocabulary::{BoundaryMachineId, TerminalAuthorityDisposition};
use target_vocabulary::BoundarySettlementRealization;
use terminal_authority_receipts::{
    CheckedSyscallArgumentContractIdentity, NormalizedForeignTerminalMechanismIdentity,
    TerminalMechanismIdentity,
};
use terminal_psi::BoundaryMachineDeclaration;
use terminal_semantics::MachineScalarIndex;

fn verify_calls(
    contract: Contract,
    module: &terminal_psi::TerminalModule,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    declaration: &BoundaryMachineDeclaration,
    proof: &mut DomainDigestEncoder,
) -> Option<()> {
    let mut found = false;
    let mut coordinate = Vec::with_capacity(9);
    let mut current = None;
    let mut scalars = None;
    for row in calls.checked_calls(declaration.id)? {
        if current != Some(row.caller.machine) {
            current = Some(row.caller.machine);
            scalars = Some(MachineScalarIndex::new(module.machine(row.caller.machine)?));
        }
        let index = scalars.as_ref()?;
        if !row.operation.invocation_arguments().is_empty()
            || !contract.admits_arguments(
                row.arguments,
                row.original_arguments?,
                &declaration.scalar_parameters,
                |id| index.constant_value(id),
            )
        {
            return None;
        }
        found = true;
        proof.u64(row.caller.machine.get());
        proof.u64(row.block.get());
        coordinate.clear();
        row.site.encode_identity(&mut coordinate);
        proof.bytes(&coordinate);
    }
    found.then_some(())
}

fn checked_mechanism(
    contract: Contract,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    boundary: BoundaryMachineId,
    raw: NormalizedForeignTerminalMechanismIdentity,
    settlement: &AdmittedBoundarySettlement<'_>,
) -> Option<TerminalMechanismIdentity> {
    let module = artifact.semantic_module();
    let declaration = module.boundary_machine(boundary)?;
    let BoundarySettlementRealization::NormalizedForeignCall(binding) = &settlement.realization
    else {
        return None;
    };
    let locator = binding.foreign_import_locator()?;
    let plan = calls.plan();
    if plan.psi != artifact.closed_module().identity()
        || plan.boundary_machine(boundary) != Some(declaration)
        || locator.identity_digest() != raw.locator_identity()
        || binding.boundary_entry_plan.contract_commitment_digest()
            != raw.implementation_contract().as_bytes()
        || !contract.admits_signature(declaration, &binding.boundary_entry_plan)
    {
        return None;
    }
    // The receipt identifies the original program, native import and every
    // selected occurrence satisfying this contract.
    let mut proof = DomainDigestEncoder::new(contract.domain());
    proof.raw(artifact.manifest().identity().as_bytes());
    proof.u64(plan.entry.get());
    proof.u64(boundary.get());
    proof.bytes(&terminal_authority_receipts::terminal_mechanism_identity_bytes(raw.into()));
    verify_calls(contract, module, calls, declaration, &mut proof)?;
    Some(
        raw.with_checked_argument_contract(CheckedSyscallArgumentContractIdentity::from_digest(
            proof.finish(),
        ))
        .into(),
    )
}

pub(crate) fn classify_checked_calls(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    settlements: &[AdmittedBoundarySettlement<'_>],
    mechanisms: &mut [AdmittedTerminalMechanism],
    supplied: &TerminalAuthorityPolicy,
    rows: &mut Vec<TerminalAuthorityPolicyRow>,
) {
    for leaf in mechanisms {
        let TerminalMechanismIdentity::NormalizedForeign(raw) = leaf.mechanism else {
            continue;
        };
        if raw.argument_contract()
            != terminal_authority_receipts::NormalizedForeignArgumentContract::AdmittedPlan
        {
            continue;
        }
        let Some(contract) = Contract::for_import(raw) else {
            continue;
        };
        if supplied.classify(leaf.mechanism).is_ok() {
            continue;
        }
        if let Some(checked) = settlements
            .iter()
            .find(|settlement| settlement.boundary == leaf.boundary)
            .and_then(|settlement| {
                checked_mechanism(contract, artifact, calls, leaf.boundary, raw, settlement)
            })
        {
            leaf.mechanism = checked;
            rows.push(TerminalAuthorityPolicyRow::new(
                checked,
                TerminalAuthorityDisposition::from_classes(contract.classes().iter().copied()),
            ));
        }
    }
}
