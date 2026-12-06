use crate::ObjectArtifact;
use diagnostics::Diagnostic;
use semantic_vocabulary::{MachineId, OperationId};

use physical_recipes::physical_entry::InstalledPhysicalCpuRequirement;

pub(super) fn derive(
    artifact: &ObjectArtifact,
    scopes: &[(MachineId, OperationId)],
) -> Result<Option<InstalledPhysicalCpuRequirement>, Diagnostic> {
    if scopes.is_empty() {
        return Ok(None);
    }
    let invalid = super::super::invalid;
    if artifact.target().architecture != target::Architecture::X86_64 {
        return Err(invalid(
            "installed physical CPU requirements have no supported transition",
        ));
    }
    let mut observed = vec![false; scopes.len()];
    for private in artifact.private_functions() {
        let Some(bridge) = &private.entry_bridge else {
            continue;
        };
        let Some(plan) = bridge.installed_interrupt() else {
            continue;
        };
        let execution = private
            .body
            .installed_entry_execution()
            .ok_or_else(|| invalid("installed CPU transition has no admitted parent execution"))?;
        let operation = (execution.scope().machine(), execution.scope().operation());
        let Ok(index) = scopes.binary_search(&operation) else {
            continue;
        };
        if bridge.request().target != artifact.target()
            || private.body.psi() != artifact.psi()
            || private.body.target() != artifact.target()
            || bridge.request().inbound.call.entry_control
                != calling_conventions::EntryControl::InterruptReturn
            || !plan.has_canonical_geometry()
        {
            return Err(invalid(
                "installed CPU transition changed its physical owner or protocol",
            ));
        }
        match plan.protocol {
            runtime_abi::static_interrupts::InstalledInterruptProtocol::Acknowledgement
            | runtime_abi::static_interrupts::InstalledInterruptProtocol::FatalContext { .. } => {
                observed[index] = true;
            }
        }
    }
    if observed.iter().any(|present| !present) {
        return Err(invalid(
            "installed CPU requirement has no actual entry transition",
        ));
    }
    Ok(Some(
        InstalledPhysicalCpuRequirement::X86LongModeCpl0WithoutCet,
    ))
}
