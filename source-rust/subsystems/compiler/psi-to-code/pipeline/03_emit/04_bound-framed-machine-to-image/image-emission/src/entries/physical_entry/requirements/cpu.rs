// Verifies that every installed interrupt scope has an actual x86-64 `InterruptReturn` private
// entry transition with canonical geometry, and derives `InstalledPhysicalCpuRequirement`.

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
    // Track covered scopes in a single inline u64 bitmask up to 64 scopes before spilling to a Vec.
    let mut observed_inline = 0u64;
    let mut observed_words = if scopes.len() > u64::BITS as usize {
        vec![0u64; scopes.len().div_ceil(u64::BITS as usize)]
    } else {
        Vec::new()
    };
    let mut remaining = scopes.len();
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
                if observed_words.is_empty() {
                    let bit = 1u64 << index;
                    if observed_inline & bit == 0 {
                        observed_inline |= bit;
                        remaining -= 1;
                    }
                } else {
                    let word = &mut observed_words[index >> 6];
                    let bit = 1u64 << (index & 63);
                    if *word & bit == 0 {
                        *word |= bit;
                        remaining -= 1;
                    }
                }
            }
        }
    }
    if remaining != 0 {
        return Err(invalid(
            "installed CPU requirement has no actual entry transition",
        ));
    }
    Ok(Some(
        InstalledPhysicalCpuRequirement::X86LongModeCpl0WithoutCet,
    ))
}
