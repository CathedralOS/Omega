// Entry point for projected callable-invocation collection over lowered bodies.
// `projected_invocations` runs `call_collector::CallCollector` across a body
// and records every `ProjectedParameter` path where a private body invokes a
// callable stored inside a formal record (including an opened package field).
// `union_services` deduplicates `ServiceReachId` lists during collection.

// Scope boundary: this module only extracts static projected-parameter call
// paths and direct service references from lowered `Body` trees; resolving
// dynamic callable values and enforcing service-reach ceilings belong to
// Stage 06.

use crate::publication::identity as foreign;
use crate::publication::reach::SourceInvocation as Invocation;
use semantic_vocabulary::{MachineId, ServiceReachId};
use terminal_check_tables::Checked;

mod call_collector;

/// Preserve the selected field path when a private body invokes a callable
/// through a formal record, including a field of an opened package.
pub(crate) fn projected_invocations(
    machine: MachineId,
    signature: &crate::body::Signature,
    body: &crate::body::Body,
    records: &arena::IdTable<semantic_vocabulary::StructuralTypeId, crate::body::RecordType>,
    callables: &crate::callables::CallableNamespace,
    invocations: &mut Vec<terminal_psi::TerminalCallableInvocation>,
) -> Checked<()> {
    let calls =
        call_collector::CallCollector::for_body(machine, signature, body, records, callables)?;
    for selection in calls
        .sites
        .iter()
        .flat_map(|site| &site.selected_parameters)
    {
        if let Invocation::ProjectedParameter { parameter, path } = selection
            .invocation(&[], false)
            .ok_or_else(|| foreign(machine, "the selected reference has no callable value"))?
        {
            invocations.push(
                terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path },
            );
        }
    }
    Ok(())
}

pub(super) fn union_services(target: &mut Vec<ServiceReachId>, additions: &[ServiceReachId]) {
    for &service in additions {
        if !target.contains(&service) {
            target.push(service);
        }
    }
}
