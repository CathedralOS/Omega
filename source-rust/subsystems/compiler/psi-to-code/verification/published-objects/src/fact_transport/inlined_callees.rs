use super::{
    FactTransportAuditReport, FactTransportViolation, lookup_legalized_function, sort_if_needed,
};
use legalized_operations::{LegalizedOperationPlan, LegalizedScalarInstructionKind};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::MachineId;

pub(super) fn verify_inlined_callee_records(
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    report: &mut FactTransportAuditReport,
) -> Vec<(MachineId, MachineId)> {
    let records = selected_plan.contracts.inlined_callees();
    if records.is_empty() {
        return Vec::new();
    }
    let mut verified_edges = Vec::with_capacity(records.len());
    for record in records {
        let backed_by_legalized_call = lookup_legalized_function(legalized_plan, record.caller)
            .is_some_and(|caller_function| {
                caller_function.instructions().any(|instruction| {
                    instruction.operation == record.call_operation
                        && matches!(
                            &instruction.kind,
                            LegalizedScalarInstructionKind::Call(call)
                                if call.target.machine() == Some(record.callee)
                                    && matches!(
                                        call.source,
                                        legalized_operations::NativeCallOrigin::Authored
                                    )
                                    && call.suspension_crossing.is_none()
                        )
                })
            });
        if backed_by_legalized_call {
            verified_edges.push((record.callee, record.caller));
        } else {
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: record.callee,
                    detail: format!(
                        "inlined callee record from caller {:?} at {:?} has no matching legalized call site",
                        record.caller, record.call_operation
                    ),
                });
        }
    }
    sort_if_needed(&mut verified_edges);
    verified_edges.dedup();
    verified_edges
}

fn is_closed_world_internal_body(
    selected_plan: &SelectedInstructionPlan,
    machine: MachineId,
) -> bool {
    let contracts = &selected_plan.contracts;
    machine != selected_plan.entry
        && !contracts.requires_entry_integer_normalization(machine)
        && contracts.function_abi(machine).is_some_and(|abi| {
            abi.assembly_return.is_none() && abi.assembly_hardware_entry.is_none()
        })
        && !contracts
            .publication()
            .code_catalogs()
            .callables()
            .descriptors
            .iter()
            .any(|descriptor| descriptor.machine == machine)
}

fn collect_surviving_direct_callees(selected_plan: &SelectedInstructionPlan) -> Vec<MachineId> {
    let mut callees = Vec::new();
    for function in selected_plan.functions.iter() {
        for instruction in function.instructions_and_terminators() {
            if let Some(callee) = instruction.kind.machine_callee() {
                callees.push(callee);
            }
        }
    }
    sort_if_needed(&mut callees);
    callees.dedup();
    callees
}

pub(super) fn is_accounted_inlined_callee_with_callees(
    selected_plan: &SelectedInstructionPlan,
    verified_edges: &[(MachineId, MachineId)],
    surviving_direct_callees: &std::cell::OnceCell<Vec<MachineId>>,
    machine: MachineId,
) -> bool {
    if verified_edges.is_empty() || !is_closed_world_internal_body(selected_plan, machine) {
        return false;
    }
    // Any surviving direct call to `machine` means its body cannot be omitted.
    let callees =
        surviving_direct_callees.get_or_init(|| collect_surviving_direct_callees(selected_plan));
    if callees.binary_search(&machine).is_ok() {
        return false;
    }
    // Verify cycle-free reachability along verified (callee -> caller) edges to a
    // surviving function present in `selected_plan`.
    let mut visited = vec![machine];
    let mut stack = vec![machine];
    while let Some(current) = stack.pop() {
        let start = verified_edges.partition_point(|&(callee, _)| callee < current);
        for &(_, caller) in verified_edges[start..]
            .iter()
            .take_while(|&&(callee, _)| callee == current)
        {
            if selected_plan.function(caller).is_some() {
                return true;
            }
            if let Err(position) = visited.binary_search(&caller) {
                visited.insert(position, caller);
                stack.push(caller);
            }
        }
    }
    false
}

#[cfg(test)]
pub(super) fn is_accounted_inlined_callee(
    selected_plan: &SelectedInstructionPlan,
    verified_edges: &[(MachineId, MachineId)],
    machine: MachineId,
) -> bool {
    let surviving_direct_callees = std::cell::OnceCell::new();
    is_accounted_inlined_callee_with_callees(
        selected_plan,
        verified_edges,
        &surviving_direct_callees,
        machine,
    )
}
