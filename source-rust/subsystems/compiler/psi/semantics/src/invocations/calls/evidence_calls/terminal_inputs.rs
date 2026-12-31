// Builds `RuntimeEvidenceInputs` from a `TerminalModule` and `DescriptorRowSource` and runs runtime evidence validation.

use super::*;
use semantic_vocabulary::InvocationSite;
use terminal_psi::OperationResult;

pub(crate) fn validate(rows: &DescriptorRowSource<'_, '_>) -> Result<(), &'static str> {
    let module = rows.module();
    let mut consumes_snapshots = false;
    let mut observing_callers = arena::IdSet::<MachineId>::new();
    for invocation in &module.proofs.proof_output_calls {
        if let Some(call) = invocation.runtime_call {
            if matches!(call.site, InvocationSite::ExternalCompletion(_)) {
                return Err("ordinary evidence invocation names an external completion");
            }
            consumes_snapshots = true;
            observing_callers.insert(invocation.caller);
        }
        let no_normal =
            invocation.runtime_result == Some(terminal_psi::ProofOutputRuntimeResult::NoNormal);
        let edge = invocation
            .runtime_call
            .is_some_and(|call| matches!(call.site, InvocationSite::InvokeNoNormal(_)));
        if no_normal || edge {
            if !no_normal || !edge || !invocation.outputs.is_empty() {
                return Err("nonreturning evidence invocation has a normal result or output");
            }
            let retained = invocation
                .runtime_call
                .ok_or("nonreturning evidence invocation has no call")?;
            let caller = module
                .machine(invocation.caller)
                .ok_or("nonreturning evidence invocation has no caller")?;
            let mut calls = caller
                .module_invocations()
                .filter(|call| call.site == retained.site);
            if !calls.next().is_some_and(|call| {
                retained.target == EvidenceCallableTarget::Machine(call.inputs.callee)
            }) || calls.next().is_some()
            {
                return Err("nonreturning evidence invocation has no exact executable edge");
            }
        }
    }
    if module.proofs.evidence_contract_lanes.is_empty() && !consumes_snapshots {
        return Ok(());
    }
    let checks_calls = consumes_snapshots
        || module
            .proofs
            .evidence_contract_lanes
            .iter()
            .any(|lane| lane.kind == EvidenceContractLaneKind::Requires);
    let graph = if consumes_snapshots {
        rows.module_graph(descriptor_results::DescriptorSlotKind::Views)
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let mut bodies = Vec::with_capacity(module.machines.len());
    for (machine_slot, machine) in module.machines.iter().enumerate() {
        let observes = observing_callers.contains(machine.id);
        let mut calls = Vec::new();
        let body =
            crate::module_analyses::body_cursor::MachineBodyRef::from_module(module, machine_slot);
        for block_slot in (0..body.len()).filter(|_| checks_calls) {
            let block = body.block_at(block_slot);
            for (index, operation) in block.operations.iter().enumerate() {
                let (target, role, arguments, structural_arguments, selected_evidence) =
                    if let Some(parts) = terminal_psi::direct_call_parts(&operation.kind) {
                        (
                            EvidenceCallableTarget::Machine(parts.callee),
                            parts.role,
                            parts.arguments,
                            parts.structural_arguments,
                            parts.selected_evidence,
                        )
                    } else if let Some(parts) = operation.kind.callable_invocation() {
                        let role = match operation.result {
                            OperationResult::Unit => terminal_psi::DirectCallRole::Unit,
                            OperationResult::Scalar(_) => terminal_psi::DirectCallRole::Scalar,
                            OperationResult::Structural(_) => {
                                terminal_psi::DirectCallRole::Structural
                            }
                        };
                        (
                            EvidenceCallableTarget::Runtime {
                                contract: parts.contract,
                                callee: parts.callee,
                            },
                            role,
                            parts.arguments,
                            parts.structural_arguments,
                            &[][..],
                        )
                    } else {
                        continue;
                    };
                calls.push(RuntimeEvidenceOperation {
                    site: InvocationSite::Operation(operation.id),
                    position: (
                        block.id,
                        u32::try_from(index)
                            .map_err(|_| "evidence operation position exceeds u32")?,
                    ),
                    target,
                    role,
                    arguments: arguments.to_vec(),
                    structural_arguments: structural_arguments.to_vec(),
                    result: match &operation.result {
                        OperationResult::Unit => RuntimeEvidenceResult::Unit,
                        OperationResult::Scalar(value) => RuntimeEvidenceResult::Scalar {
                            id: value.id,
                            scalar_type: value.scalar_type,
                        },
                        OperationResult::Structural(result) => {
                            RuntimeEvidenceResult::Structural((**result).clone())
                        }
                    },
                    selected_evidence: selected_evidence.to_vec(),
                });
            }
            if let Some(invocation) = block.terminator.module_invocation() {
                calls.push(RuntimeEvidenceOperation {
                    site: InvocationSite::InvokeNoNormal(block.terminator.edge()),
                    position: (
                        block.id,
                        u32::try_from(block.operations.len())
                            .map_err(|_| "evidence invocation position exceeds u32")?,
                    ),
                    target: EvidenceCallableTarget::Machine(invocation.callee),
                    role: terminal_psi::DirectCallRole::NoNormal,
                    arguments: invocation.arguments.to_vec(),
                    structural_arguments: invocation.structural_arguments.to_vec(),
                    result: RuntimeEvidenceResult::NoNormal,
                    selected_evidence: Vec::new(),
                });
            }
        }
        let mut values = Vec::new();
        if observes {
            values.extend(machine.parameters.iter().map(|value| value.id));
            for call in &calls {
                values.extend_from_slice(&call.arguments);
                if let Some(result) = call.result.scalar() {
                    values.push(result.0);
                }
            }
            values.sort_unstable();
            values.dedup();
        }
        let scalar_expressions = if observes {
            descriptor_results::terminal_scalar_snapshots(machine, &values)
        } else {
            Vec::new()
        };
        let payload_contracts = if observes {
            descriptor_results::descriptor_machine(&graph, machine.id)
                .ok_or("runtime evidence body has no current descriptor machine")?
                .place_types
                .keys()
                .filter_map(|place| {
                    descriptor_results::terminal_payload_contract(machine, *place)
                        .map(|contract| (*place, contract))
                })
                .collect()
        } else {
            Vec::new()
        };
        bodies.push(RuntimeEvidenceBody {
            id: machine.id,
            entry: machine.entry,
            declaration: machine.declaration.clone(),
            parameters: machine
                .parameters
                .iter()
                .map(|parameter| parameter.id)
                .collect(),
            structural_parameters: machine.structural_parameters.clone(),
            outcome_specific_ensures: machine.contract.outcome_specific_ensures.clone(),
            calls,
            scalar_expressions,
            payload_contracts,
        });
    }
    validate_runtime_evidence_inputs_in(&RuntimeEvidenceInputs {
        identities: &module.identities,
        callables: &module.execution.callables,
        structural_types: &module.types.structural_types,
        structural_domains: &module.types.structural_domains,
        proposition_declarations: &module.proofs.proposition_declarations,
        proposition_applications: &module.proofs.proposition_applications,
        evidence_terms: &module.proofs.evidence_terms,
        evidence_contract_lanes: &module.proofs.evidence_contract_lanes,
        proof_output_calls: &module.proofs.proof_output_calls,
        machines: &bodies,
        graph: &graph,
    })
}
