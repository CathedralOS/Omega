pub use machine_code::physical_stack::StackDemand;
use machine_code::physical_stack::{
    ForeignStackExtent, LocalStackExtent, PhysicalForeignStackCall, PhysicalStackCall,
    PhysicalStackFunction, PhysicalStackProgram,
};

use semantic_vocabulary::MachineId;

use crate::ObjectArtifact;
use crate::callback_stack::{self, CallbackStackBody};
use machine_code::physical_stack::StackDemandError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObjectStackError {
    Body(StackDemandError),
    PhysicalEntryStackArithmeticOverflow(MachineId),
    PrivateEntryStackArithmeticOverflow(function_identity::MachineFunctionIdentity),
}
diagnostics::debug_display!(ObjectStackError);
impl std::error::Error for ObjectStackError {}

pub fn derive_stack_demand(
    artifact: &ObjectArtifact,
    entry: MachineId,
) -> Result<StackDemand, ObjectStackError> {
    let mut demand = derive_body_stack_demand(artifact, entry)?;
    if let Some(binding) = artifact.physical_entry_binding()
        && binding.entry() == entry
    {
        let alignment = demand.stack_alignment();
        demand = demand
            .with_entry_cost(binding.stack_overhead_bytes(), alignment)
            .ok_or(ObjectStackError::PhysicalEntryStackArithmeticOverflow(
                entry,
            ))?;
    }
    Ok(demand)
}

pub(crate) fn derive_body_stack_demand(
    artifact: &ObjectArtifact,
    entry: MachineId,
) -> Result<StackDemand, ObjectStackError> {
    callback_stack::derive(
        describe(artifact, entry, 0),
        &artifact.private_functions,
        |private| private.identity,
        |private| {
            let cost = private.entry_bridge.as_ref().map_or(0, |bridge| {
                u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias())
            });
            describe(&private.body, private.body.entry, cost)
        },
    )
    .map_err(|error| match error {
        callback_stack::Error::MissingBody => {
            ObjectStackError::Body(StackDemandError::InvalidPrivateFunctionIdentity)
        }
        callback_stack::Error::Cycle(entry) => {
            ObjectStackError::Body(StackDemandError::TerminalStackCycle(entry))
        }
        callback_stack::Error::EntryCostOverflow(identity) => {
            ObjectStackError::PrivateEntryStackArithmeticOverflow(identity)
        }
        callback_stack::Error::Body(error) => ObjectStackError::Body(error),
    })
}

fn describe(artifact: &ObjectArtifact, entry: MachineId, entry_cost: u64) -> CallbackStackBody<'_> {
    CallbackStackBody {
        program: &artifact.physical_facts().stack,
        entry,
        callbacks: artifact
            .foreign_calls
            .iter()
            .flat_map(|call| &call.callback_addresses)
            .filter(|callback| callback.target.registrar_invokes_callback)
            .map(|callback| callback.target.callback_function)
            .collect(),
        entry_cost,
    }
}

fn is_canonical_stack_program(program: &PhysicalStackProgram) -> bool {
    program
        .functions
        .is_sorted_by_key(|function| function.machine)
        && program.functions.iter().all(|function| {
            function
                .calls
                .is_sorted_by_key(|call| (call.owner, call.target, call.caller_live_bytes))
                && function.foreign_calls.is_sorted_by_key(|call| call.owner)
        })
}

fn canonicalize_stack_program(mut program: PhysicalStackProgram) -> PhysicalStackProgram {
    if !program
        .functions
        .is_sorted_by_key(|function| function.machine)
    {
        program
            .functions
            .sort_unstable_by_key(|function| function.machine);
    }
    for function in &mut program.functions {
        if !function
            .calls
            .is_sorted_by_key(|call| (call.owner, call.target, call.caller_live_bytes))
        {
            function
                .calls
                .sort_unstable_by_key(|call| (call.owner, call.target, call.caller_live_bytes));
        }
        if !function.foreign_calls.is_sorted_by_key(|call| call.owner) {
            function
                .foreign_calls
                .sort_unstable_by_key(|call| call.owner);
        }
    }
    program
}

pub(crate) fn validate_carried_stack_facts(artifact: &ObjectArtifact) -> bool {
    let carried = &artifact.physical_facts().stack;
    if carried.psi != artifact.psi
        || carried.target != artifact.target
        || carried.entry != artifact.compiled_root_entry()
        || carried.functions.len() != artifact.functions.len()
    {
        return false;
    }
    let expected = canonicalize_stack_program(physical_stack_facts(artifact));
    if is_canonical_stack_program(carried) {
        *carried == expected
    } else {
        canonicalize_stack_program(carried.clone()) == expected
    }
}

fn physical_stack_facts(artifact: &ObjectArtifact) -> PhysicalStackProgram {
    let foreign_calls = artifact.foreign_calls.as_slice();
    let foreign_sorted =
        foreign_calls.len() <= 1 || foreign_calls.is_sorted_by_key(|call| call.machine);
    let foreign_order: Vec<usize> = if !foreign_sorted && artifact.functions.len() > 1 {
        let mut order: Vec<usize> = (0..foreign_calls.len()).collect();
        order.sort_unstable_by_key(|&index| foreign_calls[index].machine);
        order
    } else {
        Vec::new()
    };
    let build_foreign_call = |call: &crate::ObjectForeignCall| PhysicalForeignStackCall {
        owner: call.owner,
        caller_live_bytes: call.caller_live_bytes,
        extent: ForeignStackExtent::from_binding(&call.binding),
        invoked_callbacks: call
            .callback_addresses
            .iter()
            .filter(|callback| callback.target.registrar_invokes_callback)
            .map(|callback| callback.target.callback_function)
            .collect(),
    };
    // The object can omit machines or reorder them, so use the placed
    // instruction identities to avoid searching the roster for each machine.
    let mut hosted_probes = Vec::new();
    if artifact.target.architecture == target::Architecture::Aarch64 {
        for placed in &artifact.publication().text().functions {
            if placed.instructions().any(|span| {
                span.alternative.family
                    == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe
            }) {
                hosted_probes.push(placed.machine);
            }
        }
        hosted_probes.sort_unstable();
    }
    PhysicalStackProgram {
        psi: artifact.psi,
        target: artifact.target,
        entry: artifact.compiled_root_entry(),
        functions: artifact
            .functions
            .iter()
            .map(|function| {
                let local = match (function.unit_stack, function.scalar_stack) {
                    (Some(_), Some(_)) => LocalStackExtent::Conflicting,
                    (Some(stack), None) => {
                        LocalStackExtent::Finite(u64::from(stack.local_peak_bytes))
                    }
                    (None, Some(stack)) => {
                        LocalStackExtent::Finite(u64::from(stack.local_peak_bytes))
                    }
                    (None, None) => {
                        if artifact.boundary_settlements.is_empty() {
                            LocalStackExtent::Unaccounted
                        } else {
                            let mut matching = artifact
                                .boundary_settlements
                                .iter()
                                .filter(|row| row.machine == function.machine);
                            let stackless = matching.next().is_some_and(|row| {
                                matching.next().is_none()
                                    && matches!(
                                        row.settlement.realization,
                                        target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
                                    )
                                    && row.settlement.code_offset == 0
                                    && row.settlement.byte_count == function.byte_count
                            });
                            if stackless {
                                LocalStackExtent::Finite(0)
                            } else {
                                LocalStackExtent::Unaccounted
                            }
                        }
                    }
                };
                let local = match local {
                    LocalStackExtent::Finite(known_bytes)
                        if hosted_probes.binary_search(&function.machine).is_ok() =>
                    {
                        LocalStackExtent::HostedInstruction { known_bytes }
                    }
                    other => other,
                };
                let mut calls = Vec::with_capacity(
                    function.unit_call_stacks.len() + function.scalar_call_stacks.len(),
                );
                calls.extend(
                    function
                        .unit_call_stacks
                        .iter()
                        .map(|call| PhysicalStackCall {
                            target: call.target,
                            owner: call.owner,
                            caller_live_bytes: call.caller_live_bytes,
                        }),
                );
                calls.extend(
                    function
                        .scalar_call_stacks
                        .iter()
                        .map(|call| PhysicalStackCall {
                            target: call.target,
                            owner: call.owner,
                            caller_live_bytes: call.caller_live_bytes,
                        }),
                );
                let function_foreign_calls = if foreign_calls.is_empty() {
                    Vec::new()
                } else if foreign_sorted {
                    let start =
                        foreign_calls.partition_point(|call| call.machine < function.machine);
                    foreign_calls[start..]
                        .iter()
                        .take_while(|call| call.machine == function.machine)
                        .map(build_foreign_call)
                        .collect()
                } else if !foreign_order.is_empty() {
                    let start = foreign_order
                        .partition_point(|&index| foreign_calls[index].machine < function.machine);
                    foreign_order[start..]
                        .iter()
                        .take_while(|&&index| foreign_calls[index].machine == function.machine)
                        .map(|&index| build_foreign_call(&foreign_calls[index]))
                        .collect()
                } else {
                    foreign_calls
                        .iter()
                        .filter(|call| call.machine == function.machine)
                        .map(build_foreign_call)
                        .collect()
                };
                PhysicalStackFunction {
                    machine: function.machine,
                    local,
                    calls,
                    foreign_calls: function_foreign_calls,
                }
            })
            .collect(),
    }
}
