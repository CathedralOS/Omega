// Projects per-function local stack peaks, internal call edges, and foreign call stack commitments from allocated instructions and frame geometry.

use crate::PhysicalFrameProgram;
use crate::instruction_roster::SelectedInstructionRoster;
use machine_code::physical_stack::{
    ForeignStackExtent, LocalStackExtent, PhysicalForeignStackCall, PhysicalStackCall,
    PhysicalStackFunction, PhysicalStackProgram,
};
use selected_instructions::{
    MachineEncodedStackEffect, SelectedCallTarget, SelectedInstructionKind, terminator_instruction,
};
use semantic_vocabulary::InvocationSite;
use target::Architecture;
use target_vocabulary::{CallSiteOwner, NativeCallTarget};
use terminal_semantics::callable_values::{CallableInvocationSite, CallableInvocationTarget};

pub fn plan_physical_stack_program(
    frame: &PhysicalFrameProgram,
) -> Result<PhysicalStackProgram, &'static str> {
    plan_physical_stack_program_for_entry(frame, frame.instructions.entry)
}

/// Independently entered workers may call a different set of machine values
/// from the program entry. Measure their calls under their own prepared roots.
pub fn plan_physical_stack_program_for_entry(
    frame: &PhysicalFrameProgram,
    entry: semantic_vocabulary::MachineId,
) -> Result<PhysicalStackProgram, &'static str> {
    let program = &frame.instructions;
    let invocations = program
        .contracts
        .execution()
        .and_then(|facts| facts.callable_invocations_from(entry))
        .ok_or("stack entry has no prepared callable invocation context")?;
    // x86-64 `call` pushes an 8-byte return address onto the stack; link-register
    // architectures keep the return address in a register until the callee saves it.
    let linkage = if program.target.architecture == Architecture::X86_64 {
        8
    } else {
        0
    };
    // Post-allocation validation keeps the selected and allocated function
    // rosters in one order, and frame layout derives its rows from the
    // allocated roster in that order, so row `index` of each names one machine.
    let layouts = &frame.frame.plan().functions;
    let functions_sorted_by_machine = program.functions.iter().is_sorted_by_key(|row| row.machine);
    let has_retained_function = |target: semantic_vocabulary::MachineId| -> bool {
        let probe = target.get().saturating_sub(1) as usize;
        if let Some(function) = program.functions.get(probe)
            && function.machine == target
        {
            return true;
        }
        if functions_sorted_by_machine {
            let mut lo = 0usize;
            let mut hi = program.functions.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                match program.functions[mid].machine.cmp(&target) {
                    std::cmp::Ordering::Equal => return true,
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                }
            }
            false
        } else {
            program.function(target).is_some()
        }
    };
    // Rows depend only on their own function and the shared rosters above.
    let plan_function = |index: usize| {
        let function = &program.functions[index];
        let layout = layouts
            .get(index)
            .filter(|row| row.machine == function.machine)
            .ok_or("physical stack function has no frame geometry")?;
        let machine = program
            .machine
            .functions
            .get(index)
            .filter(|row| row.machine == function.machine)
            .ok_or("physical stack function has no allocated instructions")?;
        let frame_bytes =
            u32::try_from(layout.frame_size_bytes).map_err(|_| "physical frame exceeds u32")?;
        let mut temporary = 0;
        let mut hosted_instruction = false;
        for instruction in machine.instructions() {
            // AArch64 probes call a host routine with the save area still live.
            // Their import is part of the encoding, outside normalized foreign calls.
            hosted_instruction |= program.target.architecture == Architecture::Aarch64
                && instruction.alternative.key.family
                    == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe;
            if let MachineEncodedStackEffect::TemporaryBytesV1 { byte_count, .. } =
                instruction.alternative.encoded.stack
            {
                temporary = temporary.max(u32::from(byte_count));
            }
        }
        let mut local = frame_bytes
            .checked_add(temporary)
            .ok_or("physical stack peak overflows")?;
        let caller_live_bytes = frame_bytes
            .checked_add(linkage)
            .ok_or("physical call stack overflows")?;
        // Call records sorted by instruction (stably, so the first record for
        // an instruction stays first) replace a scan of every record per call.
        // Skip allocating and sorting when the input slice is already ordered.
        let sorted_calls = (!function.calls.is_sorted_by_key(|call| call.instruction)).then(|| {
            let mut sorted = function.calls.iter().collect::<Vec<_>>();
            sorted.sort_by_key(|call| call.instruction);
            sorted
        });
        let mut calls = Vec::with_capacity(function.calls.len());
        for instruction in function.instructions_and_terminators() {
            let Some(selected_target) = instruction.kind.call_target() else {
                continue;
            };
            // A sibling tail call tears down the caller's frame and jumps
            // without pushing a return address, so zero caller stack bytes
            // remain live across the edge.
            let edge_caller_live_bytes =
                if matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }) {
                    0
                } else {
                    caller_live_bytes
                };
            let call = if let Some(sorted) = sorted_calls.as_deref() {
                let first = sorted.partition_point(|call| call.instruction < instruction.id);
                sorted
                    .get(first)
                    .copied()
                    .filter(|call| call.instruction == instruction.id)
            } else {
                let first = function
                    .calls
                    .partition_point(|call| call.instruction < instruction.id);
                function
                    .calls
                    .get(first)
                    .filter(|call| call.instruction == instruction.id)
            }
            .ok_or("physical call has no retained call contract")?;
            let single_target;
            let targets: &[semantic_vocabulary::MachineId] =
                match (&call.call.target, selected_target) {
                    (NativeCallTarget::Machine(target), SelectedCallTarget::Machine(selected))
                        if *target == selected =>
                    {
                        single_target = [*target];
                        &single_target
                    }
                    (
                        NativeCallTarget::Callable { callee, contract },
                        SelectedCallTarget::Callable { contract: selected },
                    ) if *contract == selected => {
                        let site = call_site(call.owner)?;
                        let Some(invocation) = invocations.site(function.machine, site) else {
                            if invocations
                                .reached_machines
                                .binary_search(&function.machine)
                                .is_ok()
                            {
                                return Err("callable stack demand lost its reached occurrence");
                            }
                            // This function is unreachable from the measured entry.
                            // A different entry requires a separately resolved graph.
                            continue;
                        };
                        if invocation.invocation.target
                            != CallableInvocationTarget::Value(*callee, *contract)
                        {
                            return Err(
                                "callable stack demand changed its evaluated code or contract",
                            );
                        }
                        if !invocation.targets_are_resolved() {
                            return Err(
                                "callable stack demand has unresolved code and no physical ceiling",
                            );
                        }
                        invocation.selected_machines.as_slice()
                    }
                    _ => return Err("physical call changed its retained target"),
                };
            for &target in targets {
                if !has_retained_function(target) {
                    return Err("physical stack call target has no retained function");
                }
                calls.push(PhysicalStackCall {
                    target,
                    owner: call.owner,
                    caller_live_bytes: edge_caller_live_bytes,
                });
                local = local.max(edge_caller_live_bytes);
            }
        }
        let roster = if function.normalized_foreign_calls.len() <= 4 {
            None
        } else {
            Some(SelectedInstructionRoster::new(function.blocks.iter()))
        };
        let mut foreign_calls = Vec::with_capacity(function.normalized_foreign_calls.len());
        for call in &function.normalized_foreign_calls {
            let retained = if let Some(roster) = roster.as_ref() {
                roster.contains(call.instruction)
            } else {
                function
                    .blocks
                    .instruction_block(call.instruction)
                    .is_some()
                    || function.blocks.iter().any(|block| {
                        terminator_instruction(&block.terminator).id == call.instruction
                    })
            };
            if !retained {
                return Err("physical foreign call has no retained instruction");
            }
            let binding = &call.call.binding;
            let extent = ForeignStackExtent::from_binding(binding);
            // System calls enter the kernel via trap/syscall without pushing a
            // return address onto the user stack.
            let committed = layout
                .frame_size_bytes
                .checked_sub(layout.red_zone_resident_bytes)
                .and_then(|bytes| {
                    bytes.checked_add(if binding.system_call().is_none() {
                        u64::from(linkage)
                    } else {
                        0
                    })
                })
                .ok_or("physical foreign stack extent overflows")?;
            foreign_calls.push(PhysicalForeignStackCall {
                owner: call.invocation_site.into(),
                caller_live_bytes: u32::try_from(committed)
                    .map_err(|_| "physical foreign stack exceeds u32")?,
                extent,
                invoked_callbacks: call
                    .call
                    .callbacks
                    .iter()
                    .filter(|callback| callback.registrar_invokes_callback)
                    .map(|callback| callback.callback_function)
                    .collect(),
            });
        }
        Ok(PhysicalStackFunction {
            machine: function.machine,
            local: if hosted_instruction {
                LocalStackExtent::HostedInstruction {
                    known_bytes: u64::from(local),
                }
            } else {
                LocalStackExtent::Finite(u64::from(local))
            },
            calls,
            foreign_calls,
        })
    };
    let functions = {
        use worker_budget::prelude::*;
        (0..program.functions.len())
            .into_par_iter()
            .map(plan_function)
            .collect::<Result<Vec<_>, &'static str>>()?
    };
    Ok(PhysicalStackProgram {
        psi: program.psi,
        target: program.target,
        entry,
        functions,
    })
}

fn call_site(owner: CallSiteOwner) -> Result<CallableInvocationSite, &'static str> {
    Ok(match owner {
        CallSiteOwner::Operation(operation) => {
            CallableInvocationSite::Invocation(InvocationSite::Operation(operation))
        }
        CallSiteOwner::InvokeNoNormal(edge) => {
            CallableInvocationSite::Invocation(InvocationSite::InvokeNoNormal(edge))
        }
        CallSiteOwner::ExternalCompletion(edge) => {
            CallableInvocationSite::Invocation(InvocationSite::ExternalCompletion(edge))
        }
        CallSiteOwner::CleanupAction {
            edge,
            action_ordinal,
        } => CallableInvocationSite::CleanupAction {
            edge,
            action_ordinal,
        },
        CallSiteOwner::Installation { .. } => {
            return Err("installed call cannot replace a callable source occurrence");
        }
    })
}
