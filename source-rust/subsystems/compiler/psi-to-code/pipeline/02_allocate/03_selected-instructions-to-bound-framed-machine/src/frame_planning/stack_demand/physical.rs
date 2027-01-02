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
use target_vocabulary::{AbstractCallTarget, CallSiteOwner};
use terminal_semantics::callable_values::{CallableInvocationSite, CallableInvocationTarget};

/// Compact per-function stack demand record captured during Stage 06 streaming.
/// Retains unresolved callable invocation sites so `finalize_physical_stack_program`
/// can resolve stack demand for either the root entry or any fixed-activation worker
/// entry without retaining `SelectedFunction` or `MachineRows`.
#[derive(Debug, Clone)]
pub struct StreamedStackFunctionRecord {
    pub machine: semantic_vocabulary::MachineId,
    local_base_bytes: u32,
    hosted_instruction: bool,
    direct_calls: Vec<PhysicalStackCall>,
    callable_calls: Vec<StreamedCallableStackSite>,
    // Order tag preserving exact call order across direct and callable calls.
    call_order: Vec<(bool, u32)>,
    foreign_calls: Vec<PhysicalForeignStackCall>,
}

#[derive(Debug, Clone)]
struct StreamedCallableStackSite {
    owner: CallSiteOwner,
    callee: semantic_vocabulary::ValueId,
    contract: semantic_vocabulary::CallableContractId,
    caller_live_bytes: u32,
}

/// Incremental stack-demand accumulator driven by the fused Stage-06
/// instruction sweep, avoiding redundant scans of `machine.instructions()`,
/// `function.instructions_and_terminators()`, and foreign-call instruction
/// retention lookups.
pub(crate) struct StreamedStackAcc {
    target: target::NativeTarget,
    temporary: u32,
    hosted_instruction: bool,
    direct_calls: Vec<PhysicalStackCall>,
    callable_calls: Vec<StreamedCallableStackSite>,
    call_order: Vec<(bool, u32)>,
    call_cursor: usize,
    call_error: Option<&'static str>,
}

// x86-64 `call` pushes an 8-byte return address onto the stack; link-register
// architectures keep the return address in a register until the callee saves it.
#[inline]
fn call_linkage_bytes(architecture: Architecture) -> u32 {
    if architecture == Architecture::X86_64 {
        8
    } else {
        0
    }
}

fn collect_foreign_stack_calls(
    function: &selected_instructions::SelectedFunction,
    layout: &machine_code::FunctionTargetFrameLayout,
    linkage_bytes: u32,
    sorted_instruction_ids: Option<&[selected_instructions::SelectedInstructionId]>,
) -> Result<Vec<PhysicalForeignStackCall>, &'static str> {
    let roster = if sorted_instruction_ids.is_some() || function.normalized_foreign_calls.len() <= 4
    {
        None
    } else {
        Some(SelectedInstructionRoster::new(function.blocks.iter()))
    };
    let mut foreign_calls = Vec::with_capacity(function.normalized_foreign_calls.len());
    for call in &function.normalized_foreign_calls {
        let retained = if let Some(sorted_ids) = sorted_instruction_ids {
            sorted_ids.binary_search(&call.instruction).is_ok()
        } else if let Some(roster) = roster.as_ref() {
            roster.contains(call.instruction)
        } else {
            function
                .blocks
                .instruction_block(call.instruction)
                .is_some()
                || function
                    .blocks
                    .iter()
                    .any(|block| terminator_instruction(&block.terminator).id == call.instruction)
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
                    u64::from(linkage_bytes)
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
    Ok(foreign_calls)
}

impl StreamedStackAcc {
    pub(crate) fn begin(target: target::NativeTarget, calls_len: usize) -> Self {
        Self {
            target,
            temporary: 0,
            hosted_instruction: false,
            direct_calls: Vec::with_capacity(calls_len),
            callable_calls: Vec::new(),
            call_order: Vec::with_capacity(calls_len),
            call_cursor: 0,
            call_error: None,
        }
    }

    #[inline]
    pub(crate) fn temporary_bytes(&self) -> u32 {
        self.temporary
    }

    #[inline]
    fn visit_machine_instruction(
        &mut self,
        machine_instruction: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
    ) {
        // AArch64 probes call a host routine with the save area still live.
        // Their import is part of the encoding, outside normalized foreign calls.
        self.hosted_instruction |= self.target.architecture == Architecture::Aarch64
            && machine_instruction.alternative.key.family
                == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe;
        if let MachineEncodedStackEffect::TemporaryBytesV1 { byte_count, .. } =
            machine_instruction.alternative.encoded.stack
        {
            self.temporary = self.temporary.max(u32::from(byte_count));
        }
    }

    #[inline]
    fn visit_selected_call(
        &mut self,
        selected_instruction: &selected_instructions::SelectedInstruction,
        calls: &[selected_instructions::SelectedCallContract],
        sorted_calls: Option<&[&selected_instructions::SelectedCallContract]>,
    ) {
        if self.call_error.is_some() {
            return;
        }
        let Some(selected_target) = selected_instruction.kind.call_target() else {
            return;
        };
        // A sibling tail call tears down the caller's frame and jumps without
        // pushing a return address, so zero caller stack bytes remain live.
        // Store a `0` / `1` sentinel in `caller_live_bytes`; `finish` replaces
        // `1` with the finalized `frame_bytes + linkage` once layout completes.
        let edge_flag = if matches!(
            selected_instruction.kind,
            SelectedInstructionKind::TailCall { .. }
        ) {
            0
        } else {
            1
        };
        let call = if let Some(sorted) = sorted_calls {
            let first = sorted.partition_point(|call| call.instruction < selected_instruction.id);
            sorted
                .get(first)
                .copied()
                .filter(|call| call.instruction == selected_instruction.id)
        } else {
            while self.call_cursor < calls.len()
                && calls[self.call_cursor].instruction < selected_instruction.id
            {
                self.call_cursor += 1;
            }
            if let Some(entry) = calls.get(self.call_cursor)
                && entry.instruction == selected_instruction.id
                && (self.call_cursor == 0
                    || calls[self.call_cursor - 1].instruction < selected_instruction.id)
            {
                Some(entry)
            } else {
                let first =
                    calls.partition_point(|call| call.instruction < selected_instruction.id);
                self.call_cursor = first;
                calls
                    .get(first)
                    .filter(|call| call.instruction == selected_instruction.id)
            }
        };
        let Some(call) = call else {
            self.call_error = Some("physical call has no retained call contract");
            return;
        };
        match (&call.call.target, selected_target) {
            (
                AbstractCallTarget::Machine(target_machine),
                SelectedCallTarget::Machine(selected),
            ) if *target_machine == selected => {
                let edge_index = self.direct_calls.len() as u32;
                self.direct_calls.push(PhysicalStackCall {
                    target: *target_machine,
                    owner: call.owner,
                    caller_live_bytes: edge_flag,
                });
                self.call_order.push((false, edge_index));
            }
            (
                AbstractCallTarget::Callable { callee, contract },
                SelectedCallTarget::Callable { contract: selected },
            ) if *contract == selected => {
                let site_index = self.callable_calls.len() as u32;
                self.callable_calls.push(StreamedCallableStackSite {
                    owner: call.owner,
                    callee: *callee,
                    contract: *contract,
                    caller_live_bytes: edge_flag,
                });
                self.call_order.push((true, site_index));
            }
            _ => {
                self.call_error = Some("physical call changed its retained target");
            }
        }
    }

    #[inline]
    pub(crate) fn visit_instruction(
        &mut self,
        selected_instruction: &selected_instructions::SelectedInstruction,
        machine_instruction: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
        calls: &[selected_instructions::SelectedCallContract],
        sorted_calls: Option<&[&selected_instructions::SelectedCallContract]>,
    ) {
        self.visit_machine_instruction(machine_instruction);
        self.visit_selected_call(selected_instruction, calls, sorted_calls);
    }

    pub(crate) fn finish(
        mut self,
        function: &selected_instructions::SelectedFunction,
        layout: &machine_code::FunctionTargetFrameLayout,
        machine_id: semantic_vocabulary::MachineId,
        sorted_instruction_ids: Option<&[selected_instructions::SelectedInstructionId]>,
    ) -> Result<StreamedStackFunctionRecord, &'static str> {
        if layout.machine != function.machine {
            return Err("physical stack function has no frame geometry");
        }
        if machine_id != function.machine {
            return Err("physical stack function has no allocated instructions");
        }
        let linkage_bytes = call_linkage_bytes(self.target.architecture);
        let frame_bytes =
            u32::try_from(layout.frame_size_bytes).map_err(|_| "physical frame exceeds u32")?;
        let local_base_bytes = frame_bytes
            .checked_add(self.temporary)
            .ok_or("physical stack peak overflows")?;
        let caller_live_bytes = frame_bytes
            .checked_add(linkage_bytes)
            .ok_or("physical call stack overflows")?;
        if let Some(error) = self.call_error {
            return Err(error);
        }
        for edge in &mut self.direct_calls {
            if edge.caller_live_bytes != 0 {
                edge.caller_live_bytes = caller_live_bytes;
            }
        }
        for site in &mut self.callable_calls {
            if site.caller_live_bytes != 0 {
                site.caller_live_bytes = caller_live_bytes;
            }
        }
        let foreign_calls =
            collect_foreign_stack_calls(function, layout, linkage_bytes, sorted_instruction_ids)?;
        Ok(StreamedStackFunctionRecord {
            machine: function.machine,
            local_base_bytes,
            hosted_instruction: self.hosted_instruction,
            direct_calls: self.direct_calls,
            callable_calls: self.callable_calls,
            call_order: self.call_order,
            foreign_calls,
        })
    }
}

pub(crate) fn capture_streamed_function(
    target: target::NativeTarget,
    function: &selected_instructions::SelectedFunction,
    layout: &machine_code::FunctionTargetFrameLayout,
    machine: post_allocation_machine::PostAllocationMachineFunction<'_>,
) -> Result<StreamedStackFunctionRecord, &'static str> {
    let mut accumulator = StreamedStackAcc::begin(target, function.calls.len());
    for instruction in machine.instructions() {
        accumulator.visit_machine_instruction(&instruction);
    }
    let sorted_calls = (!function.calls.is_sorted_by_key(|call| call.instruction)).then(|| {
        let mut sorted = function.calls.iter().collect::<Vec<_>>();
        sorted.sort_by_key(|call| call.instruction);
        sorted
    });
    for instruction in function.instructions_and_terminators() {
        accumulator.visit_selected_call(instruction, &function.calls, sorted_calls.as_deref());
    }
    accumulator.finish(function, layout, machine.machine, None)
}

fn finalize_physical_stack_program_with<'a>(
    function_count: usize,
    contracts: &selected_instructions::SelectedProgramContracts,
    psi: terminal_psi::TerminalPsiIdentity,
    target: target::NativeTarget,
    entry: semantic_vocabulary::MachineId,
    has_retained_function: impl Fn(semantic_vocabulary::MachineId) -> bool,
    mut next_record: impl FnMut(
        usize,
    ) -> Result<
        std::borrow::Cow<'a, StreamedStackFunctionRecord>,
        &'static str,
    >,
) -> Result<PhysicalStackProgram, &'static str> {
    let invocations = contracts
        .execution()
        .and_then(|facts| facts.callable_invocations_from(entry))
        .ok_or("stack entry has no prepared callable invocation context")?;
    let mut functions = Vec::with_capacity(function_count);
    for index in 0..function_count {
        let record = next_record(index)?;
        let mut local = record.local_base_bytes;
        let mut calls = Vec::with_capacity(record.call_order.len());
        for &(is_callable, edge_index) in &record.call_order {
            if !is_callable {
                let edge = &record.direct_calls[edge_index as usize];
                if !has_retained_function(edge.target) {
                    return Err("physical stack call target has no retained function");
                }
                let live_bytes = edge.caller_live_bytes;
                calls.push(edge.clone());
                local = local.max(live_bytes);
            } else {
                let site_record = &record.callable_calls[edge_index as usize];
                let site = call_site(site_record.owner)?;
                let Some(invocation) = invocations.site(record.machine, site) else {
                    if invocations
                        .reached_machines
                        .binary_search(&record.machine)
                        .is_ok()
                    {
                        return Err("callable stack demand lost its reached occurrence");
                    }
                    // This function is unreachable from the measured entry.
                    // A different entry requires a separately resolved graph.
                    continue;
                };
                if invocation.invocation.target
                    != CallableInvocationTarget::Value(site_record.callee, site_record.contract)
                {
                    return Err("callable stack demand changed its evaluated code or contract");
                }
                if !invocation.targets_are_resolved() {
                    return Err(
                        "callable stack demand has unresolved code and no physical ceiling",
                    );
                }
                for &target_machine in &invocation.selected_machines {
                    if !has_retained_function(target_machine) {
                        return Err("physical stack call target has no retained function");
                    }
                    calls.push(PhysicalStackCall {
                        target: target_machine,
                        owner: site_record.owner,
                        caller_live_bytes: site_record.caller_live_bytes,
                    });
                    local = local.max(site_record.caller_live_bytes);
                }
            }
        }
        let machine = record.machine;
        let hosted_instruction = record.hosted_instruction;
        let foreign_calls = match record {
            std::borrow::Cow::Borrowed(record) => record.foreign_calls.clone(),
            std::borrow::Cow::Owned(record) => record.foreign_calls,
        };
        functions.push(PhysicalStackFunction {
            machine,
            local: if hosted_instruction {
                LocalStackExtent::HostedInstruction {
                    known_bytes: u64::from(local),
                }
            } else {
                LocalStackExtent::Finite(u64::from(local))
            },
            calls,
            foreign_calls,
        });
    }
    Ok(PhysicalStackProgram {
        psi,
        target,
        entry,
        functions,
    })
}

pub fn finalize_physical_stack_program(
    records: &[StreamedStackFunctionRecord],
    contracts: &selected_instructions::SelectedProgramContracts,
    psi: terminal_psi::TerminalPsiIdentity,
    target: target::NativeTarget,
    entry: semantic_vocabulary::MachineId,
) -> Result<PhysicalStackProgram, &'static str> {
    let sorted_by_machine = records
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let has_retained_function = |target_machine: semantic_vocabulary::MachineId| -> bool {
        let probe = target_machine.get().saturating_sub(1) as usize;
        if let Some(record) = records.get(probe)
            && record.machine == target_machine
        {
            return true;
        }
        if sorted_by_machine {
            records
                .binary_search_by_key(&target_machine, |record| record.machine)
                .is_ok()
        } else {
            records
                .iter()
                .any(|record| record.machine == target_machine)
        }
    };
    finalize_physical_stack_program_with(
        records.len(),
        contracts,
        psi,
        target,
        entry,
        has_retained_function,
        |index| Ok(std::borrow::Cow::Borrowed(&records[index])),
    )
}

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
            let mut low = 0usize;
            let mut high = program.functions.len();
            while low < high {
                let mid = low + (high - low) / 2;
                match program.functions[mid].machine.cmp(&target) {
                    std::cmp::Ordering::Equal => return true,
                    std::cmp::Ordering::Less => low = mid + 1,
                    std::cmp::Ordering::Greater => high = mid,
                }
            }
            false
        } else {
            program.function(target).is_some()
        }
    };
    finalize_physical_stack_program_with(
        program.functions.len(),
        &program.contracts,
        program.psi,
        program.target,
        entry,
        has_retained_function,
        |index| {
            let function = &program.functions[index];
            let layout = layouts
                .get(index)
                .filter(|row| row.machine == function.machine)
                .ok_or("physical stack function has no frame geometry")?;
            let machine = program
                .machine
                .functions()
                .get(index)
                .filter(|row| row.machine == function.machine)
                .ok_or("physical stack function has no allocated instructions")?;
            capture_streamed_function(program.target, function, layout, machine)
                .map(std::borrow::Cow::Owned)
        },
    )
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
