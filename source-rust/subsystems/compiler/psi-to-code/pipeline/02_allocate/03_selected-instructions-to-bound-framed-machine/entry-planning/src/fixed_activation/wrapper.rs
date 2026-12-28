// Support submodule for `fixed_activation`: lowers the ordinary caller ABI into
// the private fixed-activation helper protocol without inferring case numbers or payload positions.
use super::{plan_streamed_transfer_for_storage, plan_transfer_for_storage};
use crate::bridge_values::{Encoding, ValueStorage, WordLocation, value_storage};
use calling_conventions::{CallingPolicy, MachineRegister as R, ValueClass};
use physical_recipes::fixed_activation::{FixedCall, FixedCallPlan, FixedControlLayout};
use post_allocation_machine::adapters::{AdapterInstructions as Ops, AdapterOperation as Op};
use target_vocabulary::{
    FixedActivationAction as Action, FixedCallFrame as Frame, FixedCase, FixedField,
    NormalizedForeignCallBinding,
};
use terminal_psi::TerminalActivationStorage;

type Result<T> = std::result::Result<T, &'static str>;
type Home = (u32, u32);
const TRANSPORT: &str = "fixed activation value has no complete target ABI transport";

struct HelperAbi {
    args: [R; 5],            // Registers carrying up to five private helper arguments.
    return_register: R,      // Primary return register checked for zero/nonzero helper status.
    prepare_owner_ret: R, // Secondary register returning the newly prepared activation owner pointer.
    indirect_ret: Option<R>, // Register that must mirror the indirect-return pointer on x86-64; None on AArch64.
}

impl HelperAbi {
    fn for_policy(policy: CallingPolicy) -> Result<Self> {
        match policy {
            CallingPolicy::SystemVAMD64 => Ok(Self {
                args: [R::X86Rdi, R::X86Rsi, R::X86Rdx, R::X86Rcx, R::X86R8],
                return_register: R::X86Rax,
                prepare_owner_ret: R::X86Rdx,
                indirect_ret: Some(R::X86Rax),
            }),
            CallingPolicy::MicrosoftX64 => Ok(Self {
                args: [R::X86Rcx, R::X86Rdx, R::X86R8, R::X86R9, R::X86R10],
                return_register: R::X86Rax,
                prepare_owner_ret: R::X86Rdx,
                indirect_ret: Some(R::X86Rax),
            }),
            CallingPolicy::Aapcs64 | CallingPolicy::DarwinAapcs64 => Ok(Self {
                args: [
                    R::Aarch64X(0),
                    R::Aarch64X(1),
                    R::Aarch64X(2),
                    R::Aarch64X(3),
                    R::Aarch64X(4),
                ],
                return_register: R::Aarch64X(0),
                prepare_owner_ret: R::Aarch64X(2),
                indirect_ret: None,
            }),
            CallingPolicy::LinuxSyscallX86_64
            | CallingPolicy::LinuxSyscallAarch64
            | CallingPolicy::RiscvLp64d
            | CallingPolicy::LinuxSyscallRiscv64
            | CallingPolicy::Alpha
            | CallingPolicy::Wasm32Core
            | CallingPolicy::Wasm64Core
            | CallingPolicy::WasmCanonicalAbi => Err("unsupported fixed activation calling policy"),
        }
    }
}

pub fn plan_call(
    body: &frame_planning::PhysicalFrameProgram,
    installations: installation_admission::EntryInstallationResources<'_>,
    binding: &NormalizedForeignCallBinding,
) -> Result<bound_framed_machine::entries::BoundFixedActivationCall<crate::PhysicalRecipeOrigin>> {
    plan_call_inner(body, installations, binding, None)
}

pub fn plan_streamed_call(
    body: &frame_planning::PhysicalFrameProgram,
    installations: installation_admission::EntryInstallationResources<'_>,
    binding: &NormalizedForeignCallBinding,
    stack_records: &[frame_planning::streaming::StreamedStackFunctionRecord],
    cpu_summaries: &[frame_planning::body_cpu::StreamedFunctionCpuSummary],
    facts: &frame_planning::streaming::StreamedFixedActivationFacts,
) -> Result<bound_framed_machine::entries::BoundFixedActivationCall<crate::PhysicalRecipeOrigin>> {
    plan_call_inner(
        body,
        installations,
        binding,
        Some((stack_records, cpu_summaries, facts)),
    )
}

fn plan_call_inner(
    body: &frame_planning::PhysicalFrameProgram,
    installations: installation_admission::EntryInstallationResources<'_>,
    binding: &NormalizedForeignCallBinding,
    streamed: Option<(
        &[frame_planning::streaming::StreamedStackFunctionRecord],
        &[frame_planning::body_cpu::StreamedFunctionCpuSummary],
        &frame_planning::streaming::StreamedFixedActivationFacts,
    )>,
) -> Result<bound_framed_machine::entries::BoundFixedActivationCall<crate::PhysicalRecipeOrigin>> {
    let target = body.instructions.target;
    let architecture = target.architecture;
    let policy = CallingPolicy::native_for_target(target);
    let control = FixedControlLayout::for_target(target);
    let helper_abi = HelperAbi::for_policy(policy)?;
    let fixed = binding
        .fixed_activation()
        .ok_or("expected a compiler-issued fixed activation")?;
    if fixed.target.native_target() != target {
        return Err("fixed activation target differs from body target");
    }
    if matches!(fixed.action, Action::Park { .. } | Action::ParkLease { .. }) {
        match streamed {
            Some((stack_records, _, facts)) => {
                require_streamed_stepped_park(body, stack_records, facts, fixed.boundary)?;
            }
            None => require_stepped_park(body, fixed.boundary)?,
        }
    }
    let frame = Frame::for_binding(binding).ok_or("invalid fixed activation ABI frame")?;
    let worker = match fixed.action {
        Action::Prepare {
            storage, worker, ..
        } => Some((worker, storage)),
        Action::Step { worker, .. } => Some((worker, TerminalActivationStorage::Fixed)),
        Action::StepSplit { worker, .. } => Some((worker, TerminalActivationStorage::Split)),
        Action::Park { .. }
        | Action::Resume { .. }
        | Action::ParkLease { .. }
        | Action::OpenLease { .. }
        | Action::LeaseGet { .. }
        | Action::ResumeLease { .. } => None,
    };
    let mut transfer = None;
    let mut entry_bridge = None;
    if let Some((worker, storage)) = worker {
        let entry = match streamed {
            Some((_, cpu_summaries, _)) => crate::callable_entry::plan_streamed_fixed_worker_entry(
                body,
                cpu_summaries,
                worker,
                installations,
            ),
            None => crate::callable_entry::plan_fixed_worker_entry(body, worker, installations),
        }
        .map_err(|_| "fixed worker has no callable physical entry")?;
        if matches!(fixed.action, Action::Step { .. } | Action::StepSplit { .. }) {
            entry_bridge = entry.clone().into_parts().bridge;
        }
        transfer = Some(match streamed {
            Some((stack_records, _, facts)) => {
                plan_streamed_transfer_for_storage(body, entry, storage, stack_records, facts)?.1
            }
            None => plan_transfer_for_storage(body, entry, storage)?.1,
        });
    }
    let (model, scratch, address_scratch) = match architecture {
        target::Architecture::X86_64 => (
            target_x86_64::validated_x86_64_physical_register_model(),
            R::X86R10,
            R::X86R11,
        ),
        target::Architecture::Aarch64 => (
            target_aarch64::validated_aarch64_physical_register_model(),
            R::Aarch64X(9),
            R::Aarch64X(10),
        ),
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err("fixed activation wrapper is not supported on this target");
        }
    };
    let wrap = Wrapper {
        frame: &frame,
        encoding: Encoding {
            architecture,
            model,
            scratch,
            address_scratch,
            aligned_homes: Vec::new(),
        },
    };
    let mut before = Ops::new(architecture);
    let mut zero = Ops::new(architecture);
    let mut nonzero = None;
    let mut rejected_branch = None;
    let mut finish = Ops::new(architecture);
    let call = &binding.boundary_entry_plan.call;
    let inputs = call
        .parameters
        .iter()
        .zip(&frame.inputs)
        .map(|(parameter, (_, byte_count))| {
            value_storage(parameter, *byte_count).map_err(|_| TRANSPORT)
        })
        .collect::<Result<Vec<_>>>()?;
    let output = call
        .result
        .as_ref()
        .map(|result_parameter| {
            value_storage(result_parameter, frame.result.1).map_err(|_| TRANSPORT)
        })
        .transpose()?;
    let granule = frame_admission::frame_layout::stack_commit_granule_bytes(target)
        .ok_or("unclosed wrapper stack granule")?;
    let touches = if u64::from(frame.frame_bytes) > granule {
        u32::try_from(u64::from(frame.frame_bytes).div_ceil(granule)).map_err(|_| TRANSPORT)?
    } else {
        0
    };
    before.frame(frame.frame_bytes, granule, touches, true);
    let stack_bias = frame.stack_bias;
    let enc = &wrap.encoding;
    if let Some(lr_slot) = frame.lr_slot {
        enc.memory(&mut before, R::Aarch64X(30), lr_slot, 8, false)
            .map_err(|_| TRANSPORT)?;
    }
    // First preserve all incoming registers; stack copying can use volatile scratch.
    if let Some(ValueStorage::Indirect { pointer, .. }) = &output {
        enc.capture_registers(&mut before, &[*pointer], frame.output_pointer)
            .map_err(|_| TRANSPORT)?;
        enc.capture_stack(&mut before, &[*pointer], frame.output_pointer, stack_bias)
            .map_err(|_| TRANSPORT)?;
    }
    for (input, (offset, _)) in inputs.iter().zip(&frame.inputs) {
        enc.capture_registers(&mut before, input.pieces(), *offset)
            .map_err(|_| TRANSPORT)?;
    }
    for (input, (offset, byte_count)) in inputs.iter().zip(&frame.inputs) {
        enc.capture_stack(&mut before, input.pieces(), *offset, stack_bias)
            .map_err(|_| TRANSPORT)?;
        if input.is_indirect() {
            enc.copy_word(&mut before, *offset, frame.input_pointer, 8)
                .map_err(|_| TRANSPORT)?;
            enc.copy_indirect(&mut before, *offset, frame.input_pointer, *byte_count, true)
                .map_err(|_| TRANSPORT)?;
        }
    }
    wrap.clear_result(&mut before)?;
    match fixed.action {
        Action::Prepare {
            tag,
            ready,
            rejected,
            ..
        } => {
            let [argument, backing] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if transfer
                .as_ref()
                .is_some_and(|planned| planned.transfer().argument_bytes != argument.1)
            {
                return Err("fixed worker job and prepare input differ");
            }
            if matches!(
                call.parameters[1].shape.class,
                ValueClass::BorrowedReference
            ) {
                if backing.1 != 8 || call.parameters[1].shape.byte_size != 16 {
                    return Err(TRANSPORT);
                }
                enc.copy_indirect(&mut before, frame.backing, backing.0, 16, true)
                    .map_err(|_| TRANSPORT)?;
            } else {
                wrap.copy(&mut before, *backing, (frame.backing, 16))?;
            }
            wrap.load(&mut before, helper_abi.args[0], frame.backing)?;
            wrap.load(&mut before, helper_abi.args[1], frame.backing + 8)?;
            wrap.address(&mut before, helper_abi.args[2], argument.0)?;
            let accepted = nonzero.insert(Ops::new(architecture));
            wrap.tag(accepted, tag, ready)?;
            let owner = sub(frame.result, ready.fields[0], 8)?;
            enc.memory(accepted, helper_abi.prepare_owner_ret, owner, 8, false)
                .map_err(|_| TRANSPORT)?;
            wrap.tag(&mut zero, tag, rejected)?;
            wrap.field(&mut zero, rejected.fields[0], *argument)?;
            wrap.field(&mut zero, rejected.fields[1], (frame.backing, 16))?;
        }
        Action::Step {
            tag,
            returned,
            parked,
            ..
        } => {
            let [owner] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if owner.1 != 8 {
                return Err(TRANSPORT);
            }
            wrap.load(&mut before, helper_abi.args[0], owner.0)?;
            let suspended = nonzero.insert(Ops::new(architecture));
            wrap.tag(suspended, tag, parked)?;
            wrap.field(suspended, parked.fields[0], *owner)?;
            wrap.tag(&mut zero, tag, returned)?;
            let data = transfer.as_ref().ok_or(TRANSPORT)?.transfer();
            let result = wrap.destination(returned.fields[0])?;
            if result.1 != data.result_bytes {
                return Err("worker return width differs from its checked outcome");
            }
            enc.copy_indirect_at(
                &mut zero,
                result.0,
                owner.0,
                data.result_offset,
                result.1,
                true,
            )
            .map_err(|_| TRANSPORT)?;
            let backing = wrap.destination(returned.fields[1])?;
            if backing.1 != 16 {
                return Err("returned backing is not a complete mutable slice");
            }
            enc.copy_indirect_at(&mut zero, backing.0, owner.0, control.backing_base, 8, true)
                .map_err(|_| TRANSPORT)?;
            enc.copy_indirect_at(
                &mut zero,
                backing.0 + 8,
                owner.0,
                control.backing_length,
                8,
                true,
            )
            .map_err(|_| TRANSPORT)?;
        }
        Action::StepSplit {
            tag,
            returned,
            parked,
            rejected,
            ..
        } => {
            let [owner, execution] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if owner.1 != 8 {
                return Err(TRANSPORT);
            }
            if matches!(
                call.parameters[1].shape.class,
                ValueClass::BorrowedReference
            ) {
                if execution.1 != 8 || call.parameters[1].shape.byte_size != 16 {
                    return Err(TRANSPORT);
                }
                enc.copy_indirect(&mut before, frame.backing, execution.0, 16, true)
                    .map_err(|_| TRANSPORT)?;
            } else {
                wrap.copy(&mut before, *execution, (frame.backing, 16))?;
            }
            wrap.load(&mut before, helper_abi.args[0], owner.0)?;
            wrap.load(&mut before, helper_abi.args[1], frame.backing)?;
            wrap.load(&mut before, helper_abi.args[2], frame.backing + 8)?;
            let suspended = nonzero.insert(Ops::new(architecture));
            wrap.tag(suspended, tag, parked)?;
            wrap.field(suspended, parked.fields[0], *owner)?;
            let refused = rejected_branch.insert(Ops::new(architecture));
            wrap.tag(refused, tag, rejected)?;
            wrap.field(refused, rejected.fields[0], *owner)?;
            wrap.tag(&mut zero, tag, returned)?;
            let data = transfer.as_ref().ok_or(TRANSPORT)?.transfer();
            let result = wrap.destination(returned.fields[0])?;
            if result.1 != data.result_bytes {
                return Err("worker return width differs from its checked outcome");
            }
            enc.copy_indirect_at(
                &mut zero,
                result.0,
                owner.0,
                data.result_offset,
                result.1,
                true,
            )
            .map_err(|_| TRANSPORT)?;
            let backing = wrap.destination(returned.fields[1])?;
            if backing.1 != 16 {
                return Err("returned backing is not a complete mutable slice");
            }
            enc.copy_indirect_at(&mut zero, backing.0, owner.0, control.backing_base, 8, true)
                .map_err(|_| TRANSPORT)?;
            enc.copy_indirect_at(
                &mut zero,
                backing.0 + 8,
                owner.0,
                control.backing_length,
                8,
                true,
            )
            .map_err(|_| TRANSPORT)?;
        }
        Action::Park {
            anchor,
            reply_type,
            reply_bytes,
        } => {
            let [publication] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if reply_bytes != frame.result.1 {
                return Err(TRANSPORT);
            }
            wrap.load(
                &mut before,
                helper_abi.args[0],
                sub(*publication, anchor, 8)?,
            )?;
            wrap.address(&mut before, helper_abi.args[1], frame.result.0)?;
            constant(&mut before, helper_abi.args[2], u64::from(reply_type.0));
            constant(&mut before, helper_abi.args[3], u64::from(reply_bytes));
        }
        Action::Resume {
            anchor,
            reply_type,
            reply_bytes,
            tag,
            ready,
            mismatch,
            ..
        } => {
            let [owner, permit, reply] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if owner.1 != 8 || reply.1 != reply_bytes {
                return Err(TRANSPORT);
            }
            wrap.load(&mut before, helper_abi.args[0], owner.0)?;
            wrap.load(&mut before, helper_abi.args[1], sub(*permit, anchor, 8)?)?;
            wrap.address(&mut before, helper_abi.args[2], reply.0)?;
            constant(&mut before, helper_abi.args[3], u64::from(reply_bytes));
            constant(&mut before, helper_abi.args[4], u64::from(reply_type.0));
            let matched = nonzero.insert(Ops::new(architecture));
            wrap.tag(matched, tag, ready)?;
            wrap.field(matched, ready.fields[0], *owner)?;
            wrap.tag(&mut zero, tag, mismatch)?;
            for (field, source) in mismatch.fields.into_iter().zip([*owner, *permit, *reply]) {
                wrap.field(&mut zero, field, source)?;
            }
        }
        Action::ParkLease {
            anchor,
            reply_type,
            reply_bytes,
            ..
        } => {
            let [publication, payload] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if payload.1 != 8 || reply_bytes != frame.result.1 {
                return Err(TRANSPORT);
            }
            wrap.load(
                &mut before,
                helper_abi.args[0],
                sub(*publication, anchor, 8)?,
            )?;
            wrap.address(&mut before, helper_abi.args[1], frame.result.0)?;
            wrap.load(&mut before, helper_abi.args[2], payload.0)?;
            constant(&mut before, helper_abi.args[3], u64::from(reply_type.0));
            constant(&mut before, helper_abi.args[4], u64::from(reply_bytes));
        }
        Action::OpenLease {
            mode,
            anchor,
            payload_type,
            reply_type,
            tag,
            leased,
            mismatch,
            ..
        } => {
            let [owner, permit] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if owner.1 != 8 {
                return Err(TRANSPORT);
            }
            // Pack the lease mode into the upper 32 bits and payload type ID into the lower 32 bits
            // so both travel through a single 64-bit helper argument register.
            let lease_tag = (u64::from(mode) << 32) | u64::from(payload_type.0);
            wrap.load(&mut before, helper_abi.args[0], owner.0)?;
            wrap.load(&mut before, helper_abi.args[1], sub(*permit, anchor, 8)?)?;
            constant(&mut before, helper_abi.args[2], u64::from(reply_type.0));
            constant(&mut before, helper_abi.args[3], lease_tag);
            let matched = nonzero.insert(Ops::new(architecture));
            wrap.tag(matched, tag, leased)?;
            wrap.field(matched, leased.fields[0], *owner)?;
            wrap.tag(&mut zero, tag, mismatch)?;
            for (field, source) in mismatch.fields.into_iter().zip([*owner, *permit]) {
                wrap.field(&mut zero, field, source)?;
            }
        }
        Action::LeaseGet { .. } => {
            let [lease] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if lease.1 != 8 || frame.result.1 != 8 {
                return Err(TRANSPORT);
            }
            wrap.load(&mut before, helper_abi.args[0], lease.0)?;
            enc.memory(
                &mut zero,
                helper_abi.return_register,
                frame.result.0,
                8,
                false,
            )
            .map_err(|_| TRANSPORT)?;
        }
        Action::ResumeLease {
            mode,
            payload_type,
            reply_type,
            reply_bytes,
            ..
        } => {
            let [lease, reply] = frame.inputs.as_slice() else {
                return Err(TRANSPORT);
            };
            if lease.1 != 8 || reply.1 != reply_bytes || frame.result.1 != 8 {
                return Err(TRANSPORT);
            }
            // Pack the lease mode into the upper 32 bits and payload type ID into the lower 32 bits
            // so both travel through a single 64-bit helper argument register.
            let lease_tag = (u64::from(mode) << 32) | u64::from(payload_type.0);
            wrap.load(&mut before, helper_abi.args[0], lease.0)?;
            wrap.address(&mut before, helper_abi.args[1], reply.0)?;
            constant(&mut before, helper_abi.args[2], u64::from(reply_bytes));
            constant(&mut before, helper_abi.args[3], u64::from(reply_type.0));
            constant(&mut before, helper_abi.args[4], lease_tag);
            wrap.copy(&mut zero, *lease, frame.result)?;
        }
    }
    match output {
        Some(ValueStorage::Indirect { .. }) => {
            enc.copy_indirect(
                &mut finish,
                frame.result.0,
                frame.output_pointer,
                frame.result.1,
                false,
            )
            .map_err(|_| TRANSPORT)?;
            if let Some(indirect_ret) = helper_abi.indirect_ret {
                wrap.load(&mut finish, indirect_ret, frame.output_pointer)?;
            }
        }
        Some(ValueStorage::Direct(pieces)) => {
            if pieces
                .iter()
                .any(|piece| matches!(piece.location, WordLocation::Stack(_)))
            {
                return Err(TRANSPORT);
            }
            enc.distribute(&mut finish, &pieces, frame.result.0)
                .map_err(|_| TRANSPORT)?;
        }
        None => {}
    }
    if let Some(lr_slot) = frame.lr_slot {
        enc.memory(&mut finish, R::Aarch64X(30), lr_slot, 8, true)
            .map_err(|_| TRANSPORT)?;
    }
    finish.frame(frame.frame_bytes, granule, touches, false);
    finish.push(Op::Return);
    let plan = FixedCallPlan::from_planner(
        crate::PhysicalRecipeOrigin(()),
        FixedCall {
            target,
            physical_identity: body.instructions.identity,
            frame: body.frame.shared_plan(),
            binding: binding.clone(),
            before,
            zero,
            nonzero,
            rejected: rejected_branch,
            finish,
            transfer,
            entry_bridge,
            caller_stack_bytes: frame.caller_stack_bytes(),
        },
    );
    Ok(bound_framed_machine::entries::BoundEntry::from_binding(
        bound_framed_machine::issuer::BINDER,
        plan,
    ))
}

fn require_streamed_stepped_park(
    body: &frame_planning::PhysicalFrameProgram,
    stack_records: &[frame_planning::streaming::StreamedStackFunctionRecord],
    facts: &frame_planning::streaming::StreamedFixedActivationFacts,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Result<()> {
    let root = body.instructions.entry;
    let graph = frame_planning::streaming::finalize_physical_stack_program(
        stack_records,
        &body.instructions.contracts,
        body.instructions.psi,
        body.instructions.target,
        root,
    )?;
    let sorted_calls = if graph
        .functions
        .is_sorted_by_key(|function| function.machine)
    {
        None
    } else {
        let mut calls: Vec<_> = graph
            .functions
            .iter()
            .map(|function| (function.machine, function))
            .collect();
        calls.sort_unstable_by_key(|(machine, _)| *machine);
        Some(calls)
    };
    let mut visited = vec![false; graph.functions.len()];
    let mut pending = vec![root];
    while let Some(machine) = pending.pop() {
        let (position, call_node) = match &sorted_calls {
            None => {
                let position = graph
                    .functions
                    .binary_search_by_key(&machine, |function| function.machine)
                    .map_err(|_| "entry call lacks a solved call graph")?;
                (position, &graph.functions[position])
            }
            Some(calls) => {
                let position = calls
                    .binary_search_by_key(&machine, |(id, _)| *id)
                    .map_err(|_| "entry call lacks a solved call graph")?;
                (position, calls[position].1)
            }
        };
        if visited[position] {
            continue;
        }
        visited[position] = true;
        if facts
            .park_boundaries_by_machine
            .iter()
            .any(|(entry_machine, boundaries)| {
                *entry_machine == machine && boundaries.contains(&boundary)
            })
        {
            return Err("native park is reachable without stepping an owned activation");
        }
        pending.extend(call_node.calls.iter().map(|call| call.target));
    }
    Ok(())
}

/// An ordinary process or callback entry has no activation owner in R12.
/// Follow its solved machine calls. A Step helper transfers to the selected
/// worker on a separate stack, so it deliberately introduces no edge here.
fn require_stepped_park(
    body: &frame_planning::PhysicalFrameProgram,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Result<()> {
    let root = body.instructions.entry;
    let graph = frame_planning::EntryStackProgramPlanning {
        frame: body,
        entry: root,
    }
    .plan()?;
    let sorted_calls = if graph
        .functions
        .is_sorted_by_key(|function| function.machine)
    {
        None
    } else {
        let mut calls: Vec<_> = graph
            .functions
            .iter()
            .map(|function| (function.machine, function))
            .collect();
        calls.sort_unstable_by_key(|(machine, _)| *machine);
        Some(calls)
    };
    let mut visited = vec![false; graph.functions.len()];
    let mut pending = vec![root];
    while let Some(machine) = pending.pop() {
        let (position, call_node) = match &sorted_calls {
            None => {
                let position = graph
                    .functions
                    .binary_search_by_key(&machine, |function| function.machine)
                    .map_err(|_| "entry call lacks a solved call graph")?;
                (position, &graph.functions[position])
            }
            Some(calls) => {
                let position = calls
                    .binary_search_by_key(&machine, |(id, _)| *id)
                    .map_err(|_| "entry call lacks a solved call graph")?;
                (position, calls[position].1)
            }
        };
        if visited[position] {
            continue;
        }
        visited[position] = true;
        let function = body
            .instructions
            .function(machine)
            .ok_or("entry call has no compiled function")?;
        if function
            .normalized_foreign_calls
            .iter()
            .any(|record| record.call.boundary == boundary)
        {
            return Err("native park is reachable without stepping an owned activation");
        }
        pending.extend(call_node.calls.iter().map(|call| call.target));
    }
    Ok(())
}

struct Wrapper<'a> {
    frame: &'a Frame,
    encoding: Encoding,
}
fn constant(code: &mut Ops, register: R, value: u64) {
    code.push(Op::Constant { register, value });
}
fn sub(home: Home, field: FixedField, byte_count: u32) -> Result<u32> {
    if field.bytes != byte_count
        || field
            .offset
            .checked_add(byte_count)
            .is_none_or(|end| end > home.1)
    {
        return Err("activation field exceeds its checked value");
    }
    home.0.checked_add(field.offset).ok_or(TRANSPORT)
}
impl Wrapper<'_> {
    fn destination(&self, field: FixedField) -> Result<Home> {
        Ok((sub(self.frame.result, field, field.bytes)?, field.bytes))
    }
    fn field(&self, code: &mut Ops, field: FixedField, source: Home) -> Result<()> {
        self.copy(code, source, self.destination(field)?)
    }
    fn copy(&self, code: &mut Ops, source: Home, destination: Home) -> Result<()> {
        if source.1 != destination.1 {
            return Err("fixed activation transport size differs from its case field");
        }
        for (offset, width) in words(source.1) {
            self.encoding
                .copy_word(code, source.0 + offset, destination.0 + offset, width)
                .map_err(|_| TRANSPORT)?;
        }
        Ok(())
    }
    fn clear_result(&self, code: &mut Ops) -> Result<()> {
        let scratch = self.encoding.scratch;
        constant(code, scratch, 0);
        for (offset, width) in words(self.frame.result.1) {
            self.encoding
                .memory(code, scratch, self.frame.result.0 + offset, width, false)
                .map_err(|_| TRANSPORT)?;
        }
        Ok(())
    }
    fn load(&self, code: &mut Ops, register: R, offset: u32) -> Result<()> {
        self.encoding
            .memory(code, register, offset, 8, true)
            .map_err(|_| TRANSPORT)
    }
    fn address(&self, code: &mut Ops, register: R, offset: u32) -> Result<()> {
        self.encoding
            .address_register(code, register, offset)
            .map_err(|_| TRANSPORT)
    }
    fn tag<const N: usize>(
        &self,
        code: &mut Ops,
        tag: FixedField,
        case: FixedCase<N>,
    ) -> Result<()> {
        let slot = sub(self.frame.result, tag, tag.bytes)?;
        let scratch = self.encoding.scratch;
        for (offset, width, bits) in tag_words(case.tag, tag.bytes)? {
            constant(code, scratch, bits);
            let at = slot.checked_add(offset).ok_or(TRANSPORT)?;
            self.encoding
                .memory(code, scratch, at, width, false)
                .map_err(|_| TRANSPORT)?;
        }
        Ok(())
    }
}
fn tag_words(value: u64, width: u32) -> Result<impl Iterator<Item = (u32, u8, u64)>> {
    if !(1..=8).contains(&width) || (width < 8 && value >> (width * 8) != 0) {
        return Err("activation tag exceeds its checked field");
    }
    Ok(words(width).map(move |(start, chunk)| {
        let mask = u64::MAX >> (64 - u32::from(chunk) * 8);
        (start, chunk, (value >> (start * 8)) & mask)
    }))
}

// Decompose a byte span into the largest power-of-two access widths (8, 4, 2, 1)
// so copies and tag writes never touch bytes past the declared field extent.
fn words(len: u32) -> impl Iterator<Item = (u32, u8)> {
    let mut offset = 0;
    std::iter::from_fn(move || {
        let width = [8u8, 4, 2, 1]
            .into_iter()
            .find(|&candidate_width| u32::from(candidate_width) <= len - offset)?;
        let start = offset;
        offset += u32::from(width);
        Some((start, width))
    })
}

#[cfg(test)]
mod tag_tests {
    use super::tag_words;

    #[test]
    fn native_activation_tags_use_every_declared_byte_and_stop_at_the_payload() {
        assert_eq!(tag_words(42, 1).unwrap().collect::<Vec<_>>(), [(0, 1, 42)]);
        assert_eq!(
            tag_words(0x12_34_56, 3).unwrap().collect::<Vec<_>>(),
            [(0, 2, 0x3456), (2, 1, 0x12)]
        );
        assert_eq!(
            tag_words(u64::MAX, 8).unwrap().collect::<Vec<_>>(),
            [(0, 8, u64::MAX)]
        );
        assert!(tag_words(256, 1).is_err());
    }
}
