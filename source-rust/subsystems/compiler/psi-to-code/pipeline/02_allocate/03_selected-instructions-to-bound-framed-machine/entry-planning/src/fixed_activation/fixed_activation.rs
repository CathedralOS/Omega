// Lay out a single caller-owned fixed or split activation buffer and measure
// its physical stack demand before emitting any transfer stubs.
//
// Each activation buffer starts with the target's fixed control block, followed
// by optional argument and result homes (borrowed references store only an
// 8-byte pointer rather than copying the referent), and finally the aligned
// worker stack. In `Fixed` mode the full reachable worker call graph runs on
// that retained stack. In `Split` mode we compute the reverse-transitive
// `may_suspend` closure from `Park` and `ParkLease` sites: only suspending
// machines stay on the retained stack, while every non-suspending callee called
// from a suspending machine is measured separately to size a transient
// execution stack (plus target-specific switch-stub overhead). We also scan the
// post-allocation machine code of every reachable worker to verify it never
// defines or clobbers the private execution owner register (`r12` on x86-64,
// `x19` on AArch64) that `Park` reads.
//
// Geometry alone is not a platform switch permit. This module only measures
// offsets, alignments, and call-graph bounds for x86-64 and AArch64; callbacks
// with independent stack demands are refused until their measured physical body
// is supplied.
//
// Packing and fit-check unit tests live in `tests.rs` (and `seen_callee_set_tests`
// below); caller-ABI wrapper generation lives in `wrapper.rs`.
mod wrapper;
use crate::{
    callable_entry::PlannedCallableEntryTransport,
    native_foreign_bridge::{self, InlineJob, NativeForeignBridgeRequest},
};
use calling_conventions::{CallingPolicy, EntryControl, ValueShape};
use machine_code::physical_stack::{StackEntry, derive_physical_stack_demand};
pub use wrapper::plan_streamed_call;

use physical_recipes::fixed_activation::{
    FixedControlLayout, FixedTransfer, FixedTransferPlan, SplitSwitchSite,
};
use terminal_psi::TerminalActivationStorage;
const WORD: u32 = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedActivationLayout {
    argument_offset: u64, // Byte offset of the job argument home from the aligned buffer base.
    result_offset: u64,   // Byte offset of the worker result home from the aligned buffer base.
    stack_bottom: u64,    // Low byte offset of the retained worker stack; aligned to `alignment`.
    stack_top: u64, // Total buffer size and initial descending stack pointer offset; fits in signed i32 for target displacements.
    alignment: u64, // Power-of-two base alignment required for the buffer (at least 16).
}

impl FixedActivationLayout {
    #[cfg(feature = "test-support")]
    pub const fn stack_range(&self) -> std::ops::Range<u64> {
        self.stack_bottom..self.stack_top
    }
    #[cfg(feature = "test-support")]
    pub const fn alignment(&self) -> u64 {
        self.alignment
    }

    fn measure_with_source(
        frame: &frame_planning::PhysicalFrameProgram,
        entry: PlannedCallableEntryTransport,
        storage: TerminalActivationStorage,
        streamed: Option<(
            &[frame_planning::streaming::StreamedStackFunctionRecord],
            &frame_planning::streaming::StreamedFixedActivationFacts,
        )>,
    ) -> Result<(Self, FixedTransfer), &'static str> {
        let entry = entry.into_parts();
        let call = &entry.context.inbound.call;
        if frame.instructions.psi != entry.context.psi
            || entry
                .cpu
                .require_body(
                    frame,
                    entry.context.entry,
                    entry.context.inbound.state.preemption,
                )
                .is_err()
        {
            return Err("fixed activation entry belongs to another physical worker");
        }
        let target = frame.instructions.target;
        let expected_policy = CallingPolicy::native_for_target(target);
        let expected_shadow = match expected_policy {
            CallingPolicy::MicrosoftX64 => 32,
            CallingPolicy::SystemVAMD64
            | CallingPolicy::Aapcs64
            | CallingPolicy::LinuxSyscallX86_64
            | CallingPolicy::LinuxSyscallAarch64
            | CallingPolicy::DarwinAapcs64
            | CallingPolicy::Wasm32Core
            | CallingPolicy::Wasm64Core
            | CallingPolicy::WasmCanonicalAbi
            | CallingPolicy::Alpha
            | CallingPolicy::RiscvLp64d
            | CallingPolicy::LinuxSyscallRiscv64 => 0,
        };
        if !matches!(
            target.architecture,
            target::Architecture::X86_64 | target::Architecture::Aarch64
        ) || call.policy != expected_policy
            || call.entry_control != EntryControl::CallReturn
            || call.stack_alignment != 16
            || call.shadow_bytes != expected_shadow
        {
            return Err("fixed activation has no stack-transfer layout for this target entry");
        }
        let control = FixedControlLayout::for_target(target);
        let argument = match call.parameters.as_slice() {
            [] => None, // An erased job needs no payload home.
            [argument] => Some(argument),
            _ => return Err("fixed activation requires its single checked job argument"),
        };
        let argument = argument.map(|value| value.shape);
        let result = call.result.as_ref().map(|value| value.shape);
        let abi = frame
            .instructions
            .contracts
            .function_abi(entry.context.entry)
            .ok_or("fixed worker lacks its published argument types")?;
        let foreign = abi
            .ordinary_entry
            .as_deref()
            .ok_or("fixed worker has no closed native calling plan")?;
        if foreign.plan() != &entry.context.inbound {
            return Err("the fixed worker has a different published calling convention");
        }
        if abi.scalar_parameters.len() > 1 {
            return Err("fixed worker requires one job");
        }
        let scalar_parameters = argument
            .into_iter()
            .map(|_| abi.scalar_parameters.first().map(|value| value.scalar_type))
            .collect();
        let homes = Self::pack(
            control.control_bytes,
            argument,
            result,
            0,
            u64::from(call.stack_alignment),
        )?;
        let argument_offset = u32::try_from(homes.argument_offset)
            .map_err(|_| "fixed argument address exceeds target displacement")?;
        let result_offset = u32::try_from(homes.result_offset)
            .map_err(|_| "fixed result address exceeds target displacement")?;
        let marshal = native_foreign_bridge::plan_call(
            &NativeForeignBridgeRequest {
                target: frame.instructions.target,
                foreign: foreign.clone(),
                scalar_parameters,
            },
            Some(InlineJob {
                argument: argument_offset,
                result: result_offset,
            }),
        )
        .map_err(|_| "fixed worker cannot transport its job or result")?;
        let bridge_bytes = entry.bridge.as_ref().map_or(0, |bridge| {
            u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias())
        });
        let program = match streamed {
            Some((stack_records, _)) => frame_planning::streaming::finalize_physical_stack_program(
                stack_records,
                &frame.instructions.contracts,
                frame.instructions.psi,
                frame.instructions.target,
                entry.context.entry,
            )?,
            None => frame_planning::EntryStackProgramPlanning {
                frame,
                entry: entry.context.entry,
            }
            .plan()?,
        };
        // A callback with independent stack demands needs its own measured
        // physical body. Until that body is supplied, composition refuses it.
        let body = derive_physical_stack_demand(
            &program,
            StackEntry::Primary(entry.context.entry),
            vec![],
        )
        .map_err(|_| "fixed activation cannot close the physical worker call graph")?;
        // A callee-saved register can be reused inside an ordinary machine.
        // Park reads this private owner at the call, so verify the actual worker
        // code after register allocation, including every callable descendant.
        if let Some((_, facts)) = streamed {
            if facts
                .owner_register_clobbered_machines
                .iter()
                .any(|machine| body.contributing_machines().contains(machine))
            {
                return Err("fixed worker modifies its live execution owner register");
            }
        } else {
            let owner_register = match target.architecture {
                target::Architecture::X86_64 => {
                    target_x86_64::validated_x86_64_physical_register_model()
                        .model()
                        .view_named("r12")
                }
                target::Architecture::Aarch64 => {
                    target_aarch64::validated_aarch64_physical_register_model()
                        .model()
                        .view_named("x19")
                }
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => None,
            }
            .ok_or("fixed activation has no execution owner register")?;
            for machine in frame
                .instructions
                .machine
                .functions()
                .iter()
                .filter(|machine| body.contributing_machines().contains(&machine.machine))
            {
                if machine.instructions().any(|row| {
                    row.unit_defs
                        .iter()
                        .chain(&row.unit_clobbers)
                        .any(|unit| owner_register.units.contains(unit))
                }) {
                    return Err("fixed worker modifies its live execution owner register");
                }
            }
        }
        let linkage_overhead = match target.architecture {
            // The step calls the job adapter, which calls the selected entry.
            target::Architecture::X86_64 => 2 * u64::from(WORD) + u64::from(call.shadow_bytes),
            // AArch64 `bl` uses x30 rather than pushing return addresses; keep a 16B
            // cushion for the job adapter's saved link register if any.
            target::Architecture::Aarch64 => 2 * u64::from(WORD),
            target::Architecture::Alpha
            | target::Architecture::Riscv64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => 0,
        };
        let entry_overhead = bridge_bytes
            .checked_add(u64::from(marshal.frame_bytes) + linkage_overhead)
            .ok_or("fixed activation entry overhead overflows")?;
        let full_stack = body
            .ceiling_bytes()
            .ok_or("fixed activation needs a bounded worker call graph")?
            .checked_add(entry_overhead)
            .ok_or("fixed activation entry stack size overflows")?;
        let stack_alignment =
            u64::from(body.stack_alignment()).max(u64::from(call.stack_alignment));

        let may_suspend = match streamed {
            Some((_, facts)) => compute_may_suspend_from_roots(&facts.park_machines, &program),
            None => compute_may_suspend(frame, &program),
        };
        if !may_suspend.is_empty() {
            let shared_frame = frame.frame.shared_plan();
            for function in &shared_frame.functions {
                if function.aarch64_dit_save_offset_bytes.is_some()
                    && body.contributing_machines().contains(&function.machine)
                    && may_suspend.contains(function.machine)
                {
                    return Err(
                        "active AArch64 DIT timing interval cannot cross a suspension park boundary",
                    );
                }
            }
        }

        let (
            root_may_suspend,
            retained_stack,
            retained_alignment,
            execution_stack_bytes,
            execution_alignment,
            split_switches,
        ) = match storage {
            TerminalActivationStorage::Fixed => {
                (true, full_stack, stack_alignment, 0u32, 16u32, Vec::new())
            }
            TerminalActivationStorage::Split => {
                let root_may_suspend = may_suspend.contains(entry.context.entry);
                if !root_may_suspend {
                    let exec_bytes = full_stack
                        .checked_next_multiple_of(stack_alignment)
                        .and_then(|bytes| u32::try_from(bytes).ok())
                        .ok_or("split execution stack exceeds target displacement range")?;
                    let exec_align = u32::try_from(stack_alignment)
                        .map_err(|_| "invalid split execution alignment")?;
                    (
                        false,
                        0,
                        u64::from(call.stack_alignment),
                        exec_bytes,
                        exec_align,
                        Vec::new(),
                    )
                } else {
                    let shared_frame = frame.frame.shared_plan();
                    let mut shared_frame_functions_by_machine: Vec<(
                        semantic_vocabulary::MachineId,
                        usize,
                    )> = shared_frame
                        .functions
                        .iter()
                        .enumerate()
                        .map(|(function_index, function)| (function.machine, function_index))
                        .collect();
                    if !shared_frame_functions_by_machine.is_sorted_by_key(|&(machine, _)| machine)
                    {
                        shared_frame_functions_by_machine
                            .sort_unstable_by_key(|&(machine, _)| machine);
                    }
                    let mut program_functions_by_machine: Vec<(
                        semantic_vocabulary::MachineId,
                        usize,
                    )> = program
                        .functions
                        .iter()
                        .enumerate()
                        .map(|(function_index, function)| (function.machine, function_index))
                        .collect();
                    if !program_functions_by_machine.is_sorted_by_key(|&(machine, _)| machine) {
                        program_functions_by_machine.sort_unstable_by_key(|&(machine, _)| machine);
                    }
                    let mut seen_callees = SeenCalleeSet::default();
                    let mut switches = Vec::new();
                    let mut max_exec: u64 = 0;
                    let mut exec_align: u64 = u64::from(call.stack_alignment);
                    // Suspension propagates to all callers. Every path to a
                    // suspending machine therefore stays on the retained stack.
                    // Visit those callers in the full demand's machine order
                    // while we can still follow their execution-stack calls.
                    for &caller in body.contributing_machines() {
                        if !may_suspend.contains(caller) {
                            continue;
                        }
                        let outgoing_copy = shared_frame_functions_by_machine
                            .binary_search_by_key(&caller, |&(machine, _)| machine)
                            .ok()
                            .map_or(0, |slot| {
                                let function = &shared_frame.functions
                                    [shared_frame_functions_by_machine[slot].1];
                                let area = &function.outgoing_abi_area;
                                area.byte_size.saturating_sub(u64::from(area.shadow_bytes))
                            });
                        let outgoing_copy_u32 = u32::try_from(outgoing_copy)
                            .map_err(|_| "split switch outgoing arguments exceed u32")?;
                        let stub_overhead = match target.architecture {
                            target::Architecture::X86_64 => {
                                let base = u64::from(call.shadow_bytes) + outgoing_copy + 8;
                                base.checked_next_multiple_of(16)
                                    .and_then(|bytes| bytes.checked_add(8))
                                    .ok_or("split switch stub frame overflows")?
                            }
                            target::Architecture::Aarch64 => (outgoing_copy + 16)
                                .checked_next_multiple_of(16)
                                .ok_or("split switch stub frame overflows")?,
                            target::Architecture::Alpha
                            | target::Architecture::Riscv64
                            | target::Architecture::Wasm32
                            | target::Architecture::Wasm64 => {
                                return Err(
                                    "split switch stub overhead is not supported on this target",
                                );
                            }
                        };
                        let Some(calls) = program_functions_by_machine
                            .binary_search_by_key(&caller, |&(machine, _)| machine)
                            .ok()
                            .map(|slot| {
                                &program.functions[program_functions_by_machine[slot].1].calls
                            })
                        else {
                            continue;
                        };
                        seen_callees.clear();
                        for call_edge in calls {
                            let callee = call_edge.target;
                            if may_suspend.contains(callee) {
                                continue;
                            }
                            if !seen_callees.insert(callee) {
                                continue;
                            }
                            let callee_body = derive_physical_stack_demand(
                                &program,
                                StackEntry::Cohort {
                                    primary: entry.context.entry,
                                    member: callee,
                                },
                                vec![],
                            )
                            .map_err(|_| "split activation cannot bound non-suspending callee")?;
                            let callee_bytes = callee_body
                                .ceiling_bytes()
                                .ok_or("split activation callee needs a bounded stack")?
                                .checked_add(stub_overhead)
                                .ok_or("split execution stack size overflows")?;
                            max_exec = max_exec.max(callee_bytes);
                            exec_align = exec_align.max(u64::from(callee_body.stack_alignment()));
                            switches.push(SplitSwitchSite {
                                caller,
                                callee,
                                outgoing_copy_bytes: outgoing_copy_u32,
                            });
                        }
                    }
                    // The switch sites now own the information we need from
                    // the removed edges. Reuse the worker graph for its last query.
                    let mut program = program;
                    retain_suspending_calls(&mut program, &may_suspend);
                    let retained_body = derive_physical_stack_demand(
                        &program,
                        StackEntry::Primary(entry.context.entry),
                        vec![],
                    )
                    .map_err(|_| "split activation cannot bound retained call graph")?;
                    let retained_stack = retained_body
                        .ceiling_bytes()
                        .ok_or("split activation needs a bounded retained call graph")?
                        .checked_add(entry_overhead)
                        .ok_or("split retained stack size overflows")?;
                    let retained_alignment = u64::from(retained_body.stack_alignment())
                        .max(u64::from(call.stack_alignment));

                    let exec_bytes = if max_exec == 0 {
                        0
                    } else {
                        max_exec
                            .checked_next_multiple_of(exec_align)
                            .and_then(|bytes| u32::try_from(bytes).ok())
                            .ok_or("split execution stack exceeds target displacement range")?
                    };
                    let exec_align = u32::try_from(exec_align)
                        .map_err(|_| "invalid split execution alignment")?;
                    (
                        true,
                        retained_stack,
                        retained_alignment,
                        exec_bytes,
                        exec_align,
                        switches,
                    )
                }
            }
        };

        let layout = Self::pack(
            control.control_bytes,
            argument,
            result,
            retained_stack,
            retained_alignment,
        )?;
        // Target stack-setup instructions encode `stack_top` as a signed 32-bit displacement.
        let displacement = i32::try_from(layout.stack_top)
            .map_err(|_| "fixed worker stack exceeds the target displacement range")?;
        let transfer = FixedTransfer {
            target,
            psi: frame.instructions.psi,
            storage,
            worker: entry.context.entry,
            root_may_suspend,
            stack_top: displacement as u32,
            alignment: u32::try_from(layout.alignment).map_err(|_| "invalid fixed alignment")?,
            execution_stack_bytes,
            execution_alignment,
            argument_offset,
            argument_bytes: argument.map_or(0, native_foreign_bridge::extent),
            result_offset,
            result_bytes: result.map_or(0, native_foreign_bridge::extent),
            job: marshal.instructions,
            split_switches,
        };
        Ok((layout, transfer))
    }

    fn pack(
        control_bytes: u32,
        argument: Option<ValueShape>,
        result: Option<ValueShape>,
        stack: u64,
        stack_alignment: u64,
    ) -> Result<Self, &'static str> {
        let mut end = u64::from(control_bytes);
        let mut alignment = u64::from(16u32);
        let mut reserve = |bytes: u64, align: u64| -> Result<u64, &'static str> {
            if !align.is_power_of_two() {
                return Err("fixed activation home has invalid alignment");
            }
            alignment = alignment.max(align);
            let offset = end
                .checked_next_multiple_of(align)
                .ok_or("fixed activation home alignment overflows")?;
            end = offset
                .checked_add(bytes)
                .ok_or("fixed activation home size overflows")?;
            Ok(offset)
        };
        let mut home = |value: Option<ValueShape>| match value {
            // A borrow retains its pointer, not a copy of the referent.
            Some(shape)
                if matches!(
                    shape.class,
                    calling_conventions::ValueClass::BorrowedReference
                        | calling_conventions::ValueClass::BorrowedScalarReference
                ) =>
            {
                reserve(u64::from(WORD), u64::from(WORD))
            }
            Some(shape) => reserve(u64::from(shape.byte_size), u64::from(shape.alignment)),
            None => reserve(0, 1),
        };
        let argument_offset = home(argument)?;
        let result_offset = home(result)?;
        let stack_bottom = reserve(stack, stack_alignment)?;
        let stack_top = end
            .checked_next_multiple_of(stack_alignment)
            .ok_or("fixed activation stack top overflows")?;
        Ok(Self {
            argument_offset,
            result_offset,
            stack_bottom,
            stack_top,
            alignment,
        })
    }

    /// Check the full view before consuming the job or writing either context.
    /// The retained loan, not a successful numeric check, provides custody.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fits(&self, base: u64, available: u64) -> bool {
        base != 0
            && base
                .checked_next_multiple_of(self.alignment)
                .and_then(|aligned| aligned.checked_add(self.stack_top))
                .zip(base.checked_add(available))
                .is_some_and(|(required, end)| required <= end)
    }
}

fn retain_suspending_calls(
    program: &mut machine_code::physical_stack::PhysicalStackProgram,
    may_suspend: &arena::IdSet<semantic_vocabulary::MachineId>,
) {
    for function in &mut program.functions {
        if may_suspend.contains(function.machine) {
            function
                .calls
                .retain(|edge| may_suspend.contains(edge.target));
        }
    }
}

fn compute_may_suspend(
    frame: &frame_planning::PhysicalFrameProgram,
    program: &machine_code::physical_stack::PhysicalStackProgram,
) -> arena::IdSet<semantic_vocabulary::MachineId> {
    use target_vocabulary::FixedActivationAction as Action;
    let mut roots = Vec::new();
    for function in &frame.instructions.functions {
        if function.normalized_foreign_calls.iter().any(|call| {
            call.call.binding.fixed_activation().is_some_and(|fixed| {
                matches!(fixed.action, Action::Park { .. } | Action::ParkLease { .. })
            })
        }) {
            roots.push(function.machine);
        }
    }
    compute_may_suspend_from_roots(&roots, program)
}

fn compute_may_suspend_from_roots(
    park_machines: &[semantic_vocabulary::MachineId],
    program: &machine_code::physical_stack::PhysicalStackProgram,
) -> arena::IdSet<semantic_vocabulary::MachineId> {
    let mut may_suspend = arena::IdSet::<semantic_vocabulary::MachineId>::default();
    let mut suspending_worklist = Vec::<semantic_vocabulary::MachineId>::new();
    for &machine in park_machines {
        if !may_suspend.contains(machine) {
            may_suspend.insert(machine);
            suspending_worklist.push(machine);
        }
    }
    if suspending_worklist.is_empty() {
        return may_suspend;
    }
    let mut reverse_callers_by_callee = Vec::<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::MachineId,
    )>::new();
    for function in &program.functions {
        if may_suspend.contains(function.machine) {
            continue;
        }
        for call in &function.calls {
            reverse_callers_by_callee.push((call.target, function.machine));
        }
    }
    if !reverse_callers_by_callee.is_sorted_by_key(|&(callee, _)| callee) {
        reverse_callers_by_callee.sort_unstable_by_key(|&(callee, _)| callee);
    }
    while let Some(callee) = suspending_worklist.pop() {
        let start = reverse_callers_by_callee.partition_point(|&(target, _)| target < callee);
        for &(target, caller) in &reverse_callers_by_callee[start..] {
            if target != callee {
                break;
            }
            if !may_suspend.contains(caller) {
                may_suspend.insert(caller);
                suspending_worklist.push(caller);
            }
        }
    }
    may_suspend
}

/// Bind a Fixed or Split activation transfer from streamed compact facts.
pub fn plan_streamed_transfer_for_storage(
    frame: &frame_planning::PhysicalFrameProgram,
    entry: PlannedCallableEntryTransport,
    storage: TerminalActivationStorage,
    stack_records: &[frame_planning::streaming::StreamedStackFunctionRecord],
    facts: &frame_planning::streaming::StreamedFixedActivationFacts,
) -> Result<
    (
        FixedActivationLayout,
        FixedTransferPlan<crate::PhysicalRecipeOrigin>,
    ),
    &'static str,
> {
    let (layout, transfer) = FixedActivationLayout::measure_with_source(
        frame,
        entry,
        storage,
        Some((stack_records, facts)),
    )?;
    let plan = FixedTransferPlan::from_planner(crate::PhysicalRecipeOrigin(()), transfer);
    Ok((layout, plan))
}

/// Bind the stack switch to the same machine whose frames and ABI were measured.
#[cfg(feature = "test-support")]
pub fn plan_transfer(
    frame: &frame_planning::PhysicalFrameProgram,
    entry: PlannedCallableEntryTransport,
) -> Result<
    (
        FixedActivationLayout,
        FixedTransferPlan<crate::PhysicalRecipeOrigin>,
    ),
    &'static str,
> {
    let storage = TerminalActivationStorage::Fixed;
    let (layout, transfer) =
        FixedActivationLayout::measure_with_source(frame, entry, storage, None)?;
    let plan = FixedTransferPlan::from_planner(crate::PhysicalRecipeOrigin(()), transfer);
    Ok((layout, plan))
}

#[derive(Default)]
struct SeenCalleeSet {
    inline_words: [u64; 4], // 256-bit bitmap covering dense MachineIds < 256 without heap allocation.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed linear-probing table for MachineIds >= 256; 0 is the empty sentinel (MachineId is nonzero).
    overflow_count: usize, // Occupied entries in `overflow_slots`; grown at 75% load.
}

impl SeenCalleeSet {
    #[inline]
    fn clear(&mut self) {
        self.inline_words = [0; 4];
        if self.overflow_count > 0 {
            if let Some(slots) = self
                .overflow_slots
                .as_mut()
                .and_then(std::sync::Arc::get_mut)
            {
                slots.fill(0);
            }
            self.overflow_count = 0;
        }
    }

    #[inline]
    fn insert(&mut self, callee: semantic_vocabulary::MachineId) -> bool {
        let callee_raw = callee.get();
        if callee_raw < 256 {
            let word_index = (callee_raw >> 6) as usize;
            let bit_mask = 1u64 << (callee_raw & 63);
            let word = &mut self.inline_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            return true;
        }
        self.insert_overflow(callee_raw)
    }

    fn insert_overflow(&mut self, callee_raw: u64) -> bool {
        debug_assert!(callee_raw >= 256);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow callee table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_callee_raw(callee_raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = callee_raw;
                self.overflow_count += 1;
                return true;
            }
            if existing == callee_raw {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_callee_raw(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

// SplitMix64 finalizer to spread high MachineIds across the power-of-two overflow table.
#[inline]
fn mix_callee_raw(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod seen_callee_set_tests {
    use super::SeenCalleeSet;
    use semantic_vocabulary::MachineId;

    #[test]
    fn seen_callee_set_clears_and_deduplicates_inline_and_overflow() {
        let mut seen = SeenCalleeSet::default();
        for raw in [255u64, 5, 64, 128, 1] {
            assert!(seen.insert(MachineId::new(raw).unwrap()));
        }
        assert!(seen.overflow_slots.is_none());
        assert!(!seen.insert(MachineId::new(64).unwrap()));
        for step in (0..40u64).rev() {
            assert!(seen.insert(MachineId::new(4_000 + step * 3).unwrap()));
        }
        assert!(!seen.insert(MachineId::new(4_000 + 21 * 3).unwrap()));
        seen.clear();
        assert_eq!(seen.overflow_count, 0);
        assert!(seen.insert(MachineId::new(64).unwrap()));
        assert!(seen.insert(MachineId::new(4_000 + 21 * 3).unwrap()));
    }
}
