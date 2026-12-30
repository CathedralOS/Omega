// Closed-world interprocedural register allocation (IPRA): bottom-up exact
// callee clobber sets and caller allocation-legality refinement.
//
// Direct internal calls (`SelectedCallTarget::Machine(callee)`) to acyclic,
// non-hardware-entry internal functions only clobber the physical register
// units that the finalized callee actually writes (transitively across its own
// callees), minus ABI callee-saved units that the callee's prologue/epilogue
// preserves, plus target frame-protocol scratch registers (AArch64 `x16`/`x17`).
//
// External/FFI calls (`NormalizedForeignCall`), indirect calls
// (`SelectedCallTarget::Callable`), calls to hardware entries, and calls into
// any recursive cycle conservatively fall back to the full target ABI clobber
// set.

use std::borrow::Cow;
use std::sync::Arc;

use register_environment::{ValidatedTargetRegisterEnvironment, selected_abi_preservation};
use register_homes::{
    AllocatorAvailabilityIdentity, AllocatorAvailabilityPolicy, FunctionAllocationLegality,
    FunctionRegisterHomes, VirtualLegalitySpan, VirtualRegisterAllocationLegality,
};
use register_model::{
    RegisterOperandAccess, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instruction_analyses::{
    ValidatedAllocatorAvailability, materialize_allocator_availability,
};
use selected_instructions::{
    ArchitecturalUnitActionKind, FunctionLiveRanges, LiveRangePoint, SelectedBlockId,
    SelectedFunction, SelectedInstructionPlan, terminator_instruction,
};
use semantic_vocabulary::MachineId;
use target::Architecture;

use crate::register_mask::{RegisterMask, UnitBitSet};

/// Bottom-up (callee-before-caller) allocation order over `SelectedInstructionPlan`.
#[derive(Debug, Clone)]
pub(crate) struct CallGraphOrder {
    /// Functions in reverse topological order (leaves first, callers after callees).
    pub(crate) entries: Vec<CallGraphOrderEntry>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CallGraphOrderEntry {
    pub(crate) index: usize,
    /// True iff the function is in a singleton acyclic SCC (no self-recursion,
    /// no mutual recursion) and is not a hardware entry.
    pub(crate) ipra_eligible: bool,
    /// True iff the function is a small IPRA-eligible leaf with at least one direct
    /// non-tail internal caller (`SelectedCallTarget::Machine`), so avoiding argument
    /// register clobbers lets callers keep arguments resident across calls.
    /// Tail-only leaves are excluded because a tail caller has no live values across
    /// the tail call and already allocates in argument registers as a non-leaf;
    /// steering a tail-only leaf into `x8..x15` would instead widen the transitive
    /// clobber set seen by callers of the tail-calling wrapper.
    pub(crate) preserve_arg_regs: bool,
    /// True iff at least one other internal function reaches this function via a
    /// direct non-tail internal call (`SelectedCallTarget::Machine`). Used by
    /// streaming Stage 06 to evaluate `preserve_arg_regs` against the post-Stage-05
    /// register count and call presence.
    pub(crate) has_direct_internal_nontail_caller: bool,
}

/// Dependency DAG over the acyclic internal call graph for dynamic work-stealing
/// streaming IPRA. Callers wait only on their own direct `ipra_eligible` callees
/// to finish Stage 06 instead of blocking on whole-program wave barriers.
#[derive(Debug, Clone)]
pub(crate) struct CallGraphDag {
    /// Per-function scheduling metadata indexed by `sorted_index` (`0..count`).
    pub(crate) entries: Vec<CallGraphOrderEntry>,
    /// Bottom-up reverse topological order (callees before callers) for `O(V + E)`
    /// critical-path weight computation.
    pub(crate) topo_order: Vec<usize>,
    /// Number of unique `ipra_eligible` direct callees (`callee != caller`) that
    /// must finish Stage 06 before `caller` becomes ready.
    pub(crate) dep_counts: Vec<u32>,
    /// CSR offsets (`count + 1`) into `dependent_targets` for each callee.
    pub(crate) dependent_offsets: Vec<usize>,
    /// Unique callers waiting on each `ipra_eligible` callee.
    pub(crate) dependent_targets: Vec<usize>,
}

impl CallGraphDag {
    pub(crate) fn compute(
        summaries: &[selected_instructions::SelectedCallSummary],
        contracts: &selected_instructions::SelectedProgramContracts,
    ) -> Self {
        let count = summaries.len();
        if count == 0 {
            return Self {
                entries: Vec::new(),
                topo_order: Vec::new(),
                dep_counts: Vec::new(),
                dependent_offsets: vec![0],
                dependent_targets: Vec::new(),
            };
        }
        let summary_refs: Vec<&selected_instructions::SelectedCallSummary> =
            summaries.iter().collect();
        let order = CallGraphOrder::order(&summary_refs, contracts);
        let mut positions: Vec<(MachineId, usize)> = summaries
            .iter()
            .enumerate()
            .map(|(index, summary)| (summary.machine, index))
            .collect();
        if !positions.is_sorted_by_key(|row| row.0) {
            positions.sort_unstable_by_key(|row| row.0);
        }
        let mut entries = vec![
            CallGraphOrderEntry {
                index: 0,
                ipra_eligible: false,
                preserve_arg_regs: false,
                has_direct_internal_nontail_caller: false,
            };
            count
        ];
        let mut topo_order = Vec::with_capacity(count);
        for entry in order.entries {
            entries[entry.index] = entry;
            topo_order.push(entry.index);
        }

        let mut dep_counts = vec![0u32; count];
        let mut dependent_counts = vec![0usize; count];
        let mut callee_scratch = Vec::new();
        let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
        for (caller_index, summary) in summaries.iter().enumerate() {
            callee_scratch.clear();
            for &(callee_machine, _non_tail) in &summary.direct {
                if callee_machine == summary.machine {
                    continue;
                }
                if let Ok(position) = positions.binary_search_by_key(&callee_machine, |row| row.0) {
                    let callee_index = positions[position].1;
                    if entries[callee_index].ipra_eligible {
                        callee_scratch.push(callee_index);
                    }
                }
            }
            if callee_scratch.len() > 1 {
                callee_scratch.sort_unstable();
                callee_scratch.dedup();
            }
            dep_counts[caller_index] = callee_scratch.len() as u32;
            for &callee_index in &callee_scratch {
                dependent_counts[callee_index] += 1;
                reverse_edges.push((callee_index, caller_index));
            }
        }

        let mut dependent_offsets = Vec::with_capacity(count + 1);
        let mut total_edges = 0usize;
        for &degree in &dependent_counts {
            dependent_offsets.push(total_edges);
            total_edges += degree;
        }
        dependent_offsets.push(total_edges);
        let mut dependent_targets = vec![0usize; total_edges];
        let mut write_cursors = dependent_offsets[..count].to_vec();
        for (callee_index, caller_index) in reverse_edges {
            let slot = write_cursors[callee_index];
            dependent_targets[slot] = caller_index;
            write_cursors[callee_index] = slot + 1;
        }
        Self {
            entries,
            topo_order,
            dep_counts,
            dependent_offsets,
            dependent_targets,
        }
    }
}

impl CallGraphOrder {
    pub(crate) fn compute(plan: &SelectedInstructionPlan) -> Self {
        let summaries: Vec<_> = plan.functions.call_summaries().collect();
        Self::order(&summaries, &plan.contracts)
    }

    fn order(
        summaries: &[&selected_instructions::SelectedCallSummary],
        contracts: &selected_instructions::SelectedProgramContracts,
    ) -> Self {
        let count = summaries.len();
        let mut positions: Vec<_> = summaries
            .iter()
            .enumerate()
            .map(|(index, summary)| (summary.machine, index))
            .collect();
        if !positions.is_sorted() {
            positions.sort_unstable();
        }
        let mut adj_offsets = Vec::with_capacity(count + 1);
        let mut adj_targets = Vec::with_capacity(count);
        let mut self_loop = vec![false; count];
        let mut has_direct_internal_nontail_caller = vec![false; count];
        for (caller, summary) in summaries.iter().enumerate() {
            let start = adj_targets.len();
            adj_offsets.push(start);
            for &(machine, non_tail) in &summary.direct {
                if machine == summary.machine {
                    self_loop[caller] = true;
                    continue;
                }
                if let Ok(position) = positions.binary_search_by_key(&machine, |row| row.0) {
                    let index = positions[position].1;
                    has_direct_internal_nontail_caller[index] |= non_tail;
                    adj_targets.push(index);
                }
            }
            let targets = &mut adj_targets[start..];
            if !targets.is_sorted() {
                targets.sort_unstable();
            }
            let mut write = start;
            for read in start..adj_targets.len() {
                if write == start || adj_targets[read] != adj_targets[write - 1] {
                    adj_targets[write] = adj_targets[read];
                    write += 1;
                }
            }
            adj_targets.truncate(write);
        }
        drop(positions);
        adj_offsets.push(adj_targets.len());

        // Iterative Tarjan's SCC produces components in reverse topological order
        // (leaves first, callers after callees).
        let mut next_index = 0u32;
        let mut indices = vec![u32::MAX; count];
        let mut lowlink = vec![0u32; count];
        let mut on_stack = vec![false; count];
        let mut tarjan_stack = Vec::with_capacity(count);
        let mut call_stack: Vec<(usize, usize)> = Vec::new();
        let mut cycle_scc: Vec<usize> = Vec::new();
        let mut entries = Vec::with_capacity(count);

        for start in 0..count {
            if indices[start] != u32::MAX {
                continue;
            }
            indices[start] = next_index;
            lowlink[start] = next_index;
            next_index += 1;
            tarjan_stack.push(start);
            on_stack[start] = true;
            call_stack.push((start, adj_offsets[start]));

            while let Some((node, edge_pos)) = call_stack.last_mut() {
                let node = *node;
                let edge_end = adj_offsets[node + 1];
                if *edge_pos < edge_end {
                    let neighbor = adj_targets[*edge_pos];
                    *edge_pos += 1;
                    if indices[neighbor] == u32::MAX {
                        indices[neighbor] = next_index;
                        lowlink[neighbor] = next_index;
                        next_index += 1;
                        tarjan_stack.push(neighbor);
                        on_stack[neighbor] = true;
                        call_stack.push((neighbor, adj_offsets[neighbor]));
                    } else if on_stack[neighbor] {
                        lowlink[node] = lowlink[node].min(indices[neighbor]);
                    }
                } else {
                    call_stack.pop();
                    if let Some(&(parent, _)) = call_stack.last() {
                        lowlink[parent] = lowlink[parent].min(lowlink[node]);
                    }
                    if lowlink[node] == indices[node] {
                        let Some(first_member) = tarjan_stack.pop() else {
                            continue;
                        };
                        on_stack[first_member] = false;
                        if first_member == node {
                            let summary = &summaries[node];
                            let protected_assembly =
                                contracts.function_abi(summary.machine).is_some_and(|abi| {
                                    abi.assembly_verbatim || abi.assembly_hardware_entry.is_some()
                                });
                            let eligible = !self_loop[node] && !protected_assembly;
                            entries.push(CallGraphOrderEntry {
                                index: node,
                                ipra_eligible: eligible,
                                preserve_arg_regs: eligible
                                    && has_direct_internal_nontail_caller[node]
                                    && !summary.has_call
                                    && summary.register_count <= 16,
                                has_direct_internal_nontail_caller:
                                    has_direct_internal_nontail_caller[node],
                            });
                        } else {
                            cycle_scc.clear();
                            cycle_scc.push(first_member);
                            while let Some(member) = tarjan_stack.pop() {
                                on_stack[member] = false;
                                cycle_scc.push(member);
                                if member == node {
                                    break;
                                }
                            }
                            cycle_scc.sort_unstable();
                            for &member in &cycle_scc {
                                entries.push(CallGraphOrderEntry {
                                    index: member,
                                    ipra_eligible: false,
                                    preserve_arg_regs: false,
                                    has_direct_internal_nontail_caller: false,
                                });
                            }
                        }
                    }
                }
            }
        }

        Self { entries }
    }
}

/// Precomputed physical register view descriptor with inline unit bitsets
/// (1:1 backport of `ViewUnitDesc` from `ipra/ipra.omg`).
#[derive(Debug, Clone)]
struct AvailableViewUnits {
    view_id: RegisterViewId,
    read_units: UnitBitSet,
    write_units: UnitBitSet,
}

/// Target-specific metadata precomputed once per allocation pass for IPRA.
#[derive(Debug, Clone)]
pub(crate) struct IpraContext {
    callee_saved: UnitBitSet,
    allocatable_units: UnitBitSet,
    frame_scratch_units: UnitBitSet,
    available_offsets: Vec<usize>,
    available_views: Vec<AvailableViewUnits>,
    native_arguments: ArgumentViews,
    private_windows_arguments: Option<ArgumentViews>,
}

#[derive(Debug, Clone)]
struct ArgumentViews {
    mask: RegisterMask,
    views: Vec<bool>,
}

impl ArgumentViews {
    fn new(environment: &ValidatedTargetRegisterEnvironment, private_windows_x64: bool) -> Self {
        let model = environment.physical().model();
        let mut mask = RegisterMask::EMPTY;
        let mut views = Vec::new();
        for (index, view) in model.views.iter().enumerate() {
            if is_abi_argument_view_name(environment.target(), private_windows_x64, &view.name) {
                if index < RegisterMask::CAPACITY {
                    mask.set(index);
                } else {
                    views.resize(index + 1, false);
                    views[index] = true;
                }
            }
        }
        Self { mask, views }
    }
}

impl IpraContext {
    /// Builds IPRA metadata if `allocator_availability` matches the environment's
    /// full `AllEnvironmentAllocatableViews` policy. Returns `None` for restricted
    /// availability policies (such as two-view rematerialization probes) or
    /// unsupported ABI conventions so IPRA stays strictly opt-in for full-view
    /// allocation.
    pub(crate) fn for_environment(
        environment: &ValidatedTargetRegisterEnvironment,
        allocator_availability: AllocatorAvailabilityIdentity,
    ) -> Option<Self> {
        let full_availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .ok()?;
        if full_availability.receipt().identity() != allocator_availability {
            return None;
        }
        Self::with_availability(environment, &full_availability)
    }

    pub(crate) fn with_availability(
        environment: &ValidatedTargetRegisterEnvironment,
        availability: &ValidatedAllocatorAvailability,
    ) -> Option<Self> {
        let preservation = selected_abi_preservation(environment).ok()?;
        let mut callee_saved = UnitBitSet::default();
        callee_saved.extend_slice(&preservation.convention.callee_saved);
        let model = environment.physical().model();
        let reserved = environment.reservations().reserved_units();
        let mut reserved_units = UnitBitSet::default();
        reserved_units.extend_slice(reserved);

        let mut allocatable_units = UnitBitSet::default();
        for view in &model.views {
            if view.allocatable {
                for &unit in view.units.iter().chain(&view.write_units) {
                    if !reserved_units.contains(unit) {
                        allocatable_units.insert(unit);
                    }
                }
            }
        }

        // On AArch64, `plan_aapcs64_frame_protocol` may use `x16`/`x17` (IP0/IP1)
        // as frame-address scratch registers for large frames, and AAPCS64 linker
        // veneers are also permitted to clobber `x16`/`x17`. Always keep `x16`
        // and `x17` conservatively clobbered across AArch64 calls.
        let mut frame_scratch_units = UnitBitSet::default();
        if environment.target().architecture == Architecture::Aarch64 {
            for view in &model.views {
                if matches!(view.name.as_ref(), "x16" | "x17") {
                    frame_scratch_units.extend_slice(&view.units);
                }
            }
        }

        let max_class_id = model
            .classes
            .iter()
            .map(|class| usize::from(class.id.0))
            .max()
            .unwrap_or(0);
        const NO_CLASS: u32 = u32::MAX;
        let class_slot_count = max_class_id + 1;
        let mut class_order: Vec<u32> = vec![NO_CLASS; class_slot_count];
        for (model_idx, class) in model.classes.iter().enumerate() {
            class_order[usize::from(class.id.0)] = u32::try_from(model_idx)
                .ok()
                .filter(|&slot| slot != NO_CLASS)
                .expect("register class index fits in u32");
        }
        let mut available_offsets = Vec::with_capacity(class_slot_count + 1);
        let mut available_views = Vec::with_capacity(model.views.len());
        for model_idx in class_order {
            available_offsets.push(available_views.len());
            if model_idx == NO_CLASS {
                continue;
            }
            let class = &model.classes[model_idx as usize];
            let available = availability
                .plan()
                .classes
                .iter()
                .find(|row| row.class == class.id)
                .map(|row| row.unconstrained_views.as_slice())
                .unwrap_or(&[]);
            for &view_id in &class.views {
                if let Some(view) = model.views.get(usize::from(view_id.0))
                    && view.id == view_id
                    && view.allocatable
                    && view
                        .units
                        .iter()
                        .chain(&view.write_units)
                        .all(|&unit| !reserved_units.contains(unit))
                    // A call refinement cannot confer an EVEX.VL proof.
                    && !target_x86_64::X86VectorBank::requires_vl(environment.physical(), view_id)
                    && available.binary_search(&view_id).is_ok()
                {
                    let mut read_units = UnitBitSet::default();
                    read_units.extend_slice(&view.units);
                    let mut write_units = UnitBitSet::default();
                    write_units.extend_slice(&view.write_units);
                    available_views.push(AvailableViewUnits {
                        view_id,
                        read_units,
                        write_units,
                    });
                }
            }
        }
        available_offsets.push(available_views.len());

        Some(Self {
            callee_saved,
            allocatable_units,
            frame_scratch_units,
            available_offsets,
            available_views,
            native_arguments: ArgumentViews::new(environment, false),
            private_windows_arguments: (environment.target()
                == target::NativeTarget::windows_x64())
            .then(|| ArgumentViews::new(environment, true)),
        })
    }

    #[inline]
    fn class_count(&self) -> usize {
        self.available_offsets.len().saturating_sub(1)
    }

    #[inline]
    fn available_for_class(&self, class_index: usize) -> &[AvailableViewUnits] {
        &self.available_views
            [self.available_offsets[class_index]..self.available_offsets[class_index + 1]]
    }

    /// Scratch preferences must follow the same per-machine calling plan
    /// as the clobber summary, including direct-only Windows callees.
    pub(crate) fn argument_views(
        &self,
        plan: &SelectedInstructionPlan,
        machine: MachineId,
    ) -> (RegisterMask, &[bool]) {
        self.argument_views_for_private(plan.uses_private_windows_x64(machine))
    }

    pub(crate) fn argument_views_for_private(
        &self,
        private_windows_x64: bool,
    ) -> (RegisterMask, &[bool]) {
        let arguments = self
            .private_windows_arguments
            .as_ref()
            .filter(|_| private_windows_x64)
            .unwrap_or(&self.native_arguments);
        (arguments.mask, &arguments.views)
    }

    #[inline]
    fn is_allocatable_unit(&self, unit: RegisterUnitId) -> bool {
        self.allocatable_units.contains(unit)
    }
}

fn is_abi_argument_view_name(
    target: target::NativeTarget,
    private_windows_x64: bool,
    name: &str,
) -> bool {
    let in_vec = |prefixes: &[&str], max_digit: u8| {
        prefixes.iter().any(|prefix| {
            name.strip_prefix(prefix).is_some_and(|rest| {
                rest.len() == 1 && (b'0'..=max_digit).contains(&rest.as_bytes()[0])
            })
        })
    };
    match target.architecture {
        Architecture::Aarch64 => in_vec(&["x", "w", "v", "q", "d", "s"], b'7'),
        Architecture::X86_64
            if target.object_format == target::ObjectFormat::Coff && !private_windows_x64 =>
        {
            matches!(
                name,
                "rcx" | "ecx" | "rdx" | "edx" | "r8" | "r8d" | "r9" | "r9d"
            ) || in_vec(&["xmm", "ymm"], b'3')
        }
        Architecture::X86_64 => {
            matches!(
                name,
                "rdi"
                    | "edi"
                    | "rsi"
                    | "esi"
                    | "rdx"
                    | "edx"
                    | "rcx"
                    | "ecx"
                    | "r8"
                    | "r8d"
                    | "r9"
                    | "r9d"
            ) || in_vec(&["xmm", "ymm"], b'7')
        }
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => false,
    }
}

fn hash_machine_id(machine: MachineId) -> usize {
    let mut mixed = machine.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

/// Exact finalized clobbered physical register units per acyclic internal callee.
#[derive(Debug)]
enum IpraClobberStorage {
    Dynamic {
        clobbers: Vec<(MachineId, Vec<RegisterUnitId>)>, // Dense entry storage; scanned linearly while `buckets` is empty (<= 8 entries).
        buckets: Vec<usize>, // Power-of-two open-addressed index storing 1-based positions into `clobbers` (0 = empty).
    },
    Indexed {
        ordered_machines: Vec<MachineId>,
        slots: Box<[std::sync::OnceLock<Box<[RegisterUnitId]>>]>,
        published_count: std::sync::atomic::AtomicUsize,
    },
}

impl Default for IpraClobberStorage {
    fn default() -> Self {
        Self::Dynamic {
            clobbers: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl Clone for IpraClobberStorage {
    fn clone(&self) -> Self {
        match self {
            Self::Dynamic { clobbers, buckets } => Self::Dynamic {
                clobbers: clobbers.clone(),
                buckets: buckets.clone(),
            },
            Self::Indexed {
                ordered_machines,
                slots,
                published_count,
            } => {
                let cloned_slots: Box<[std::sync::OnceLock<Box<[RegisterUnitId]>>]> = slots
                    .iter()
                    .map(|slot| {
                        let cell = std::sync::OnceLock::new();
                        if let Some(units) = slot.get() {
                            let _ = cell.set(units.clone());
                        }
                        cell
                    })
                    .collect();
                Self::Indexed {
                    ordered_machines: ordered_machines.clone(),
                    slots: cloned_slots,
                    published_count: std::sync::atomic::AtomicUsize::new(
                        published_count.load(std::sync::atomic::Ordering::Acquire),
                    ),
                }
            }
        }
    }
}

#[derive(Debug, Default, Clone)]
pub(crate) struct IpraClobberTable {
    storage: IpraClobberStorage,
}

impl IpraClobberTable {
    pub(crate) fn new_indexed(ordered_machines: Vec<MachineId>) -> Self {
        let count = ordered_machines.len();
        let slots = (0..count).map(|_| std::sync::OnceLock::new()).collect();
        Self {
            storage: IpraClobberStorage::Indexed {
                ordered_machines,
                slots,
                published_count: std::sync::atomic::AtomicUsize::new(0),
            },
        }
    }

    pub(crate) fn publish_indexed(
        &self,
        sorted_index: usize,
        machine: MachineId,
        units: Vec<RegisterUnitId>,
    ) {
        let IpraClobberStorage::Indexed {
            ordered_machines,
            slots,
            published_count,
        } = &self.storage
        else {
            unreachable!("publish_indexed requires an indexed IPRA clobber table");
        };
        debug_assert_eq!(ordered_machines[sorted_index], machine);
        if slots[sorted_index].set(units.into_boxed_slice()).is_ok() {
            published_count.fetch_add(1, std::sync::atomic::Ordering::Release);
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        match &self.storage {
            IpraClobberStorage::Dynamic { clobbers, .. } => clobbers.is_empty(),
            IpraClobberStorage::Indexed {
                published_count, ..
            } => published_count.load(std::sync::atomic::Ordering::Acquire) == 0,
        }
    }

    pub(crate) fn clear(&mut self) {
        match &mut self.storage {
            IpraClobberStorage::Dynamic { clobbers, buckets } => {
                clobbers.clear();
                buckets.clear();
            }
            IpraClobberStorage::Indexed {
                ordered_machines,
                slots,
                published_count,
            } => {
                *slots = (0..ordered_machines.len())
                    .map(|_| std::sync::OnceLock::new())
                    .collect();
                published_count.store(0, std::sync::atomic::Ordering::Release);
            }
        }
    }

    pub(crate) fn get(&self, machine: MachineId) -> Option<&[RegisterUnitId]> {
        match &self.storage {
            IpraClobberStorage::Indexed {
                ordered_machines,
                slots,
                ..
            } => ordered_machines
                .binary_search(&machine)
                .ok()
                .and_then(|index| slots[index].get().map(|units| &**units)),
            IpraClobberStorage::Dynamic { clobbers, buckets } => {
                if buckets.is_empty() {
                    return clobbers
                        .iter()
                        .find(|&&(entry_machine, _)| entry_machine == machine)
                        .map(|(_, units)| units.as_slice());
                }
                let mask = buckets.len() - 1;
                let mut slot = hash_machine_id(machine) & mask;
                loop {
                    let entry = buckets[slot];
                    if entry == 0 {
                        return None;
                    }
                    let (entry_machine, units) = &clobbers[entry - 1];
                    if *entry_machine == machine {
                        return Some(units.as_slice());
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    fn insert(&mut self, machine: MachineId, units: Vec<RegisterUnitId>) {
        let IpraClobberStorage::Dynamic { clobbers, buckets } = &mut self.storage else {
            unreachable!("insert requires dynamic IPRA storage");
        };
        if buckets.is_empty() {
            if let Some((_, stored_units)) = clobbers
                .iter_mut()
                .find(|(entry_machine, _)| *entry_machine == machine)
            {
                *stored_units = units;
                return;
            }
            clobbers.push((machine, units));
            if clobbers.len() > 8 {
                Self::rehash_dynamic(clobbers, buckets, 32);
            }
            return;
        }
        if (clobbers.len() + 1) * 2 > buckets.len() {
            Self::rehash_dynamic(clobbers, buckets, buckets.len() * 2);
        }
        let mask = buckets.len() - 1;
        let mut slot = hash_machine_id(machine) & mask;
        loop {
            let entry = buckets[slot];
            if entry == 0 {
                clobbers.push((machine, units));
                buckets[slot] = clobbers.len();
                return;
            }
            if clobbers[entry - 1].0 == machine {
                clobbers[entry - 1].1 = units;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash_dynamic(
        clobbers: &[(MachineId, Vec<RegisterUnitId>)],
        buckets: &mut Vec<usize>,
        bucket_count: usize,
    ) {
        let mask = bucket_count - 1;
        let mut next = vec![0usize; bucket_count];
        for (entry_index, &(machine, _)) in clobbers.iter().enumerate() {
            let mut slot = hash_machine_id(machine) & mask;
            while next[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            next[slot] = entry_index + 1;
        }
        *buckets = next;
    }

    fn remove(&mut self, machine: MachineId) {
        let IpraClobberStorage::Dynamic { clobbers, buckets } = &mut self.storage else {
            unreachable!("remove requires dynamic IPRA storage");
        };
        if let Some(entry_position) = clobbers
            .iter()
            .position(|(entry_machine, _)| *entry_machine == machine)
        {
            clobbers.swap_remove(entry_position);
            if !buckets.is_empty() {
                if clobbers.len() <= 8 {
                    buckets.clear();
                } else {
                    let count = buckets.len();
                    Self::rehash_dynamic(clobbers, buckets, count);
                }
            }
        }
    }

    /// Computes the exact physical register units clobbered by an already-allocated
    /// acyclic internal function against the frozen callee table `self`.
    /// Returns `None` if clobbers cannot be proved safely (fail closed).
    pub(crate) fn compute_function_clobbers(
        &self,
        function: &SelectedFunction,
        homes: &FunctionRegisterHomes,
        physical: &ValidatedPhysicalRegisterModel,
        context: &IpraContext,
        private_windows_x64: bool,
    ) -> Option<Vec<RegisterUnitId>> {
        let model = physical.model();
        let max_reg_id = function
            .virtual_registers
            .iter()
            .map(|register| register.id.0 as usize)
            .max()
            .unwrap_or(0);
        let mut home_of = vec![None::<RegisterViewId>; max_reg_id + 1];
        for assignment in &homes.assignments {
            let register_index = assignment.virtual_register.0 as usize;
            if register_index < home_of.len() {
                home_of[register_index] = Some(assignment.view);
            }
        }

        let mut clobbered = UnitBitSet::default();
        for block in &function.blocks {
            let term = terminator_instruction(&block.terminator);
            for instruction in block.instructions.iter().chain(std::iter::once(term)) {
                // 1. Explicit operand writes (Def / UseDef) resolved to physical units.
                for operand in &instruction.operands {
                    if !matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        continue;
                    }
                    let assigned_view = home_of
                        .get(operand.virtual_register.0 as usize)
                        .copied()
                        .flatten()
                        .and_then(|view_id| model.views.get(usize::from(view_id.0)));
                    let fixed_view = operand
                        .fixed_view
                        .and_then(|view_id| model.views.get(usize::from(view_id.0)));
                    // Fail closed if a written operand has neither a valid assigned home
                    // nor a valid fixed view; callers must fall back to full ABI clobbers.
                    if assigned_view.is_none() && fixed_view.is_none() {
                        return None;
                    }
                    if let Some(view) = assigned_view {
                        clobbered.extend_slice(&view.units);
                        clobbered.extend_slice(&view.write_units);
                    }
                    if let Some(view) = fixed_view {
                        clobbered.extend_slice(&view.units);
                        clobbered.extend_slice(&view.write_units);
                    }
                }
                // 2. Implicit definitions of the instruction.
                clobbered.extend_slice(&instruction.implicit_defs);
                // 3. Instruction clobbers: narrow direct internal calls to finalized
                //    callees; keep all other clobbers (FFI, indirect, recursive, ALU) intact.
                if let Some(callee_id) = instruction.kind.machine_callee()
                    && let Some(callee_clobbers) = self.get(callee_id)
                {
                    clobbered.extend_slice(callee_clobbers);
                    extended_argument_writes(&mut clobbered, instruction, physical);
                    for &unit in &instruction.clobbers {
                        if !context.is_allocatable_unit(unit) {
                            clobbered.insert(unit);
                        }
                    }
                } else {
                    clobbered.extend_slice(&instruction.clobbers);
                }
            }
        }

        // 4. Target frame-protocol / veneer scratch registers (AArch64 x16/x17).
        clobbered.union_with(&context.frame_scratch_units);

        // 5. Subtract ABI callee-saved units: any callee-saved unit written by
        //    `func` is saved in its prologue and restored in its epilogue.
        if private_windows_x64 {
            let units = register_environment::private_x64_saved_units(physical)?;
            let mut preserved = UnitBitSet::default();
            preserved.extend_slice(units);
            clobbered.subtract(&preserved);
        } else {
            clobbered.subtract(&context.callee_saved);
        }

        Some(clobbered.to_sorted_vec())
    }

    /// Computes and records the exact physical register units clobbered by an
    /// already-allocated acyclic internal function `function` with finalized `homes`.
    pub(crate) fn record_function(
        &mut self,
        function: &SelectedFunction,
        homes: &FunctionRegisterHomes,
        physical: &ValidatedPhysicalRegisterModel,
        context: &IpraContext,
        private_windows_x64: bool,
    ) {
        match self.compute_function_clobbers(
            function,
            homes,
            physical,
            context,
            private_windows_x64,
        ) {
            Some(units) => self.insert(function.machine, units),
            None => self.remove(function.machine),
        }
    }
}

/// Incremental IPRA clobber accumulator driven by the fused Stage-06 sweep,
/// reusing the caller's dense `home_of` table and precomputed preserved units.
pub(crate) struct StreamedIpraClobberAcc<'a> {
    table: &'a IpraClobberTable,
    physical: &'a ValidatedPhysicalRegisterModel,
    context: &'a IpraContext,
    preserved: Option<&'a UnitBitSet>,
    clobbered: UnitBitSet,
    failed: bool,
}

impl<'a> StreamedIpraClobberAcc<'a> {
    pub(crate) fn begin(
        table: &'a IpraClobberTable,
        physical: &'a ValidatedPhysicalRegisterModel,
        context: &'a IpraContext,
        private_windows_x64: bool,
        private_x64_saved: Option<&'a UnitBitSet>,
    ) -> Self {
        let preserved = if private_windows_x64 {
            private_x64_saved
        } else {
            Some(&context.callee_saved)
        };
        Self {
            table,
            physical,
            context,
            preserved,
            clobbered: UnitBitSet::default(),
            failed: preserved.is_none(),
        }
    }

    #[inline]
    pub(crate) fn visit_instruction(
        &mut self,
        instruction: &selected_instructions::SelectedInstruction,
        home_of: &[Option<(register_model::RegisterClassId, RegisterViewId)>],
    ) {
        if self.failed {
            return;
        }
        let model = self.physical.model();
        for operand in &instruction.operands {
            if !matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                continue;
            }
            let assigned_view = home_of
                .get(operand.virtual_register.0 as usize)
                .copied()
                .flatten()
                .and_then(|(_, view_id)| model.views.get(usize::from(view_id.0)));
            let fixed_view = operand
                .fixed_view
                .and_then(|view_id| model.views.get(usize::from(view_id.0)));
            if assigned_view.is_none() && fixed_view.is_none() {
                self.failed = true;
                return;
            }
            if let Some(view) = assigned_view {
                self.clobbered.extend_slice(&view.units);
                self.clobbered.extend_slice(&view.write_units);
            }
            if let Some(view) = fixed_view {
                self.clobbered.extend_slice(&view.units);
                self.clobbered.extend_slice(&view.write_units);
            }
        }
        self.clobbered.extend_slice(&instruction.implicit_defs);
        if let Some(callee_id) = instruction.kind.machine_callee()
            && let Some(callee_clobbers) = self.table.get(callee_id)
        {
            self.clobbered.extend_slice(callee_clobbers);
            extended_argument_writes(&mut self.clobbered, instruction, self.physical);
            for &unit in &instruction.clobbers {
                if !self.context.is_allocatable_unit(unit) {
                    self.clobbered.insert(unit);
                }
            }
        } else {
            self.clobbered.extend_slice(&instruction.clobbers);
        }
    }

    pub(crate) fn finish(mut self) -> Option<Vec<RegisterUnitId>> {
        if self.failed {
            return None;
        }
        let preserved = self.preserved?;
        self.clobbered.union_with(&self.context.frame_scratch_units);
        self.clobbered.subtract(preserved);
        Some(self.clobbered.to_sorted_vec())
    }
}

/// Argument setup can overwrite a private input even when the callee never reads it.
fn extended_argument_writes(
    clobbers: &mut UnitBitSet,
    instruction: &selected_instructions::SelectedInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) {
    let architecture = physical.model().architecture;
    for operand in &instruction.operands {
        if operand.access != RegisterOperandAccess::Use {
            continue;
        }
        if let Some(view) = operand.fixed_view.and_then(|id| physical.model().view(id))
            && matches!(
                (architecture, view.name.as_ref()),
                (
                    Architecture::Aarch64,
                    "x9" | "x10" | "x11" | "x12" | "x13" | "x14" | "x15"
                ) | (Architecture::X86_64, "r10" | "r11" | "rax")
            )
        {
            clobbers.extend_slice(&view.write_units);
            clobbers.extend_slice(&view.units);
        }
    }
}

/// Refines `legality` for `caller` by replacing conservative full-ABI call
/// clobbers at direct internal call sites with the finalized callee's exact
/// IPRA clobber set.
///
/// Returns `Cow::Borrowed(legality)` with zero allocation whenever `caller` has
/// no IPRA-eligible direct internal call sites or no spans affected by them.
pub(crate) fn refine_caller_legality<'a>(
    caller: &SelectedFunction,
    legality: &'a FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    context: &IpraContext,
    ipra: &IpraClobberTable,
) -> Cow<'a, FunctionAllocationLegality> {
    if ipra.is_empty() || legality.virtual_registers.len() != ranges.virtual_registers.len() {
        return Cow::Borrowed(legality);
    }

    // 1. Collect all IPRA-narrowed direct internal call sites in `caller`.
    let mut narrowed_sites: Vec<((SelectedBlockId, LiveRangePoint), UnitBitSet)> = Vec::new();
    for (block_index, sb) in caller.blocks.iter().enumerate() {
        let Some(domain) = ranges.block_domains.get(block_index) else {
            continue;
        };
        if domain.block != sb.id {
            continue;
        }
        let expected_len = (sb.instructions.len() as u32)
            .checked_add(1)
            .and_then(|count| count.checked_mul(2));
        if expected_len.and_then(|span_len| domain.start.0.checked_add(span_len))
            != Some(domain.end.0)
        {
            continue;
        }
        let term = terminator_instruction(&sb.terminator);
        for (instruction_index, instruction) in sb
            .instructions
            .iter()
            .chain(std::iter::once(term))
            .enumerate()
        {
            let Some(callee_id) = instruction.kind.machine_callee() else {
                continue;
            };
            let Some(callee_clobbers) = ipra.get(callee_id) else {
                continue;
            };
            let after_point = LiveRangePoint(domain.start.0 + (instruction_index as u32) * 2 + 1);
            let mut effective = UnitBitSet::default();
            effective.extend_slice(callee_clobbers);
            extended_argument_writes(&mut effective, instruction, physical);
            effective.extend_slice(&instruction.implicit_defs);
            for &unit in &instruction.clobbers {
                if !context.is_allocatable_unit(unit) {
                    effective.insert(unit);
                }
            }
            narrowed_sites.push(((sb.id, after_point), effective));
        }
    }

    if narrowed_sites.is_empty() {
        return Cow::Borrowed(legality);
    }
    if !narrowed_sites.is_sorted_by_key(|&(site, _)| site) {
        narrowed_sites.sort_by_key(|&(site, _)| site);
    }
    // Keep the last entry if duplicate keys ever appeared (matching BTreeMap::insert).
    if !narrowed_sites.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        let mut write = 0usize;
        for read in 0..narrowed_sites.len() {
            if write > 0 && narrowed_sites[write - 1].0 == narrowed_sites[read].0 {
                narrowed_sites.swap(write - 1, read);
            } else {
                if write != read {
                    narrowed_sites.swap(write, read);
                }
                write += 1;
            }
        }
        narrowed_sites.truncate(write);
    }

    // 2. Check if any virtual register actually has a span at a narrowed call
    //    site before scanning architectural units across all sites.
    let any_affected = legality.virtual_registers.iter().any(|vreg| {
        legality.spans(vreg).iter().any(|span| {
            span.end.0 == span.start.0 + 1
                && narrowed_sites
                    .binary_search_by_key(&(span.block, span.start), |&(site, _)| site)
                    .is_ok()
        })
    });
    if !any_affected {
        return Cow::Borrowed(legality);
    }

    // 3. For each narrowed call site, precompute the exact set of active
    //    architectural units at `(block, point)` after dropping spurious call
    //    clobbers. Seed each site with its full `effective` clobber set so
    //    callee-written or frame-scratch units are never dropped even if absent
    //    from `ranges.architectural_units`, then union non-clobber architectural
    //    fragments and actions active at that site.
    let mut blocked_units_by_site: Vec<UnitBitSet> = narrowed_sites
        .iter()
        .map(|(_, effective)| effective.clone())
        .collect();
    for arch_unit in &ranges.architectural_units {
        for fragment in ranges.arch_fragments(arch_unit) {
            let start_site = narrowed_sites
                .partition_point(|&(site, _)| site < (fragment.block, fragment.start));
            for (site_index, &((site_block, site_point), _)) in
                narrowed_sites[start_site..].iter().enumerate()
            {
                if site_block != fragment.block || site_point >= fragment.end {
                    break;
                }
                blocked_units_by_site[start_site + site_index].insert(arch_unit.unit);
            }
        }
        for action in ranges.arch_actions(arch_unit) {
            if let Ok(site_index) = narrowed_sites
                .binary_search_by_key(&(action.block, action.point), |&(site, _)| site)
                && (action.kind != ArchitecturalUnitActionKind::Clobber
                    || narrowed_sites[site_index].1.contains(arch_unit.unit))
            {
                blocked_units_by_site[site_index].insert(arch_unit.unit);
            }
        }
    }

    // 4. Deduplicate refined candidate slices per `(class_id, site_idx, is_write)`.
    let class_count = context.class_count();
    let site_count = narrowed_sites.len();
    let mut site_candidates: Vec<Option<Arc<[RegisterViewId]>>> =
        vec![None; class_count * site_count * 2];

    let mut refined_vregs = Vec::with_capacity(legality.virtual_registers.len());
    let mut refined_spans: Vec<VirtualLegalitySpan> = Vec::with_capacity(legality.spans.len());
    let mut refined_candidate_sets: Vec<Arc<[RegisterViewId]>> =
        Vec::with_capacity(legality.candidate_sets.len());
    for (v_legality, v_range) in legality
        .virtual_registers
        .iter()
        .zip(&ranges.virtual_registers)
    {
        let v_spans = legality.spans(v_legality);
        let first_hit = v_spans
            .iter()
            .enumerate()
            .find_map(|(span_position, span)| {
                (span.end.0 == span.start.0 + 1)
                    .then(|| {
                        narrowed_sites
                            .binary_search_by_key(&(span.block, span.start), |&(site, _)| site)
                            .ok()
                            .map(|site_idx| (span_position, site_idx))
                    })
                    .flatten()
            });
        let span_start = refined_spans.len();
        let mut push_span = |span: &VirtualLegalitySpan, candidates: &Arc<[RegisterViewId]>| {
            let candidates_id = FunctionAllocationLegality::intern_candidate_set(
                &mut refined_candidate_sets,
                candidates,
            );
            refined_spans.push(VirtualLegalitySpan {
                block: span.block,
                start: span.start,
                end: span.end,
                candidates_id,
            });
        };
        let Some((first_pos, first_site_idx)) = first_hit else {
            for span in v_spans {
                push_span(span, legality.span_candidates_arc(span));
            }
            refined_vregs.push(VirtualRegisterAllocationLegality {
                virtual_register: v_legality.virtual_register,
                class: v_legality.class,
                spans: register_homes::LegalitySpanSlice::from_parts(
                    span_start,
                    refined_spans.len() - span_start,
                ),
                early_clobber_points: v_legality.early_clobber_points.clone(),
                entry_transitions: v_legality.entry_transitions.clone(),
            });
            continue;
        };
        for span in &v_spans[..first_pos] {
            push_span(span, legality.span_candidates_arc(span));
        }
        for (rel_index, span) in v_spans[first_pos..].iter().enumerate() {
            let site_match = if rel_index == 0 {
                Some(first_site_idx)
            } else if span.end.0 == span.start.0 + 1 {
                narrowed_sites
                    .binary_search_by_key(&(span.block, span.start), |&(site, _)| site)
                    .ok()
            } else {
                None
            };
            if let Some(site_idx) = site_match {
                let blocked = &blocked_units_by_site[site_idx];
                // Preserve fixed-constraint spans untouched so exact fixed-view
                // rules (including non-allocatable fixed views) stay intact.
                let has_fixed_at_point =
                    ranges
                        .fixed_constraints(v_range)
                        .iter()
                        .any(|fc| match fc.site {
                            selected_instructions::VirtualFixedConstraintSite::Entry => true,
                            selected_instructions::VirtualFixedConstraintSite::Operand {
                                point,
                                ..
                            } => point == span.start,
                        });
                let class_index = usize::from(v_legality.class.0);
                if has_fixed_at_point || class_index >= class_count {
                    push_span(span, legality.span_candidates_arc(span));
                    continue;
                }
                let is_write = ranges
                    .occurrences(v_range)
                    .iter()
                    .any(|occ| occ.point == span.start && occ.access != RegisterOperandAccess::Use);
                let table_slot = (class_index * site_count + site_idx) * 2 + usize::from(is_write);
                let refined_cands = site_candidates[table_slot].get_or_insert_with(|| {
                    let base = context.available_for_class(class_index);
                    let filtered: Vec<RegisterViewId> = base
                        .iter()
                        .filter(|view_units| {
                            view_units.read_units.is_disjoint(blocked)
                                && (!is_write || view_units.write_units.is_disjoint(blocked))
                        })
                        .map(|view_units| view_units.view_id)
                        .collect();
                    Arc::from(filtered)
                });
                // Never fall back to the old span when `refined_cands` is empty:
                // doing so would re-admit views that overlap `blocked`. Emitting
                // the empty candidate set lets domain construction fail closed.
                push_span(span, refined_cands);
            } else {
                push_span(span, legality.span_candidates_arc(span));
            }
        }
        refined_vregs.push(VirtualRegisterAllocationLegality {
            virtual_register: v_legality.virtual_register,
            class: v_legality.class,
            spans: register_homes::LegalitySpanSlice::from_parts(
                span_start,
                refined_spans.len() - span_start,
            ),
            early_clobber_points: v_legality.early_clobber_points.clone(),
            entry_transitions: v_legality.entry_transitions.clone(),
        });
    }

    Cow::Owned(FunctionAllocationLegality {
        machine: legality.machine,
        virtual_registers: refined_vregs,
        spans: refined_spans.into_boxed_slice(),
        candidate_sets: refined_candidate_sets,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::allocation::analyses::{
        analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
    };
    use crate::allocation::assign_register_homes;
    use optimization_core::OptimizationUnitIdentity;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind, SelectedProgram,
        SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, CallableContractId, EdgeId, IntegerSign, IntegerType,
        IntegerValue, ScalarType, ValueId, WorkScheduleIdentity,
    };
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    fn unsigned64() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn make_inst(
        id: u32,
        env: &ValidatedTargetRegisterEnvironment,
        key: RegisterConstraintKey,
        kind: SelectedInstructionKind,
        virtual_registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        let row = env.constraint(key).unwrap();
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            row,
            virtual_registers,
        )
    }

    fn make_vreg(
        id: u32,
        class: register_model::RegisterClassId,
        instruction: u32,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(instruction),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn make_function(
        machine: MachineId,
        virtual_registers: Vec<VirtualRegister>,
        instructions: Vec<SelectedInstruction>,
        terminator: SelectedTerminator,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator,
            }]
            .into(),
        }
    }

    fn make_program(target: NativeTarget, functions: Vec<SelectedFunction>) -> SelectedProgram {
        let entry = functions[0].machine;
        SelectedProgram {
            plan: Arc::new(SelectedInstructionPlan {
                contracts: Default::default(),
                psi: TerminalPsiIdentity {
                    vocabulary_marker: VocabularyMarker::CURRENT,
                    program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
                },
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                target,
                entry,
                functions: functions.into(),
            }),
            optimization_unit: OptimizationUnitIdentity::from_bytes([3; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        }
    }

    fn run_alloc(
        env: &ValidatedTargetRegisterEnvironment,
        program: &SelectedProgram,
    ) -> crate::allocation::AssignedRegisterHomes {
        let (_, legality, ranges) = allocation_inputs(env, program);
        let mut reuse =
            crate::allocation::home_assignment::compute::FunctionHomeReuse::with_options(
                true, false,
            );
        crate::allocation::home_assignment::assign_register_homes_reusing(
            &legality,
            &ranges,
            env,
            Some(&mut reuse),
        )
        .unwrap()
    }

    fn allocation_inputs(
        env: &ValidatedTargetRegisterEnvironment,
        program: &SelectedProgram,
    ) -> (
        ValidatedAllocatorAvailability,
        selected_instruction_analyses::ValidatedAllocationLegality,
        selected_instruction_analyses::ValidatedLiveRanges,
    ) {
        let liveness = analyze_liveness(program).unwrap();
        let ranges = analyze_live_ranges(program, &liveness).unwrap();
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            env.identity(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
        )
        .unwrap();
        (availability, legality, ranges)
    }

    fn home_view(homes: &FunctionRegisterHomes, virtual_register: u32) -> RegisterViewId {
        homes
            .assignments
            .iter()
            .find(|assignment| assignment.virtual_register == VirtualRegisterId(virtual_register))
            .unwrap()
            .view
    }

    fn assert_units_written(
        model: &register_model::PhysicalRegisterModel,
        written: &UnitBitSet,
        expected: &[(&str, bool)],
        ctx: &str,
    ) {
        for &(name, want) in expected {
            assert!(
                model
                    .view_named(name)
                    .unwrap()
                    .units
                    .iter()
                    .all(|unit| written.contains(*unit) == want),
                "{ctx} {name}"
            );
        }
    }

    fn mat_i64(
        id: u32,
        env: &ValidatedTargetRegisterEnvironment,
        value: u64,
        destination_register: VirtualRegisterId,
    ) -> SelectedInstruction {
        make_inst(
            id,
            env,
            env.selected_keys().materialize_i64,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::for_sign(IntegerSign::Unsigned, value.into()).unwrap(),
                )
                .expect("selected immediate fits 64 bits"),
            },
            &[destination_register],
        )
    }

    fn call_machine(
        id: u32,
        env: &ValidatedTargetRegisterEnvironment,
        key: RegisterConstraintKey,
        target: MachineId,
        arguments: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        make_inst(
            id,
            env,
            key,
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(target),
            },
            arguments,
        )
    }

    fn ret_unit(id: u32, env: &ValidatedTargetRegisterEnvironment) -> SelectedTerminator {
        SelectedTerminator::Return {
            instruction: make_inst(
                id,
                env,
                env.selected_keys().return_unit,
                SelectedInstructionKind::ReturnUnit,
                &[],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        }
    }

    #[test]
    fn independent_home_plans_match_across_worker_counts_and_reuse() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::windows_x64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let functions = (1..=32)
                .map(|index| make_leaf_fn(MachineId::new(index).unwrap(), &environment))
                .collect();
            let program = make_program(target, functions);
            let (_, legality, ranges) = allocation_inputs(&environment, &program);
            let serial = worker_budget::ExecutionBudget::with_workers(1)
                .unwrap()
                .run(|| assign_register_homes(&legality, &ranges, &environment).unwrap());
            worker_budget::ExecutionBudget::with_workers(4)
                .unwrap()
                .run(|| {
                    let mut reuse = super::super::FunctionHomeReuse::default();
                    for _round in 0..2 {
                        let concurrent =
                            crate::allocation::home_assignment::assign_register_homes_reusing(
                                &legality,
                                &ranges,
                                &environment,
                                Some(&mut reuse),
                            )
                            .unwrap();
                        assert_eq!(serial.plan().functions, concurrent.plan().functions);
                    }
                });
        }
    }

    #[test]
    fn recovery_uses_only_known_callee_writes_for_live_across_call_values() {
        use crate::allocation::home_assignment::compute::FunctionHomeReuse;
        for target in [NativeTarget::macos_arm64(), NativeTarget::windows_x64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let callee_id = MachineId::new(2).unwrap();
            let caller = make_caller_fn(
                MachineId::new(1).unwrap(),
                &environment,
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(callee_id),
                },
                environment.selected_keys().call_unit[0],
            );
            let program = make_program(target, vec![caller, make_leaf_fn(callee_id, &environment)]);
            let (availability, legality, ranges) = allocation_inputs(&environment, &program);
            let context = IpraContext::with_availability(&environment, &availability).unwrap();
            let mut summaries = IpraClobberTable::default();
            let probe = |table: &IpraClobberTable| {
                let mut reuse = FunctionHomeReuse::default();
                reuse
                    .probe_all(
                        &environment,
                        &program.plan,
                        &legality.plan().functions[..1],
                        &ranges.plan().functions[..1],
                        Some((&context, table)),
                    )
                    .unwrap();
                home_view(&reuse.take_cached(0).unwrap(), 0)
            };
            assert!(is_callee_saved_view(&environment, probe(&summaries)));
            let assigned = assign_register_homes(&legality, &ranges, &environment).unwrap();
            let leaf = &assigned.plan().functions[1];
            summaries.record_function(
                &program.plan.functions[1],
                leaf,
                environment.physical(),
                &context,
                false,
            );
            let chosen = probe(&summaries);
            assert!(!is_callee_saved_view(&environment, chosen));
            let views = &environment.physical().model().views;
            let clobbered = &views[usize::from(leaf.assignments[0].view.0)].write_units;
            assert!(
                views[usize::from(chosen.0)]
                    .units
                    .iter()
                    .all(|unit| !clobbered.contains(unit))
            );

            let mut writes = summaries.get(callee_id).unwrap().to_vec();
            writes.extend_from_slice(&views[usize::from(chosen.0)].write_units);
            writes.sort_unstable_by_key(|unit| unit.0);
            writes.dedup();
            summaries.insert(callee_id, writes);
            let other = probe(&summaries);
            assert!(
                views[usize::from(other.0)]
                    .units
                    .iter()
                    .all(|unit| !views[usize::from(chosen.0)].write_units.contains(unit))
            );
        }
    }

    fn make_leaf_fn(
        machine: MachineId,
        env: &ValidatedTargetRegisterEnvironment,
    ) -> SelectedFunction {
        let gpr_class = env
            .constraint(env.selected_keys().materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let v0 = make_vreg(0, gpr_class, 0);
        let inst0 = mat_i64(0, env, 42, v0.id);
        make_function(machine, vec![v0], vec![inst0], ret_unit(1, env))
    }

    fn make_caller_fn(
        machine: MachineId,
        env: &ValidatedTargetRegisterEnvironment,
        call_kind: SelectedInstructionKind,
        call_key: RegisterConstraintKey,
    ) -> SelectedFunction {
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        // v0 is live across the call, then added with v1 into v2.
        let v0 = make_vreg(0, gpr_class, 0);
        let v1 = make_vreg(1, gpr_class, 2);
        let v2 = make_vreg(2, gpr_class, 3);
        let inst0 = mat_i64(0, env, 7, v0.id);
        let call = make_inst(1, env, call_key, call_kind, &[]);
        let inst2 = mat_i64(2, env, 11, v1.id);
        let inst3 = make_inst(
            3,
            env,
            keys.add_i64,
            SelectedInstructionKind::WrappingAddI64,
            &[v2.id, v0.id, v1.id],
        );
        make_function(
            machine,
            vec![v0, v1, v2],
            vec![inst0, call, inst2, inst3],
            ret_unit(4, env),
        )
    }

    fn is_callee_saved_view(
        env: &ValidatedTargetRegisterEnvironment,
        view_id: RegisterViewId,
    ) -> bool {
        let callee_saved: BTreeSet<RegisterUnitId> = selected_abi_preservation(env)
            .unwrap()
            .convention
            .callee_saved
            .iter()
            .copied()
            .collect();
        let view = &env.physical().model().views[usize::from(view_id.0)];
        view.units.iter().all(|unit| callee_saved.contains(unit))
    }

    #[test]
    fn preserve_arg_regs_skips_non_leaf_and_high_pressure_callees() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let id = |raw_id| MachineId::new(raw_id).unwrap();
        let caller = |raw_id, target| {
            make_caller_fn(
                id(raw_id),
                &env,
                SelectedInstructionKind::CallUnit { target },
                env.selected_keys().call_unit[0],
            )
        };
        let direct = |raw_id| SelectedCallTarget::Machine(id(raw_id));
        for count in [16, 17] {
            let mut leaf = make_leaf_fn(id(3), &env);
            let registers = &mut Arc::make_mut(&mut leaf.contracts).virtual_registers;
            let class = registers[0].class;
            registers.extend((1..count).map(|reg_index| make_vreg(reg_index, class, reg_index)));
            let program = make_program(
                target,
                vec![caller(1, direct(2)), caller(2, direct(3)), leaf],
            );
            let order = CallGraphOrder::compute(&program.plan);
            assert_eq!(order.entries.len(), 3);
            for entry in order.entries {
                assert!(entry.ipra_eligible);
                assert_eq!(entry.preserve_arg_regs, entry.index == 2 && count == 16);
            }
        }
        // Neither an indirect call nor a foreign call contributes an internal graph edge.
        for kind in [
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Callable {
                    contract: CallableContractId::new(1).unwrap(),
                },
            },
            SelectedInstructionKind::NormalizedForeignCall {
                boundary: BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
        ] {
            let callee = make_caller_fn(id(2), &env, kind, env.selected_keys().call_unit[0]);
            let program = make_program(target, vec![caller(1, direct(2)), callee]);
            let order = CallGraphOrder::compute(&program.plan);
            let callee = order.entries.iter().find(|entry| entry.index == 1).unwrap();
            assert!(callee.ipra_eligible && !callee.preserve_arg_regs);
        }
        // A tail-only leaf has no non-tail internal caller: avoiding arg regs in the
        // tail-callee would widen the transitive clobber set of its non-leaf wrapper.
        let tail_instruction = make_inst(
            0,
            &env,
            env.selected_keys().call_unit[0],
            SelectedInstructionKind::TailCall { target: direct(2) },
            &[],
        );
        let tail_wrapper = make_function(
            id(1),
            Vec::new(),
            Vec::new(),
            SelectedTerminator::TailCall {
                instruction: tail_instruction,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        );
        let tail_leaf = make_leaf_fn(id(2), &env);
        let tail_program = make_program(target, vec![tail_wrapper, tail_leaf]);
        let tail_order = CallGraphOrder::compute(&tail_program.plan);
        let tail_leaf_entry = tail_order
            .entries
            .iter()
            .find(|entry| entry.index == 1)
            .unwrap();
        assert!(tail_leaf_entry.ipra_eligible && !tail_leaf_entry.preserve_arg_regs);
    }

    #[test]
    fn ipra_keeps_wide_values_in_registers_disjoint_from_callee_writes() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let leaf_id = MachineId::new(2).unwrap();
        for (bits, load_key, load, store_key, store) in [
            (
                256,
                keys.packed_load_256.unwrap(),
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                keys.packed_store_256.unwrap(),
                SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            ),
            (
                512,
                keys.packed_load_512.unwrap(),
                SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
                keys.packed_store_512.unwrap(),
                SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
            ),
        ] {
            let class = env.constraint(load_key).unwrap().operands[1].class;
            let mut vector = make_vreg(1, class, 1);
            vector.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
            let pointer = VirtualRegisterId(0);
            let mut caller = make_leaf_fn(MachineId::new(1).unwrap(), &env);
            let mut leaf = make_leaf_fn(leaf_id, &env);
            for function in [&mut caller, &mut leaf] {
                function.virtual_registers.push(vector.clone());
                function.blocks[0].instructions.push(make_inst(
                    1,
                    &env,
                    load_key,
                    load,
                    &[pointer, vector.id],
                ));
            }
            caller.blocks[0].instructions.push(call_machine(
                2,
                &env,
                keys.call_unit[0],
                leaf_id,
                &[],
            ));
            caller.blocks[0].instructions.push(make_inst(
                3,
                &env,
                store_key,
                store,
                &[pointer, vector.id],
            ));
            for (function, id) in [(&mut caller, 4), (&mut leaf, 2)] {
                if let SelectedTerminator::Return { instruction, .. } =
                    &mut function.blocks[0].terminator
                {
                    instruction.id = SelectedInstructionId(id);
                }
            }
            // VZeroUpper destroys every low-bank wide home even when the
            // callee has no vector operands. High ZMM homes remain legal.
            let mut clearing = make_leaf_fn(leaf_id, &env);
            let clear = make_inst(
                0,
                &env,
                keys.vzeroupper.unwrap(),
                SelectedInstructionKind::VZeroUpper,
                &[],
            );
            let destroyed = clear.clobbers;
            clearing.blocks[0].instructions[0] = clear;
            clearing.virtual_registers.clear();
            let program = make_program(target, vec![caller.clone(), clearing]);
            let (_, legality, ranges) = allocation_inputs(&env, &program);
            let mut reuse = super::super::FunctionHomeReuse::with_options(true, false);
            let result = crate::allocation::home_assignment::assign_register_homes_reusing(
                &legality,
                &ranges,
                &env,
                Some(&mut reuse),
            );
            if bits == 256 {
                assert!(matches!(
                    result,
                    Err(crate::allocation::RegisterHomeError::NoCommonCandidate {
                        function: 0,
                        register: 1
                    })
                ));
            } else {
                let homes = result.unwrap();
                let view = env
                    .physical()
                    .model()
                    .view(home_view(&homes.plan().functions[0], vector.id.0))
                    .unwrap();
                assert!(view.units.iter().all(|unit| !destroyed.contains(unit)));
            }

            for callee in [make_leaf_fn(leaf_id, &env), leaf] {
                let program = make_program(target, vec![caller.clone(), callee]);
                let (_, legality, ranges) = allocation_inputs(&env, &program);
                assert!(matches!(
                    assign_register_homes(&legality, &ranges, &env),
                    Err(crate::allocation::RegisterHomeError::NoCommonCandidate {
                        function: 0,
                        register: 1
                    })
                ));
                let homes = run_alloc(&env, &program);
                let assigned = |index: usize| {
                    let view_id = home_view(&homes.plan().functions[index], vector.id.0);
                    &env.physical().model().views[usize::from(view_id.0)]
                };
                let live = assigned(0);
                if program.plan.functions[1].virtual_registers.len() > 1 {
                    let written = assigned(1);
                    assert!(
                        live.units
                            .iter()
                            .all(|unit| !written.write_units.contains(unit)
                                && !written.units.contains(unit))
                    );
                }
            }
        }
    }

    #[test]
    fn leaf_internal_callee_narrows_clobbers_and_keeps_caller_in_caller_saved_regs_on_arm64_and_x86_64()
     {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let caller_id = MachineId::new(1).unwrap();
            let leaf_id = MachineId::new(2).unwrap();
            // Place caller BEFORE leaf to prove bottom-up topological ordering.
            let caller = make_caller_fn(
                caller_id,
                &env,
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(leaf_id),
                },
                env.selected_keys().call_unit[0],
            );
            let program = make_program(target, vec![caller, make_leaf_fn(leaf_id, &env)]);

            // Negative twin: with IPRA disabled (empty selection), `v_live` uses a
            // callee-saved register across the leaf call.
            let (_, legality, ranges) = allocation_inputs(&env, &program);
            let baseline_homes = assign_register_homes(&legality, &ranges, &env).unwrap();
            let baseline_v_live = home_view(&baseline_homes.plan().functions[0], 0);
            assert!(
                is_callee_saved_view(&env, baseline_v_live),
                "{target:?}: expected callee-saved register without IPRA, got {:?}",
                env.physical().model().views[usize::from(baseline_v_live.0)].name
            );

            let homes = run_alloc(&env, &program);
            let v_live_view = home_view(&homes.plan().functions[0], 0);
            let leaf_written_view = homes.plan().functions[1].assignments[0].view;

            // With IPRA, `v_live` stays in a caller-saved register (zero callee-saved
            // prologue saves and zero spills!) disjoint from the leaf's written reg.
            assert!(
                !is_callee_saved_view(&env, v_live_view),
                "{target:?}: expected caller-saved register for v_live across leaf call, got {:?}",
                env.physical().model().views[usize::from(v_live_view.0)].name
            );
            let live_units = &env.physical().model().views[usize::from(v_live_view.0)].units;
            let leaf_units =
                &env.physical().model().views[usize::from(leaf_written_view.0)].write_units;
            assert!(
                live_units.iter().all(|unit| !leaf_units.contains(unit)),
                "{target:?}: v_live register must not alias leaf's written register"
            );
        }
    }

    #[test]
    fn mutual_recursion_and_indirect_or_foreign_calls_fall_back_to_full_abi_clobbers() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let call_unit_key = env.selected_keys().call_unit[0];
            let caller_id = MachineId::new(1).unwrap();
            let rec_a_id = MachineId::new(2).unwrap();
            let rec_b_id = MachineId::new(3).unwrap();
            let make_rec = |id: MachineId, callee: MachineId| {
                make_function(
                    id,
                    Vec::new(),
                    vec![call_machine(0, &env, call_unit_key, callee, &[])],
                    ret_unit(1, &env),
                )
            };
            let rec_program = make_program(
                target,
                vec![
                    make_caller_fn(
                        caller_id,
                        &env,
                        SelectedInstructionKind::CallUnit {
                            target: SelectedCallTarget::Machine(rec_a_id),
                        },
                        call_unit_key,
                    ),
                    make_rec(rec_a_id, rec_b_id),
                    make_rec(rec_b_id, rec_a_id),
                ],
            );
            for entry in CallGraphOrder::compute(&rec_program.plan).entries {
                if entry.index == 1 || entry.index == 2 {
                    assert!(
                        !entry.ipra_eligible,
                        "{target:?}: recursive cycle member must not be IPRA-eligible"
                    );
                }
            }
            let rec_homes = run_alloc(&env, &rec_program);
            assert!(
                is_callee_saved_view(&env, home_view(&rec_homes.plan().functions[0], 0)),
                "{target:?}: call into recursive cycle must conservatively use callee-saved reg"
            );

            for (call_kind, label) in [
                (
                    SelectedInstructionKind::CallUnit {
                        target: SelectedCallTarget::Callable {
                            contract: CallableContractId::new(1).unwrap(),
                        },
                    },
                    "indirect callable call",
                ),
                (
                    SelectedInstructionKind::NormalizedForeignCall {
                        boundary: BoundaryMachineId::new(1).unwrap(),
                        ordinal: 0,
                    },
                    "foreign FFI call",
                ),
            ] {
                let program = make_program(
                    target,
                    vec![
                        make_caller_fn(caller_id, &env, call_kind, call_unit_key),
                        make_leaf_fn(rec_a_id, &env),
                    ],
                );
                let homes = run_alloc(&env, &program);
                assert!(
                    is_callee_saved_view(&env, home_view(&homes.plan().functions[0], 0)),
                    "{target:?}: {label} must conservatively use callee-saved reg"
                );
            }
        }
    }

    #[test]
    fn mixed_simd_call_argument_setup_includes_the_private_integer_inputs() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let model = env.physical().model();
        let views: Vec<_> = [
            "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "q0", "q1",
        ]
        .iter()
        .map(|name| Some(model.view_named(name).unwrap().id))
        .collect();
        let key = *env
            .selected_keys()
            .call_unit_mixed
            .iter()
            .find(|key| {
                env.constraint(**key)
                    .unwrap()
                    .operands
                    .iter()
                    .map(|operand| operand.fixed_view)
                    .eq(views.iter().copied())
            })
            .unwrap();
        let inputs: Vec<_> = (0..12).map(VirtualRegisterId).collect();
        let instruction = call_machine(0, &env, key, MachineId::new(1).unwrap(), &inputs);
        let mut writes = UnitBitSet::default();
        extended_argument_writes(&mut writes, &instruction, env.physical());
        assert_units_written(
            model,
            &writes,
            &[
                ("x8", false),
                ("x9", true),
                ("x10", true),
                ("x11", false),
                ("q0", false),
                ("q1", false),
            ],
            "",
        );
    }

    #[test]
    fn private_argument_setup_writes_only_the_extra_inputs_in_use() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let inputs: Vec<_> = (0..13).map(VirtualRegisterId).collect();
        let instruction = call_machine(
            0,
            &env,
            env.selected_keys().call_unit[13],
            MachineId::new(1).unwrap(),
            &inputs,
        );
        let mut written = UnitBitSet::default();
        extended_argument_writes(&mut written, &instruction, env.physical());
        assert_units_written(
            env.physical().model(),
            &written,
            &[
                ("x8", false),
                ("x9", true),
                ("x10", true),
                ("x11", true),
                ("x12", true),
                ("x13", true),
                ("x14", false),
                ("x15", false),
            ],
            "",
        );
    }

    #[test]
    fn private_x86_setup_clobbers_only_the_extra_registers_in_use() {
        for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment
                .call_keys(calling_conventions::CallingPolicy::SystemVAMD64, true)
                .unwrap();
            assert_eq!(keys.call_unit.len(), 10);
            for (count, &key) in keys.call_unit.iter().enumerate().skip(6) {
                let inputs: Vec<_> = (0..count as u32).map(VirtualRegisterId).collect();
                let instruction =
                    call_machine(0, &environment, key, MachineId::new(1).unwrap(), &inputs);
                let mut written = UnitBitSet::default();
                extended_argument_writes(&mut written, &instruction, environment.physical());
                assert_units_written(
                    environment.physical().model(),
                    &written,
                    &[
                        ("r9", false),
                        ("r10", count >= 7),
                        ("r11", count >= 8),
                        ("rax", count == 9),
                        ("r12", false),
                    ],
                    &format!("{target:?} {count}"),
                );
            }
        }
    }

    #[test]
    fn aarch64_ipra_always_keeps_x16_x17_clobbered() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let leaf_id = MachineId::new(2).unwrap();
        let leaf = make_leaf_fn(leaf_id, &env);
        let program = make_program(NativeTarget::macos_arm64(), vec![leaf.clone()]);
        let homes = run_alloc(&env, &program);
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let context = IpraContext::with_availability(&env, &availability).unwrap();
        let mut table = IpraClobberTable::default();
        table.record_function(
            &leaf,
            &homes.plan().functions[0],
            env.physical(),
            &context,
            false,
        );
        let clobbers = table.get(leaf_id).unwrap();
        for scratch_name in ["x16", "x17"] {
            let view = env
                .physical()
                .model()
                .views
                .iter()
                .find(|view| &*view.name == scratch_name)
                .unwrap();
            for unit in &view.units {
                assert!(
                    clobbers.contains(unit),
                    "AArch64 IPRA must always keep frame/veneer scratch {scratch_name} clobbered"
                );
            }
        }
    }

    #[test]
    fn private_windows_argument_preferences_match_system_v() {
        let windows = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let linux = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let private = ArgumentViews::new(&windows, true);
        let native = ArgumentViews::new(&windows, false);
        let system_v = ArgumentViews::new(&linux, false);
        assert_eq!(private.mask, system_v.mask);
        assert!(private.views.is_empty() && system_v.views.is_empty());
        for name in ["rdi", "edi", "rsi", "esi", "xmm4", "xmm7"] {
            let index = usize::from(windows.physical().model().view_named(name).unwrap().id.0);
            assert!(private.mask.contains(index), "{name}");
            assert!(!native.mask.contains(index), "{name}");
        }
    }

    #[test]
    fn private_internal_callee_preserves_arg_registers_and_eliminates_caller_shuffles_on_arm64_and_x86_64()
     {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let add_key = keys.add_i64;
            let call_unit_2_key = keys.call_unit[2];
            let call_row = env.constraint(call_unit_2_key).unwrap();
            let arg0_view = call_row.operands[0].fixed_view.unwrap();
            let arg1_view = call_row.operands[1].fixed_view.unwrap();
            let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

            let caller_id = MachineId::new(1).unwrap();
            let callee_id = MachineId::new(2).unwrap();

            // Callee receives (p0 in arg0, p1 in arg1) and computes two local
            // scratch temporaries (t0, t1). Without argument-register
            // preservation, `t0`/`t1` would clobber `arg0`/`arg1` (or `x2`/`rdx`).
            let entry_param = |id: u32, parameter_index: u16, view| VirtualRegister {
                id: VirtualRegisterId(id),
                class: gpr_class,
                scalar_type: unsigned64(),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: semantic_vocabulary::ValueId::new(u64::from(id) + 1).unwrap(),
                    parameter_index: parameter_index.into(),
                },
                definition_site: None,
                entry_fixed_view: Some(view),
            };
            let p0 = entry_param(0, 0, arg0_view);
            let p1 = entry_param(1, 1, arg1_view);
            let t0 = make_vreg(2, gpr_class, 0);
            let t1 = make_vreg(3, gpr_class, 1);
            let callee_inst0 = make_inst(
                0,
                &env,
                add_key,
                SelectedInstructionKind::WrappingAddI64,
                &[t0.id, p0.id, p1.id],
            );
            let callee_inst1 = make_inst(
                1,
                &env,
                add_key,
                SelectedInstructionKind::WrappingAddI64,
                &[t1.id, t0.id, p1.id],
            );
            let callee = make_function(
                callee_id,
                vec![p0, p1, t0, t1],
                vec![callee_inst0, callee_inst1],
                ret_unit(2, &env),
            );

            // Caller materializes a0 and a1, passes them directly to
            // `callee(a0, a1)` TWICE while keeping both live across the first
            // call. With callee argument-register preservation + IPRA, `callee`
            // does not clobber arg0/arg1, so `a0` and `a1` stay pinned in
            // `arg0_view` and `arg1_view` across both calls with zero shuffles!
            let a0 = make_vreg(0, gpr_class, 0);
            let a1 = make_vreg(1, gpr_class, 1);
            let caller = make_function(
                caller_id,
                vec![a0.clone(), a1.clone()],
                vec![
                    mat_i64(0, &env, 10, a0.id),
                    mat_i64(1, &env, 20, a1.id),
                    call_machine(2, &env, call_unit_2_key, callee_id, &[a0.id, a1.id]),
                    call_machine(3, &env, call_unit_2_key, callee_id, &[a0.id, a1.id]),
                ],
                ret_unit(4, &env),
            );

            let program = make_program(target, vec![caller, callee]);
            let homes = run_alloc(&env, &program);
            let caller_homes = &homes.plan().functions[0];
            let callee_homes = &homes.plan().functions[1];

            // 1. Callee scratch temporaries t0/t1 must NOT clobber arg0/arg1.
            for scratch_id in [2u32, 3] {
                let view = home_view(callee_homes, scratch_id);
                let name = &env.physical().model().views[usize::from(view.0)].name;
                assert!(
                    !is_abi_argument_view_name(target, false, name),
                    "{target:?}: private internal callee scratch {scratch_id:?} should use non-argument scratch reg, got {name}"
                );
            }

            // 2. Caller's a0 and a1 stay pinned directly in arg0_view and arg1_view
            //    across call1 so both call sites execute with zero shuffles!
            assert_eq!(
                home_view(caller_homes, 0),
                arg0_view,
                "{target:?}: caller a0 should coalesce directly into arg0 register with zero shuffle"
            );
            assert_eq!(
                home_view(caller_homes, 1),
                arg1_view,
                "{target:?}: caller a1 should coalesce directly into arg1 register with zero shuffle"
            );
        }
    }

    #[test]
    fn indirect_call_does_not_receive_internal_arg_passthrough_on_arm64_and_x86_64() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let copy_key = keys.copy_i64;
            let call_unit_2_key = keys.call_unit[2];
            let arg1_view = env.constraint(call_unit_2_key).unwrap().operands[1]
                .fixed_view
                .unwrap();
            let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

            let a0 = make_vreg(0, gpr_class, 0);
            let a1 = make_vreg(1, gpr_class, 1);
            let c1_arg0 = make_vreg(2, gpr_class, 2);
            let c1_arg1 = make_vreg(3, gpr_class, 3);
            let c2_arg0 = make_vreg(4, gpr_class, 5);
            let c2_arg1 = make_vreg(5, gpr_class, 6);
            let copy = |id, src, dst| {
                make_inst(
                    id,
                    &env,
                    copy_key,
                    SelectedInstructionKind::CopyI64,
                    &[src, dst],
                )
            };
            let indirect = |id, args: &[VirtualRegisterId]| {
                make_inst(
                    id,
                    &env,
                    call_unit_2_key,
                    SelectedInstructionKind::CallUnit {
                        target: SelectedCallTarget::Callable {
                            contract: CallableContractId::new(1).unwrap(),
                        },
                    },
                    args,
                )
            };
            let caller = make_function(
                MachineId::new(1).unwrap(),
                vec![
                    a0.clone(),
                    a1.clone(),
                    c1_arg0.clone(),
                    c1_arg1.clone(),
                    c2_arg0.clone(),
                    c2_arg1.clone(),
                ],
                vec![
                    mat_i64(0, &env, 10, a0.id),
                    mat_i64(1, &env, 20, a1.id),
                    copy(2, a0.id, c1_arg0.id),
                    copy(3, a1.id, c1_arg1.id),
                    indirect(4, &[c1_arg0.id, c1_arg1.id]),
                    copy(5, a0.id, c2_arg0.id),
                    copy(6, a1.id, c2_arg1.id),
                    indirect(7, &[c2_arg0.id, c2_arg1.id]),
                ],
                ret_unit(8, &env),
            );
            let program = make_program(
                target,
                vec![caller, make_leaf_fn(MachineId::new(2).unwrap(), &env)],
            );
            let homes = run_alloc(&env, &program);
            let a1_view = home_view(&homes.plan().functions[0], 1);
            assert_ne!(
                a1_view, arg1_view,
                "{target:?}: indirect call must NOT keep live value in caller-saved arg1 register"
            );
            assert!(
                is_callee_saved_view(&env, a1_view),
                "{target:?}: indirect call must conservatively place live value in callee-saved register"
            );
        }
    }

    #[test]
    fn record_function_fails_closed_when_def_operand_has_no_home_or_fixed_view() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        let leaf = make_leaf_fn(callee_id, &env);
        let program = make_program(NativeTarget::macos_arm64(), vec![leaf.clone()]);
        let (availability, _, _) = allocation_inputs(&env, &program);
        let context = IpraContext::with_availability(&env, &availability).unwrap();

        let mut table = IpraClobberTable::default();
        let empty_homes = FunctionRegisterHomes {
            machine: callee_id,
            assignments: Vec::new(),
        };
        table.record_function(&leaf, &empty_homes, env.physical(), &context, false);
        assert!(
            table.get(callee_id).is_none(),
            "incomplete homes missing a Def operand must fail closed instead of recording an empty clobber set"
        );
    }

    #[test]
    fn refine_caller_legality_blocks_callee_units_absent_from_call_arch_actions() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        let caller = make_caller_fn(
            MachineId::new(1).unwrap(),
            &env,
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(callee_id),
            },
            env.selected_keys().call_unit[0],
        );
        let leaf = make_leaf_fn(callee_id, &env);
        let program = make_program(NativeTarget::macos_arm64(), vec![caller.clone(), leaf]);
        let (availability, legality, ranges) = allocation_inputs(&env, &program);
        let context = IpraContext::with_availability(&env, &availability).unwrap();

        // Callee claims to clobber a callee-saved register (`x19`) that is NOT
        // in the call instruction's architectural clobber actions.
        let x19 = env.physical().model().view_named("x19").unwrap();
        let mut table = IpraClobberTable::default();
        table.insert(callee_id, x19.units.clone());

        let refined = refine_caller_legality(
            &caller,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            env.physical(),
            &context,
            &table,
        );
        // Live-across-call vreg 0 must NOT retain `x19` at the call's after_point.
        let call_after_point =
            LiveRangePoint(ranges.plan().functions[0].block_domains[0].start.0 + 3);
        let span = refined
            .spans(&refined.virtual_registers[0])
            .iter()
            .find(|span| span.start <= call_after_point && call_after_point < span.end)
            .expect("vreg 0 span at call after_point");
        assert!(
            !refined.span_candidates(span).contains(&x19.id),
            "callee clobber unit absent from call architectural actions must still be excluded from refined candidates"
        );

        // If a callee clobbers EVERY allocatable unit of the class, refined candidates
        // must become empty (fail closed) rather than falling back to the unrefined span.
        let mut all_gpr_units = UnitBitSet::default();
        for view in &env.physical().model().views {
            if view.allocatable {
                all_gpr_units.extend_slice(&view.units);
            }
        }
        table.insert(callee_id, all_gpr_units.to_sorted_vec());
        let refined_empty = refine_caller_legality(
            &caller,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            env.physical(),
            &context,
            &table,
        );
        let empty_span = refined_empty
            .spans(&refined_empty.virtual_registers[0])
            .iter()
            .find(|span| span.start <= call_after_point && call_after_point < span.end)
            .expect("vreg 0 span at call after_point");
        assert!(
            refined_empty.span_candidates(empty_span).is_empty(),
            "fully clobbered candidate set must stay empty instead of falling back to clobbered original candidates"
        );
    }
}
