//! Exercise structural rewrites step by step and check their postconditions.

// Test-only harness that captures intermediate `StructuralRewriteStep` plans, replays each
// rewrite to verify determinism, and checks call-reachability and reference postconditions.

use super::*;
use crate::selected_rewrites::successors::terminator_successors;
use selected_instructions::{InlinedCalleeRecord, SelectedCallTarget, VirtualRegisterOrigin};
use semantic_vocabulary::MachineId;
use target_vocabulary::{CallSiteOwner, NativeCallOrigin};

/// A copied call keeps its original operation at the end of its inline path.
/// Check the input before the rewrite can prune either body or renumber calls.
fn authored_call_sites(
    input: &SelectedInstructionPlan,
    graph: &InputCallGraph,
) -> Vec<InlinedCalleeRecord> {
    let mut sites = Vec::new();
    for function in input.functions.iter() {
        for contract in function.calls.iter() {
            let CallSiteOwner::Operation(operation) = contract.owner else {
                continue;
            };
            let target_vocabulary::NativeCallTarget::Machine(callee) = contract.call.target else {
                continue;
            };
            if matches!(contract.call.source, NativeCallOrigin::Authored)
                && contract.call.suspension_crossing.is_none()
                && graph.position(callee).is_some()
            {
                let (caller, call_operation) = contract
                    .inline_path
                    .iter()
                    .last()
                    .unwrap_or((function.machine, operation));
                sites.push(InlinedCalleeRecord {
                    caller,
                    callee,
                    call_operation,
                });
            }
        }
    }
    sites.sort_unstable();
    sites
}

impl StructuralRewrite {
    fn check_postconditions(
        self,
        input: &SelectedInstructionPlan,
        output: &SelectedInstructionPlan,
        inlined_callees: Vec<InlinedCalleeRecord>,
    ) -> Result<(), StructuralRewriteValidationError> {
        let optimization = self.optimization();
        // Determinism checks compare the exact remapped plan. Independently
        // verify the new domains and require untouched facts to be identical.
        let mut expected = (*input.contracts).clone();
        let mut updates = Vec::new();
        for (machine, original) in input.contracts.all_selected_value_ranges() {
            let Some(after) = output.function(*machine) else {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            };
            if input.function(*machine) != Some(after) {
                if let Some(ranges) = output.contracts.shared_selected_value_ranges(*machine) {
                    ranges.verify_for_function(after).map_err(|_| {
                        StructuralRewriteValidationError::ProgramChanged { optimization }
                    })?;
                    updates.push((*machine, ranges));
                }
            } else {
                updates.push((*machine, Arc::clone(original)));
            }
        }
        expected = expected.with_selected_value_ranges(updates);
        let graph = match self {
            Self::ScalarCleanup
            | Self::PackedVectorPromotion
            | Self::GraphSearch(_)
            | Self::ReductionReassociation
            | Self::LoopOptimization
            | Self::PressureAwareScheduling => None,
        };
        // A folded branch can also remove calls. Use the actual inline decisions
        // before publication, independently bound to their original call sites.
        if !inlined_callees.is_empty() {
            let Some(graph) = &graph else {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            };
            let sites = authored_call_sites(input, graph);
            if inlined_callees
                .iter()
                .any(|record| sites.binary_search(record).is_err())
            {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            }
            expected = expected.with_inlined_callees(inlined_callees);
        }
        let new_specialized_clones: Vec<_> = output
            .contracts
            .specialized_clones()
            .iter()
            .copied()
            .filter(|record| {
                input
                    .contracts
                    .specialized_clones()
                    .binary_search_by_key(&record.clone, |existing| existing.clone)
                    .is_err()
            })
            .collect();
        if !new_specialized_clones.is_empty() {
            if true {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            }
            for record in &new_specialized_clones {
                if !internal_body(&input.contracts, input.entry, record.original)
                    || input.function(record.original).is_none()
                {
                    return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
                }
            }
            expected = expected
                .with_specialized_clones(new_specialized_clones.clone())
                .map_err(|_| StructuralRewriteValidationError::ProgramChanged { optimization })?;
        }
        if expected != *output.contracts
            || input.psi != output.psi
            || input.work_schedule != output.work_schedule
            || input.target != output.target
            || input.entry != output.entry
            || input.functions.len() != output.functions.len()
        {
            return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
        }
        let mut defined_buffer: Vec<bool> = Vec::new();
        let mut reachability_scratch = ReachabilityScratch::default();
        let mut remaining = output.functions.iter().peekable();
        for (position, before) in input.functions.iter().enumerate() {
            let machine = before.machine;
            let Some(after) = remaining.next_if(|function| function.machine == machine) else {
                // Independently check that a former direct target has no surviving
                // callers and cannot be entered from outside the rewritten graph.
                let target = SelectedCallTarget::Machine(machine);
                if graph
                    .as_ref()
                    .is_some_and(|graph| graph.targets.contains(&target))
                    && internal_body(&input.contracts, input.entry, machine)
                    && !output
                        .functions
                        .iter()
                        .flat_map(call_targets)
                        .any(|call| call == target)
                {
                    continue;
                }
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            };
            if after.attachment != before.attachment || after.structural != before.structural {
                return Err(StructuralRewriteValidationError::SignatureChanged {
                    optimization,
                    machine,
                });
            }
            references_resolve(after, &mut defined_buffer).map_err(|reason| {
                StructuralRewriteValidationError::MalformedOutput {
                    optimization,
                    machine,
                    reason,
                }
            })?;
            let kept = match &graph {
                Some(graph) => calls_stay_within_reach(
                    graph,
                    position,
                    after,
                    &output.contracts,
                    &mut reachability_scratch,
                ),
                None => calls_and_entry_unchanged(before, after),
            };
            if !kept {
                return Err(StructuralRewriteValidationError::PostconditionFailed {
                    optimization,
                    machine,
                });
            }
        }
        for extra in remaining {
            let Some(record) = new_specialized_clones
                .iter()
                .find(|record| record.clone == extra.machine)
            else {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            };
            let Some(before) = input.function(record.original) else {
                return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
            };
            if extra.attachment != before.attachment || extra.structural != before.structural {
                return Err(StructuralRewriteValidationError::SignatureChanged {
                    optimization,
                    machine: extra.machine,
                });
            }
            references_resolve(extra, &mut defined_buffer).map_err(|reason| {
                StructuralRewriteValidationError::MalformedOutput {
                    optimization,
                    machine: extra.machine,
                    reason,
                }
            })?;
            if let Some(graph) = &graph
                && let Some(orig_pos) = graph.position(record.original)
                && !calls_stay_within_reach(
                    graph,
                    orig_pos,
                    extra,
                    &output.contracts,
                    &mut reachability_scratch,
                )
            {
                return Err(StructuralRewriteValidationError::PostconditionFailed {
                    optimization,
                    machine: extra.machine,
                });
            }
        }
        Ok(())
    }
}

/// One applied rewrite: the program it read and the program it produced.
#[derive(Debug, Clone)]
pub(crate) struct StructuralRewriteStep {
    rewrite: StructuralRewrite,
    input: Arc<SelectedInstructionPlan>,
    output: Arc<SelectedInstructionPlan>,
}

/// Intermediate plans captured only by tests.
#[derive(Debug, Clone)]
pub(crate) struct StructuralRewriteRun {
    steps: Vec<StructuralRewriteStep>,
    custody: StagedOptimizedCustodyCore,
    environment: ValidatedTargetRegisterEnvironment,
    selections: OptimizationSelections,
}

impl StructuralRewriteRun {
    pub(crate) fn output(&self) -> &Arc<SelectedInstructionPlan> {
        &self
            .steps
            .last()
            .expect("a structural rewrite run has at least one step")
            .output
    }
}

/// Run every selected structural rewrite over `program`, or nothing when the
/// selection names none.
pub(crate) fn run_structural_rewrites(
    program: &SelectedProgram,
    custody: StagedOptimizedCustodyCore,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &OptimizationSelections,
) -> Result<Option<StructuralRewriteRun>, StructuralRewriteError> {
    if custody.register_environment != environment.identity() {
        return Err(StructuralRewriteError::custody_because(
            "the register environment is not the one selection used",
        ));
    }
    let rewrites = selected_structural_rewrites(selections);
    if rewrites.is_empty() {
        return Ok(None);
    }
    require_applicable(&rewrites, environment)?;
    let mut steps = Vec::with_capacity(rewrites.len());
    let mut current = Arc::clone(&program.plan);
    for rewrite in rewrites {
        let output = Arc::new(execute(
            rewrite,
            &current,
            environment,
            custody.budget_per_pass,
        )?);
        steps.push(StructuralRewriteStep {
            rewrite,
            input: std::mem::replace(&mut current, Arc::clone(&output)),
            output,
        });
    }
    Ok(Some(StructuralRewriteRun {
        steps,
        custody,
        environment: environment.clone(),
        selections: selections.clone(),
    }))
}

/// Check a kept run against the selection and target it claims, re-execute
/// each step from its kept input, and check each rewrite's postconditions.
pub(crate) fn validate_structural_rewrites(
    run: &StructuralRewriteRun,
) -> Result<(), StructuralRewriteValidationError> {
    let environment = &run.environment;
    let rewrites = selected_structural_rewrites(&run.selections);
    if run
        .steps
        .iter()
        .map(|step| step.rewrite)
        .ne(rewrites.iter().copied())
    {
        return Err(StructuralRewriteValidationError::SelectionMismatch);
    }
    if run.custody.register_environment != environment.identity() {
        return Err(StructuralRewriteValidationError::OtherProgram);
    }
    require_applicable(&rewrites, environment)
        .map_err(StructuralRewriteValidationError::Execution)?;
    for (step, next) in run.steps.iter().zip(run.steps.iter().skip(1)) {
        if !Arc::ptr_eq(&step.output, &next.input) && *step.output != *next.input {
            return Err(StructuralRewriteValidationError::OtherProgram);
        }
    }
    for step in &run.steps {
        let bodies = rewrite_bodies(
            step.rewrite,
            &step.input,
            environment,
            run.custody.budget_per_pass,
        )
        .map_err(StructuralRewriteValidationError::Execution)?;
        let inlined_callees = bodies.inlined_callees.clone();
        let replayed = bodies
            .publish(&step.input)
            .map_err(StructuralRewriteValidationError::Execution)?;
        if replayed != *step.output {
            return Err(StructuralRewriteValidationError::Nondeterministic {
                optimization: step.rewrite.optimization(),
            });
        }
        step.rewrite
            .check_postconditions(&step.input, &step.output, inlined_callees)?;
    }
    Ok(())
}

/// Every block, instruction and register a function names exists in it.
fn references_resolve(
    function: &SelectedFunction,
    defined: &mut Vec<bool>,
) -> Result<(), &'static str> {
    if !function.ids_are_positions() {
        return Err("block or register ids are not their positions");
    }
    let blocks = function.blocks.len();
    if function.entry_block.0 as usize >= blocks {
        return Err("entry block is missing");
    }
    let registers = function.virtual_registers.len();
    let instruction_count: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    defined.clear();
    if defined.capacity() < instruction_count {
        defined.reserve(instruction_count - defined.capacity());
    }
    for instruction in function.instructions_and_terminators() {
        let index = instruction.id.0 as usize;
        if defined.len() <= index {
            defined.resize(index + 1, false);
        }
        if std::mem::replace(&mut defined[index], true) {
            return Err("an instruction id repeats");
        }
        if instruction
            .operands
            .iter()
            .any(|operand| operand.virtual_register.0 as usize >= registers)
        {
            return Err("an operand names a missing register");
        }
    }
    let exists = |id: SelectedInstructionId| defined.get(id.0 as usize).copied() == Some(true);
    for block in function.blocks.iter() {
        if terminator_successors(&block.terminator)
            .iter()
            .any(|edge| edge.block.0 as usize >= blocks)
        {
            return Err("a successor names a missing block");
        }
    }
    for register in &function.virtual_registers {
        let resolves = match register.origin {
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => exists(instruction),
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register: VirtualRegisterId(spilled),
            } => exists(instruction) && (spilled as usize) < registers,
            VirtualRegisterOrigin::BlockParameter { block, .. } => (block.0 as usize) < blocks,
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => true,
        };
        if !resolves {
            return Err("a register origin names a missing instruction or block");
        }
    }
    if !function.calls.iter().all(|call| exists(call.instruction))
        || !function
            .normalized_foreign_calls
            .iter()
            .all(|call| exists(call.instruction))
        || !function
            .memory_accesses
            .iter()
            .all(|access| exists(access.instruction))
    {
        return Err("a call or memory access names a missing instruction");
    }
    Ok(())
}

fn call_target(instruction: &SelectedInstruction) -> Option<SelectedCallTarget> {
    instruction.kind.call_target()
}

fn call_targets(function: &SelectedFunction) -> impl Iterator<Item = SelectedCallTarget> + '_ {
    function
        .instructions_and_terminators()
        .filter_map(call_target)
}

/// The calls each input function makes, stored as a flat CSR indexed by function
/// position, with a sorted machine lookup.
struct InputCallGraph {
    positions: Vec<(MachineId, usize)>,
    target_offsets: Vec<usize>,
    targets: Vec<SelectedCallTarget>,
}

impl InputCallGraph {
    #[allow(
        dead_code,
        reason = "retained for structural call-graph validation helpers"
    )]
    fn new(plan: &SelectedInstructionPlan) -> Self {
        let function_count = plan.functions.len();
        let mut positions: Vec<(MachineId, usize)> = Vec::with_capacity(function_count);
        let mut target_offsets: Vec<usize> = Vec::with_capacity(function_count + 1);
        let mut targets: Vec<SelectedCallTarget> = Vec::new();
        target_offsets.push(0);
        for (function_index, function) in plan.functions.iter().enumerate() {
            positions.push((function.machine, function_index));
            targets.extend(call_targets(function));
            target_offsets.push(targets.len());
        }
        if !positions.is_sorted_by_key(|(machine, _)| *machine) {
            positions.sort_unstable();
        }
        Self {
            positions,
            target_offsets,
            targets,
        }
    }

    #[inline]
    fn function_count(&self) -> usize {
        self.positions.len()
    }

    #[inline]
    fn targets_of(&self, function_index: usize) -> &[SelectedCallTarget] {
        let start = self.target_offsets[function_index];
        let end = self.target_offsets[function_index + 1];
        &self.targets[start..end]
    }

    fn position(&self, machine: MachineId) -> Option<usize> {
        self.positions
            .binary_search_by_key(&machine, |(candidate, _)| *candidate)
            .ok()
            .map(|found| self.positions[found].1)
    }
}

const OTHER_CALL_TARGETS_INLINE_LIMIT: usize = 16;

// Inline small-set / open-addressed hash table for non-machine call targets; promotes to
// a power-of-two table at `OTHER_CALL_TARGETS_INLINE_LIMIT` and grows at 70% load.
enum OtherCallTargetSet {
    Inline(Vec<SelectedCallTarget>),
    Table {
        slots: std::sync::Arc<[Option<SelectedCallTarget>]>,
        occupied: usize,
    },
}

impl Default for OtherCallTargetSet {
    fn default() -> Self {
        Self::Inline(Vec::new())
    }
}

impl OtherCallTargetSet {
    fn target_hash(target: SelectedCallTarget) -> usize {
        let (tag, raw) = match target {
            SelectedCallTarget::Machine(machine) => (0u64, machine.get()),
            SelectedCallTarget::Callable { contract } => (1u64, contract.get()),
        };
        let mixed =
            tag.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ raw.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 30)).wrapping_mul(0x94d0_49bb_1331_11eb) as usize
    }

    fn clear(&mut self) {
        match self {
            Self::Inline(entries) => entries.clear(),
            Self::Table { slots, occupied } => {
                if *occupied > 0 {
                    std::sync::Arc::get_mut(slots)
                        .expect("unique OtherCallTargetSet slots")
                        .fill(None);
                    *occupied = 0;
                }
            }
        }
    }

    fn contains(&self, target: &SelectedCallTarget) -> bool {
        match self {
            Self::Inline(entries) => entries.contains(target),
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = Self::target_hash(*target) & mask;
                loop {
                    match slots[slot_index] {
                        None => return false,
                        Some(existing) if existing == *target => return true,
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn insert(&mut self, target: SelectedCallTarget) -> bool {
        match self {
            Self::Inline(entries) => {
                if entries.contains(&target) {
                    return false;
                }
                if entries.len() < OTHER_CALL_TARGETS_INLINE_LIMIT {
                    entries.push(target);
                    return true;
                }
                let mut slots = vec![None; OTHER_CALL_TARGETS_INLINE_LIMIT * 4];
                let mut occupied = 0usize;
                for existing in entries.drain(..) {
                    if Self::insert_into_slots(&mut slots, existing) {
                        occupied += 1;
                    }
                }
                let inserted = Self::insert_into_slots(&mut slots, target);
                if inserted {
                    occupied += 1;
                }
                *self = Self::Table {
                    slots: std::sync::Arc::from(slots),
                    occupied,
                };
                inserted
            }
            Self::Table { slots, occupied } => {
                if (*occupied + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().flatten().copied() {
                        Self::insert_into_slots(&mut grown, existing);
                    }
                    *slots = std::sync::Arc::from(grown);
                }
                let slots =
                    std::sync::Arc::get_mut(slots).expect("unique OtherCallTargetSet slots");
                let inserted = Self::insert_into_slots(slots, target);
                if inserted {
                    *occupied += 1;
                }
                inserted
            }
        }
    }

    fn insert_into_slots(
        slots: &mut [Option<SelectedCallTarget>],
        target: SelectedCallTarget,
    ) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = Self::target_hash(target) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some(target);
                    return true;
                }
                Some(existing) if existing == target => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
}

#[derive(Default)]
struct ReachabilityScratch {
    reached_stamp: Vec<u32>, // Function reached in the current DFS when entry == `current_stamp`.
    expanded_stamp: Vec<u32>, // Function whose outgoing calls were already pushed in the current DFS.
    current_stamp: u32, // Incremented per query to avoid O(functions) clears; wraps to 1 on `u32::MAX`.
    other_targets: OtherCallTargetSet,
    pending: Vec<usize>,
}

impl ReachabilityScratch {
    fn begin(&mut self, function_count: usize) -> u32 {
        if self.reached_stamp.len() < function_count {
            self.reached_stamp.resize(function_count, 0);
            self.expanded_stamp.resize(function_count, 0);
        }
        if self.current_stamp == u32::MAX {
            self.reached_stamp.fill(0);
            self.expanded_stamp.fill(0);
            self.current_stamp = 1;
        } else {
            self.current_stamp += 1;
        }
        self.other_targets.clear();
        self.pending.clear();
        self.current_stamp
    }
}

fn cmp_call_target(left: &SelectedCallTarget, right: &SelectedCallTarget) -> std::cmp::Ordering {
    match (*left, *right) {
        (SelectedCallTarget::Machine(left_machine), SelectedCallTarget::Machine(right_machine)) => {
            left_machine.cmp(&right_machine)
        }
        (SelectedCallTarget::Machine(_), SelectedCallTarget::Callable { .. }) => {
            std::cmp::Ordering::Less
        }
        (SelectedCallTarget::Callable { .. }, SelectedCallTarget::Machine(_)) => {
            std::cmp::Ordering::Greater
        }
        (
            SelectedCallTarget::Callable {
                contract: left_contract,
            },
            SelectedCallTarget::Callable {
                contract: right_contract,
            },
        ) => left_contract.cmp(&right_contract),
    }
}

/// Inlining copies callee bodies, so a caller may afterwards call what its
/// callees called, but never a machine its input calls could not reach.
fn calls_stay_within_reach(
    graph: &InputCallGraph,
    start: usize,
    after: &SelectedFunction,
    contracts: &selected_instructions::SelectedProgramContracts,
    scratch: &mut ReachabilityScratch,
) -> bool {
    if call_targets(after).next().is_none() {
        return true;
    }
    let start_targets = graph.targets_of(start);
    if start_targets.is_empty() {
        return false;
    }
    if call_targets(after).eq(start_targets.iter().copied()) {
        return true;
    }
    let stamp = scratch.begin(graph.function_count());
    scratch.pending.push(start);
    scratch.expanded_stamp[start] = stamp;
    while let Some(caller) = scratch.pending.pop() {
        for target in graph.targets_of(caller) {
            let callee = match target {
                SelectedCallTarget::Machine(machine) => graph.position(*machine),
                _ => None,
            };
            match callee {
                Some(callee) => {
                    scratch.reached_stamp[callee] = stamp;
                    if scratch.expanded_stamp[callee] != stamp {
                        scratch.expanded_stamp[callee] = stamp;
                        scratch.pending.push(callee);
                    }
                }
                None => {
                    scratch.other_targets.insert(*target);
                }
            }
        }
    }
    call_targets(after).all(|target| {
        let callee = match target {
            SelectedCallTarget::Machine(machine) => {
                graph.position(contracts.original_machine(machine))
            }
            _ => None,
        };
        callee.map_or_else(
            || scratch.other_targets.contains(&target),
            |callee| scratch.reached_stamp[callee] == stamp,
        )
    })
}

/// Promotion keeps the entry block, calls, and resolvable references while allowing
/// dead/empty jump block contraction and single-predecessor block merging.
fn calls_and_entry_unchanged(before: &SelectedFunction, after: &SelectedFunction) -> bool {
    if before.entry_block != after.entry_block {
        return false;
    }
    if call_targets(before).eq(call_targets(after)) {
        return true;
    }
    let mut before_targets: Vec<SelectedCallTarget> = call_targets(before).collect();
    let mut after_targets: Vec<SelectedCallTarget> = call_targets(after).collect();
    if before_targets.len() != after_targets.len() {
        return false;
    }
    before_targets.sort_unstable_by(cmp_call_target);
    after_targets.sort_unstable_by(cmp_call_target);
    before_targets == after_targets
}

/// Why a kept structural rewrite run failed its explicit validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructuralRewriteValidationError {
    /// The run's steps are not the rewrites the build selected.
    SelectionMismatch,
    /// A step did not start from the program before it.
    OtherProgram,
    /// Re-executing a step did not reproduce its output.
    Nondeterministic { optimization: Optimization },
    /// The rewrite could not run again on its own input.
    Execution(StructuralRewriteError),
    /// A step changed the program's contracts, target, entry or function roster.
    ProgramChanged { optimization: Optimization },
    /// A step changed a function's machine, attachment or structural signature.
    SignatureChanged {
        optimization: Optimization,
        machine: MachineId,
    },
    /// A step left a function naming something it does not contain.
    MalformedOutput {
        optimization: Optimization,
        machine: MachineId,
        reason: &'static str,
    },
    /// A step broke the rewrite's own postcondition on one function.
    PostconditionFailed {
        optimization: Optimization,
        machine: MachineId,
    },
}

failed_display!(
    StructuralRewriteValidationError,
    "selected structural rewrite validation failed"
);

#[path = "tests.rs"]
mod tests;

#[cfg(test)]
mod other_call_target_set_tests {
    use super::*;
    use semantic_vocabulary::CallableContractId;

    #[test]
    fn other_call_target_set_deduplicates_grows_and_clears() {
        let mut set = OtherCallTargetSet::default();
        for entry_index in 1u64..=24 {
            let machine = SelectedCallTarget::Machine(
                MachineId::new(entry_index).expect("nonzero machine id"),
            );
            let callable = SelectedCallTarget::Callable {
                contract: CallableContractId::new(entry_index).expect("nonzero contract id"),
            };
            assert!(set.insert(machine));
            assert!(!set.insert(machine));
            assert!(set.insert(callable));
            assert!(!set.insert(callable));
        }
        assert!(matches!(set, OtherCallTargetSet::Table { .. }));
        for entry_index in 1u64..=24 {
            assert!(set.contains(&SelectedCallTarget::Machine(
                MachineId::new(entry_index).expect("nonzero machine id"),
            )));
            assert!(set.contains(&SelectedCallTarget::Callable {
                contract: CallableContractId::new(entry_index).expect("nonzero contract id"),
            }));
        }
        assert!(!set.contains(&SelectedCallTarget::Machine(
            MachineId::new(999).expect("nonzero machine id"),
        )));

        set.clear();
        assert!(!set.contains(&SelectedCallTarget::Machine(
            MachineId::new(1).expect("nonzero machine id"),
        )));
        let fresh = SelectedCallTarget::Machine(MachineId::new(77).expect("nonzero machine id"));
        assert!(set.insert(fresh));
        assert!(set.contains(&fresh));
    }
}
