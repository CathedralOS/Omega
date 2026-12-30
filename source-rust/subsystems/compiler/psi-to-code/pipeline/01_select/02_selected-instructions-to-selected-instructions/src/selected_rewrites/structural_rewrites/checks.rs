//! Exercise structural rewrites step by step and check their postconditions.

// Test-only harness that captures intermediate `StructuralRewriteStep` plans, replays each
// rewrite to verify determinism, and checks call-reachability and reference postconditions.

use super::*;
use crate::selected_rewrites::successors::terminator_successors;
use selected_instructions::{InlinedCalleeRecord, SelectedCallTarget, VirtualRegisterOrigin};
use semantic_vocabulary::MachineId;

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
        // Selected structural rewrites never inline callees or add specialized clones.
        if !inlined_callees.is_empty()
            || output.contracts.specialized_clones().iter().any(|record| {
                input
                    .contracts
                    .specialized_clones()
                    .binary_search_by_key(&record.clone, |existing| existing.clone)
                    .is_err()
            })
        {
            return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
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
        let mut remaining = output.functions.iter().peekable();
        for before in input.functions.iter() {
            let machine = before.machine;
            let Some(after) = remaining.next_if(|function| function.machine == machine) else {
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
            if !calls_and_entry_unchanged(before, after) {
                return Err(StructuralRewriteValidationError::PostconditionFailed {
                    optimization,
                    machine,
                });
            }
        }
        if remaining.next().is_some() {
            return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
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
