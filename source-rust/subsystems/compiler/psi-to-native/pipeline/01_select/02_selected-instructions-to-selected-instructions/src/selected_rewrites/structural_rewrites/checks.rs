//! Exercise structural rewrites step by step and check their postconditions.
use super::*;
use selected_instructions::{SelectedCallTarget, VirtualRegisterOrigin, terminator_successors};
use semantic_vocabulary::MachineId;

impl StructuralRewrite {
    fn check_postconditions(
        self,
        input: &SelectedInstructionPlan,
        output: &SelectedInstructionPlan,
    ) -> Result<(), StructuralRewriteValidationError> {
        let optimization = self.optimization();
        if !Arc::ptr_eq(&input.contracts, &output.contracts) && input.contracts != output.contracts
            || input.psi != output.psi
            || input.work_schedule != output.work_schedule
            || input.target != output.target
            || input.entry != output.entry
            || input.functions.len() != output.functions.len()
        {
            return Err(StructuralRewriteValidationError::ProgramChanged { optimization });
        }
        let graph = match self {
            Self::AcyclicCallInlining => Some(InputCallGraph::new(input)),
            Self::PackedVectorPromotion => None,
        };
        for (position, (before, after)) in input
            .functions
            .iter()
            .zip(output.functions.iter())
            .enumerate()
        {
            let machine = before.machine;
            if after.machine != machine
                || after.attachment != before.attachment
                || after.structural != before.structural
            {
                return Err(StructuralRewriteValidationError::SignatureChanged {
                    optimization,
                    machine,
                });
            }
            references_resolve(after).map_err(|reason| {
                StructuralRewriteValidationError::MalformedOutput {
                    optimization,
                    machine,
                    reason,
                }
            })?;
            let kept = match &graph {
                Some(graph) => calls_stay_within_reach(graph, position, after),
                None => calls_and_entry_unchanged(before, after),
            };
            if !kept {
                return Err(StructuralRewriteValidationError::PostconditionFailed {
                    optimization,
                    machine,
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

    /// The rewritten program under the input program's identities.
    pub(crate) fn output_program(&self, input: &SelectedProgram) -> SelectedProgram {
        SelectedProgram {
            plan: Arc::clone(self.output()),
            optimization_unit: input.optimization_unit,
            work_schedule: input.work_schedule,
        }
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
        let output = Arc::new(execute(rewrite, &current, environment)?);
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
        let replayed = execute(step.rewrite, &step.input, environment)
            .map_err(StructuralRewriteValidationError::Execution)?;
        if replayed != *step.output {
            return Err(StructuralRewriteValidationError::Nondeterministic {
                optimization: step.rewrite.optimization(),
            });
        }
        step.rewrite
            .check_postconditions(&step.input, &step.output)?;
    }
    Ok(())
}

/// Every block, instruction and register a function names exists in it.
fn references_resolve(function: &SelectedFunction) -> Result<(), &'static str> {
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
    let mut defined = Vec::with_capacity(instruction_count);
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

/// The calls each input function makes, indexed by function position, with a
/// sorted machine lookup.
struct InputCallGraph {
    positions: Vec<(MachineId, usize)>,
    targets: Vec<Vec<SelectedCallTarget>>,
}

impl InputCallGraph {
    fn new(plan: &SelectedInstructionPlan) -> Self {
        let mut positions: Vec<(MachineId, usize)> = plan
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function.machine, index))
            .collect();
        if !positions.is_sorted_by_key(|(machine, _)| *machine) {
            positions.sort_unstable();
        }
        Self {
            positions,
            targets: plan
                .functions
                .iter()
                .map(|function| call_targets(function).collect())
                .collect(),
        }
    }

    fn position(&self, machine: MachineId) -> Option<usize> {
        self.positions
            .binary_search_by_key(&machine, |(candidate, _)| *candidate)
            .ok()
            .map(|found| self.positions[found].1)
    }
}

/// Inlining copies callee bodies, so a caller may afterwards call what its
/// callees called, but never a machine its input calls could not reach.
fn calls_stay_within_reach(graph: &InputCallGraph, start: usize, after: &SelectedFunction) -> bool {
    if call_targets(after).next().is_none() {
        return true;
    }
    let mut reached = vec![false; graph.targets.len()];
    let mut expanded = vec![false; graph.targets.len()];
    let mut other_targets: Vec<SelectedCallTarget> = Vec::new();
    let mut pending = vec![start];
    expanded[start] = true;
    while let Some(caller) = pending.pop() {
        for target in &graph.targets[caller] {
            let callee = match target {
                SelectedCallTarget::Machine(machine) => graph.position(*machine),
                _ => None,
            };
            match callee {
                Some(callee) => {
                    reached[callee] = true;
                    if !std::mem::replace(&mut expanded[callee], true) {
                        pending.push(callee);
                    }
                }
                None if !other_targets.contains(target) => other_targets.push(*target),
                None => {}
            }
        }
    }
    call_targets(after).all(|target| {
        let callee = match target {
            SelectedCallTarget::Machine(machine) => graph.position(machine),
            _ => None,
        };
        callee.map_or_else(|| other_targets.contains(&target), |callee| reached[callee])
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
    let mut remaining: Vec<_> = call_targets(after).collect();
    for target in call_targets(before) {
        let Some(pos) = remaining.iter().position(|candidate| *candidate == target) else {
            return false;
        };
        remaining.swap_remove(pos);
    }
    remaining.is_empty()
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
