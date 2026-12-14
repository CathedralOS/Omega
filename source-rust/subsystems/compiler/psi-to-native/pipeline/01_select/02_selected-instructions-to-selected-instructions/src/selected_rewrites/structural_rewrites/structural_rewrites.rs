/*
We run the whole-program `SelectedLowering` rewrites a build selects, before
liveness is staged and the pair-rule literal folds start:
`SelectedAcyclicCallInlining` (`../call_inlining/call_inlining.rs`) and then
`SelectedPackedVectorPromotion` (`../vector_promotion/vector_promotion.rs`). Neither is
legalization. Every target lowers a program without them, so a build that
does not name them in `builder.optimizations` never runs them
([exact selection](../../../../../../../../wiki/spec/build/optimizations.md#exact-selection)).
Instruction selection used to run both on every build.

The catalog row (`SELECTED_LOWERING_RULE_CATALOG`) names the rewrite, so this
coordinator reads the selected rows rather than its own name table. Promotion
needs the target's 128-bit packed register forms (supplied by both x86-64 and
AArch64), and a build selecting it for a target lacking those forms is refused
by name before any rewrite runs.

These rewrites do not need the pair-rule fixed point, which still refuses
many program shapes, so selecting only them never starts it. The run records
the program it ended with as the selected-lowering output in the program's
`SelectedOptimizationRecord`; a pair-rule run that follows replaces it with its
own and keeps this run as its source.

Tests check repeatability and each rewrite's postconditions.
*/

use crate::selected_rewrites::rewrites::SELECTED_LOWERING_RULE_CATALOG;
use optimization_core::{Optimization, OptimizationExecutionPhase, OptimizationSelections};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionPlan, SelectedInstructionProvenance, SelectedProgram,
    StagedOptimizedCustodyCore, VirtualRegisterId,
};
use std::sync::Arc;

/// One whole-program `SelectedLowering` rewrite. Its catalog row is the only
/// place that binds it to an optimization name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StructuralRewrite {
    AcyclicCallInlining,
    PackedVectorPromotion,
}

impl StructuralRewrite {
    fn optimization(self) -> Optimization {
        SELECTED_LOWERING_RULE_CATALOG
            .iter()
            .find(|entry| entry.payload().structural() == Some(self))
            .map(|entry| entry.optimization())
            .expect("every structural rewrite has a catalog row")
    }

    /// Whether this target supplies every instruction form the rewrite emits.
    fn supports(self, environment: &ValidatedTargetRegisterEnvironment) -> bool {
        match self {
            Self::AcyclicCallInlining => true,
            Self::PackedVectorPromotion => {
                crate::selected_rewrites::vector_promotion::supports_target(environment)
            }
        }
    }

    fn apply(
        self,
        functions: &mut [SelectedFunction],
        contracts: &selected_instructions::SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Result<(), StructuralRewriteError> {
        match self {
            Self::AcyclicCallInlining => {
                crate::selected_rewrites::call_inlining::inline_and_simplify(
                    functions,
                    environment,
                    |machine| {
                        contracts.function_abi(machine).is_some_and(|abi| {
                            abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some()
                        })
                    },
                )
            }
            Self::PackedVectorPromotion => {
                if !contracts.allows_opportunistic_vector_registers() {
                    return Ok(());
                }
                crate::selected_rewrites::vector_promotion::promote_and_simplify_with_contracts(
                    functions,
                    environment,
                    Some(contracts),
                )
            }
        }
    }
}

/// Whether a `SelectedLowering` optimization is one of these rewrites rather
/// than a pair rule.
pub(crate) fn is_structural(optimization: Optimization) -> bool {
    SELECTED_LOWERING_RULE_CATALOG
        .iter()
        .any(|entry| entry.optimization() == optimization && entry.payload().structural().is_some())
}

/// The structural rewrites a selection names, in catalog (execution) order.
pub(crate) fn selected_structural_rewrites(
    selections: &OptimizationSelections,
) -> Vec<StructuralRewrite> {
    let selected = selections.for_phase(OptimizationExecutionPhase::SelectedLowering);
    SELECTED_LOWERING_RULE_CATALOG
        .iter()
        .filter(|entry| selected.contains(entry.optimization()))
        .filter_map(|entry| entry.payload().structural())
        .collect()
}

/// Drop each intermediate plan as soon as the next rewrite completes.
pub(crate) fn run_structural_rewrites(
    program: &SelectedProgram,
    custody: StagedOptimizedCustodyCore,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &OptimizationSelections,
) -> Result<Option<Arc<SelectedInstructionPlan>>, StructuralRewriteError> {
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
    let mut current = Arc::clone(&program.plan);
    for rewrite in rewrites {
        current = Arc::new(execute(rewrite, &current, environment)?);
    }
    Ok(Some(current))
}

fn require_applicable(
    rewrites: &[StructuralRewrite],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    match rewrites
        .iter()
        .find(|rewrite| !rewrite.supports(environment))
    {
        Some(rewrite) => Err(StructuralRewriteError::UnsupportedTarget {
            optimization: rewrite.optimization(),
        }),
        None => Ok(()),
    }
}

fn execute(
    rewrite: StructuralRewrite,
    input: &SelectedInstructionPlan,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<SelectedInstructionPlan, StructuralRewriteError> {
    if input.target != environment.target() {
        return Err(StructuralRewriteError::custody_because(
            "the register environment names another target",
        ));
    }
    let mut functions: Vec<SelectedFunction> = input.functions.iter().cloned().collect();
    rewrite.apply(&mut functions, &input.contracts, environment)?;
    if !functions.is_sorted_by_key(|function| function.machine) {
        functions.sort_by_key(|function| function.machine);
    }
    let mut contracts = Arc::clone(&input.contracts);
    if !contracts.all_selected_value_ranges().is_empty() {
        let mut changed_machines = Vec::new();
        for function in &functions {
            if input.function(function.machine) != Some(function) {
                changed_machines.push(function.machine);
            }
        }
        if !changed_machines.is_empty() {
            changed_machines.sort_unstable();
            changed_machines.dedup();
            contracts = Arc::new(contracts.without_selected_value_ranges_for(&changed_machines));
        }
    }
    Ok(SelectedInstructionPlan {
        contracts,
        psi: input.psi,
        work_schedule: input.work_schedule,
        target: input.target,
        entry: input.entry,
        functions: functions.into(),
    })
}

/// Build one instruction from a target constraint row, which must describe
/// exactly the given registers.
pub(crate) fn instruction_from_row(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    row: &RegisterInstructionConstraint,
) -> Result<SelectedInstruction, StructuralRewriteError> {
    if row.operands.len() != registers.len() {
        return Err(StructuralRewriteError::MissingConstraint(row.key));
    }
    let mut instruction =
        selected_instruction_analyses::rewriting::instruction(id, kind, row, registers);
    instruction.provenance = provenance;
    Ok(instruction)
}

/// Why a selected structural rewrite could not run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructuralRewriteError {
    /// The target's register environment lacks a row the rewrite emits.
    MissingConstraint(RegisterConstraintKey),
    /// The selected program is not the shape the rewrite was given.
    MalformedInput(Option<&'static str>),
    /// The target supplies none of the forms this selected rewrite emits.
    UnsupportedTarget { optimization: Optimization },
}

impl StructuralRewriteError {
    pub(crate) fn custody() -> Self {
        Self::MalformedInput(None)
    }

    pub(crate) fn custody_because(reason: &'static str) -> Self {
        Self::MalformedInput(Some(reason))
    }
}

failed_display!(StructuralRewriteError, "selected structural rewrite failed");

#[cfg(test)]
pub(crate) mod checks;
