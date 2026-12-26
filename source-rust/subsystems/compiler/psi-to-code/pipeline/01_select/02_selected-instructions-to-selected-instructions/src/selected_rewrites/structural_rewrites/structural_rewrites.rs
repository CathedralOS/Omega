// We run the whole-program `SelectedLowering` rewrites a build selects, before liveness is
// staged and the pair-rule literal folds start: `SelectedAcyclicCallInlining`,
// `SelectedPackedVectorPromotion`, `GraphSearch`, `SelectedReductionReassociation`, and
// `SelectedPressureAwareScheduling`. The last two share a reduction certificate but make
// separate decisions. Every target lowers a program without these rules; a build that does
// not name them in `builder.optimizations` never runs them
// ([exact selection](../../../../../../../../wiki/spec/build/optimizations.md#exact-selection)).

// The catalog row (`SELECTED_LOWERING_RULE_CATALOG`) names each rewrite, so this
// coordinator reads the selected rows rather than maintaining its own name table.
// Promotion needs the target's 128-bit packed register forms (supplied by both x86-64 and
// AArch64), and a build selecting it for a target lacking those forms is refused by name
// before any rewrite runs.

// These rewrites do not need the pair-rule fixed point, which still refuses many program
// shapes, so selecting only them never starts it. The run records the program it ended
// with as the selected-lowering output in the program's `SelectedOptimizationRecord`; a
// pair-rule run that follows replaces it with its own and keeps this run as its source.

// Test-only repeatability and postcondition checks live in `checks.rs` and `tests.rs`.

use super::MachineContexts;
use crate::selected_rewrites::rewrites::SELECTED_LOWERING_RULE_CATALOG;
use optimization_core::{Optimization, OptimizationExecutionPhase, OptimizationSelections};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
#[cfg(test)]
use selected_instructions::SelectedProgram;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionPlan, SelectedInstructionProvenance, StagedOptimizedCustodyCore,
    VirtualRegisterId,
};
use std::sync::Arc;

/// One whole-program `SelectedLowering` rewrite. Its catalog row is the only
/// place that binds it to an optimization name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StructuralRewrite {
    ScalarCleanup,
    PackedVectorPromotion,
    GraphSearch(crate::aegraph::dp_extract::SearchPolicy),
    ReductionReassociation,
    LoopOptimization,
    PressureAwareScheduling,
}

impl StructuralRewrite {
    fn optimization(self) -> Optimization {
        SELECTED_LOWERING_RULE_CATALOG
            .iter()
            .find(|entry| match (entry.payload().structural(), self) {
                (Some(Self::GraphSearch(rule)), Self::GraphSearch(selected)) => {
                    (rule.exact && selected.exact)
                        || (rule.revisit && selected.revisit)
                        || (rule.extended && selected.extended)
                        || (rule.lookback && selected.lookback)
                }
                (row, rewrite) => row == Some(rewrite),
            })
            .map(|entry| entry.optimization())
            .expect("every structural rewrite has a catalog row")
    }

    /// Whether this target supplies every instruction form the rewrite emits.
    fn supports(self, environment: &ValidatedTargetRegisterEnvironment) -> bool {
        match self {
            Self::ScalarCleanup
            | Self::ReductionReassociation
            | Self::LoopOptimization
            | Self::PressureAwareScheduling => true,
            Self::GraphSearch(_) => matches!(
                environment.target().architecture,
                target::Architecture::X86_64 | target::Architecture::Aarch64
            ),
            Self::PackedVectorPromotion => {
                crate::selected_rewrites::vector_promotion::supports_target(environment)
            }
        }
    }

    fn apply(
        self,
        #[allow(clippy::ptr_arg)] functions: &mut Vec<SelectedFunction>,
        contracts: &selected_instructions::SelectedProgramContracts,
        _entry: semantic_vocabulary::MachineId,
        budget: optimization_core::OptimizationWorkBudget,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Result<
        (
            Vec<selected_instructions::InlinedCalleeRecord>,
            Vec<selected_instructions::SpecializedCalleeRecord>,
            Option<Vec<semantic_vocabulary::MachineId>>,
        ),
        StructuralRewriteError,
    > {
        let requires_assembly_sequence = |machine| {
            contracts.function_abi(machine).is_some_and(|abi| {
                abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some()
            })
        };
        match self {
            Self::ScalarCleanup => {
                // Addressing and scalar cleanup runs in `normalize_baseline_addressing`
                // before structural rewrites so `RetainedSelection::after_addressing`
                // records its output.
                Ok((Vec::new(), Vec::new(), Some(Vec::new())))
            }
            Self::GraphSearch(policy) => {
                let keys = environment.selected_keys();
                let class = environment
                    .constraint(keys.materialize_i64)
                    .and_then(|row| row.operands.first())
                    .ok_or(StructuralRewriteError::MissingConstraint(
                        keys.materialize_i64,
                    ))?
                    .class;
                use selected_instruction_analyses::FunctionMachineContext;
                let entries = FunctionMachineContext::entry_features(
                    functions,
                    Some(contracts),
                    &[target::X86TargetFeature::Avx512vl],
                );
                let mut model =
                    crate::aegraph::dp_extract::TargetCostModel::for_target(environment.target());
                model.search = policy.resolved();
                // Assembly edges observe intermediate register versions even when
                // the scalar result graph only consumes the final definition.
                let contexts = || {
                    (
                        MachineContexts::new(contracts, environment),
                        crate::aegraph::AeGraphBodyScratch::default(),
                    )
                };
                let optimize =
                    |(machines, aegraph_scratch): &mut (
                        MachineContexts<'_>,
                        crate::aegraph::AeGraphBodyScratch,
                    ),
                     (index, function): (usize, &mut SelectedFunction)| {
                        if requires_assembly_sequence(function.machine) {
                            return None;
                        }
                        let machine = machines.for_function(function, entries[index])?;
                        // Each preceding stage invalidates register ranges for changed bodies.
                        // The surviving intervals name this exact input until we rewrite it.
                        let ranges =
                            crate::aegraph::EntryRanges::for_machine(contracts, function.machine);
                        if aegraph_scratch.optimize_function(
                            function,
                            crate::aegraph::AeGraphTarget {
                                environment,
                                keys: &keys,
                                gpr64_class: class,
                                proved_value_ranges: ranges,
                                model: &model,
                                machine,
                            },
                        ) {
                            selected_instructions::compaction::prune_dead_metadata(function);
                            selected_instructions::compaction::renumber_function(function);
                            Some(function.machine)
                        } else {
                            None
                        }
                    };
                // Entry facts are frozen before any body changes. Indexed mutable slots
                // preserve the correspondence with entries and the publication order.
                let mut machines = contexts();
                let changed: Vec<semantic_vocabulary::MachineId> = functions
                    .iter_mut()
                    .enumerate()
                    .filter_map(|item| optimize(&mut machines, item))
                    .collect();
                Ok((Vec::new(), Vec::new(), Some(changed)))
            }
            Self::ReductionReassociation | Self::PressureAwareScheduling => {
                #[cfg(feature = "schedule-research")]
                if self == Self::PressureAwareScheduling
                    && environment.target().architecture == target::Architecture::X86_64
                    && let Some(trial) = crate::pressure_order::latency::trial()
                {
                    crate::pressure_order::latency::apply(functions, budget, trial);
                    return Ok((Vec::new(), Vec::new(), None));
                }
                let changed = crate::pressure_order::apply_with_capacity(
                    functions,
                    crate::pressure_order::Mode {
                        schedule: self == Self::PressureAwareScheduling,
                        reassociate: self == Self::ReductionReassociation,
                    },
                    budget,
                    |function| {
                        if requires_assembly_sequence(function.machine) {
                            return None;
                        }
                        crate::pressure_order::Capacity::new(function, contracts, environment)
                    },
                );
                Ok((Vec::new(), Vec::new(), Some(changed)))
            }
            Self::PackedVectorPromotion => {
                if !contracts.allows_opportunistic_vector_registers() {
                    return Ok((Vec::new(), Vec::new(), Some(Vec::new())));
                }
                let changed =
                    crate::selected_rewrites::vector_promotion::promote_and_simplify_functions(
                        functions,
                        environment,
                        crate::selected_rewrites::vector_promotion::PromoteAndSimplifyOptions {
                            contracts: Some(contracts),
                            ..Default::default()
                        },
                    )?;
                Ok((Vec::new(), Vec::new(), Some(changed)))
            }
            Self::LoopOptimization => {
                if !contracts.allows_opportunistic_vector_registers() {
                    return Ok((Vec::new(), Vec::new(), Some(Vec::new())));
                }
                let (_, changed) =
                    crate::selected_rewrites::loop_optimization::optimize_program_loops(
                        functions,
                        environment,
                        Some(contracts),
                    );
                Ok((Vec::new(), Vec::new(), Some(changed)))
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
    let mut rewrites = Vec::new();
    for rule in SELECTED_LOWERING_RULE_CATALOG
        .iter()
        .filter(|entry| selected.contains(entry.optimization()))
        .filter_map(|entry| entry.payload().structural())
    {
        // The graph rules control a single search on the same input. Never
        // rerun saturation just to change the placement or work limits.
        if let (
            Some(StructuralRewrite::GraphSearch(search)),
            StructuralRewrite::GraphSearch(additional),
        ) = (rewrites.last_mut(), rule)
        {
            search.exact |= additional.exact;
            search.revisit |= additional.revisit;
            search.extended |= additional.extended;
            search.lookback |= additional.lookback;
        } else {
            rewrites.push(rule);
        }
    }
    rewrites
}

/// Run selected structural rewrites in place when `plan` is uniquely owned,
/// avoiding redundant whole-plan clones and serial drops between passes.
pub(crate) fn run_structural_rewrites_in_place(
    plan: &mut Arc<SelectedInstructionPlan>,
    custody: StagedOptimizedCustodyCore,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &OptimizationSelections,
) -> Result<bool, StructuralRewriteError> {
    if custody.register_environment != environment.identity() {
        return Err(StructuralRewriteError::custody_because(
            "the register environment is not the one selection used",
        ));
    }
    let rewrites = selected_structural_rewrites(selections);
    let has_rewrites = !rewrites.is_empty();
    require_applicable(&rewrites, environment)?;
    if !has_rewrites {
        return super::vector_promotion::select_x86_forms(plan, environment);
    }
    if plan.target != environment.target() {
        return Err(StructuralRewriteError::custody_because(
            "the register environment names another target",
        ));
    }

    let entry = plan.entry;
    let uniquely_owned = Arc::strong_count(plan) == 1;
    let (plan_mut, mut functions) = if uniquely_owned {
        let plan_mut = Arc::make_mut(plan);
        let original_len = plan_mut.functions.len();
        let owned_entries = plan_mut.functions.take_owned_entries();
        debug_assert_eq!(owned_entries.len(), original_len);
        let functions: Vec<SelectedFunction> = owned_entries
            .into_iter()
            .map(Arc::unwrap_or_clone)
            .collect();
        (plan_mut, functions)
    } else {
        let cloned: Vec<SelectedFunction> = plan.functions.iter().cloned().collect();
        let plan_mut = Arc::make_mut(plan);
        (plan_mut, cloned)
    };
    let mut contracts = Arc::clone(&plan_mut.contracts);

    let has_packed_vector = rewrites.contains(&StructuralRewrite::PackedVectorPromotion);
    let merged_search_policy = has_packed_vector
        .then(|| {
            rewrites.iter().find_map(|rewrite| match *rewrite {
                StructuralRewrite::GraphSearch(policy) => Some(policy),
                StructuralRewrite::ScalarCleanup
                | StructuralRewrite::PackedVectorPromotion
                | StructuralRewrite::ReductionReassociation
                | StructuralRewrite::LoopOptimization
                | StructuralRewrite::PressureAwareScheduling => None,
            })
        })
        .flatten();
    for rewrite in rewrites {
        if rewrite == StructuralRewrite::ScalarCleanup
            && functions.iter().is_sorted_by_key(|body| body.machine)
        {
            continue;
        }
        if merged_search_policy.is_some() && matches!(rewrite, StructuralRewrite::GraphSearch(_)) {
            continue;
        }
        // Every production rewrite tracks its own mutated machines directly,
        // avoiding full-program `SelectedFunction::clone()` snapshots before
        // running. Only the optional `schedule-research` trial falls back to
        // snapshotting.
        let tracks_changed_machines = !cfg!(feature = "schedule-research")
            || !matches!(rewrite, StructuralRewrite::PressureAwareScheduling);
        let range_snapshots: Vec<(usize, semantic_vocabulary::MachineId, SelectedFunction)> =
            if tracks_changed_machines || contracts.all_selected_value_ranges().is_empty() {
                Vec::new()
            } else {
                functions
                    .iter()
                    .enumerate()
                    .filter(|(_, function)| {
                        contracts.selected_value_ranges(function.machine).is_some()
                    })
                    .map(|(position, function)| (position, function.machine, function.clone()))
                    .collect()
            };
        let (inlined_callees, specialized_clones, tracked_changed) = if rewrite
            == StructuralRewrite::PackedVectorPromotion
            && merged_search_policy.is_some()
        {
            let changed =
                crate::selected_rewrites::vector_promotion::promote_and_simplify_functions(
                    &mut functions,
                    environment,
                    crate::selected_rewrites::vector_promotion::PromoteAndSimplifyOptions {
                        contracts: Some(&contracts),
                        search_policy: merged_search_policy,
                    },
                )?;
            (Vec::new(), Vec::new(), Some(changed))
        } else {
            rewrite.apply(
                &mut functions,
                &contracts,
                entry,
                custody.budget_per_pass,
                environment,
            )?
        };
        if !functions.is_sorted_by_key(|function| function.machine) {
            functions.sort_by_key(|function| function.machine);
        }
        if let Some(mut changed) = tracked_changed {
            if !changed.is_empty() && !contracts.all_selected_value_ranges().is_empty() {
                changed.sort_unstable();
                changed.dedup();
                contracts = Arc::new(contracts.without_selected_value_ranges_for(&changed));
            }
        } else if !range_snapshots.is_empty() {
            let check_snapshot = |(position, machine, before): &(
                usize,
                semantic_vocabulary::MachineId,
                SelectedFunction,
            )| {
                let after = functions
                    .get(*position)
                    .filter(|after| after.machine == *machine)
                    .or_else(|| {
                        functions
                            .binary_search_by_key(machine, |body| body.machine)
                            .ok()
                            .map(|index| &functions[index])
                    });
                (after != Some(before)).then_some(*machine)
            };
            let mut changed: Vec<semantic_vocabulary::MachineId> =
                range_snapshots.iter().filter_map(check_snapshot).collect();
            if !changed.is_empty() {
                changed.sort_unstable();
                contracts = Arc::new(contracts.without_selected_value_ranges_for(&changed));
            }
            drop(range_snapshots);
        }
        if !inlined_callees.is_empty() {
            contracts = Arc::new(contracts.with_inlined_callees(inlined_callees));
        }
        if !specialized_clones.is_empty() {
            contracts = Arc::new(
                contracts
                    .with_specialized_clones(specialized_clones)
                    .map_err(StructuralRewriteError::custody_because)?,
            );
        }
    }
    // Choose feature-specific forms only after inlining and CFG rewrites have
    // finished, before liveness and allocation see the final operands.
    let specialized = super::vector_promotion::select_x86_forms_in_place(
        &mut functions,
        &mut contracts,
        environment,
    )?;
    plan_mut.contracts = contracts;
    plan_mut.functions = functions.into();
    Ok(has_rewrites || specialized)
}

#[cfg(test)]
/// Drop each intermediate plan as soon as the next rewrite completes.
pub(crate) fn run_structural_rewrites(
    program: &SelectedProgram,
    custody: StagedOptimizedCustodyCore,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &OptimizationSelections,
) -> Result<Option<Arc<SelectedInstructionPlan>>, StructuralRewriteError> {
    let mut current = Arc::clone(&program.plan);
    let changed = run_structural_rewrites_in_place(&mut current, custody, environment, selections)?;
    Ok(changed.then_some(current))
}

fn require_applicable(
    rewrites: &[StructuralRewrite],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    if let Some(rewrite) = rewrites
        .iter()
        .find(|rewrite| !rewrite.supports(environment))
    {
        return Err(StructuralRewriteError::UnsupportedTarget {
            optimization: rewrite.optimization(),
        });
    }
    Ok(())
}

#[cfg(test)]
struct RewrittenBodies {
    functions: Vec<SelectedFunction>,
    inlined_callees: Vec<selected_instructions::InlinedCalleeRecord>,
    specialized_clones: Vec<selected_instructions::SpecializedCalleeRecord>,
}

#[cfg(test)]
impl RewrittenBodies {
    fn publish(
        self,
        input: &SelectedInstructionPlan,
    ) -> Result<SelectedInstructionPlan, StructuralRewriteError> {
        crate::rewritten_plan_with_call_rewrites(
            input,
            self.functions,
            self.inlined_callees,
            self.specialized_clones,
        )
    }
}

#[cfg(test)]
fn execute(
    rewrite: StructuralRewrite,
    input: &SelectedInstructionPlan,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<SelectedInstructionPlan, StructuralRewriteError> {
    if rewrite == StructuralRewrite::ScalarCleanup
        && input.target == environment.target()
        && input.functions.iter().is_sorted_by_key(|body| body.machine)
    {
        return Ok(input.clone());
    }
    rewrite_bodies(rewrite, input, environment, budget)?.publish(input)
}

#[cfg(test)]
fn rewrite_bodies(
    rewrite: StructuralRewrite,
    input: &SelectedInstructionPlan,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<RewrittenBodies, StructuralRewriteError> {
    if input.target != environment.target() {
        return Err(StructuralRewriteError::custody_because(
            "the register environment names another target",
        ));
    }
    let mut functions: Vec<SelectedFunction> = input.functions.iter().cloned().collect();
    let (inlined_callees, specialized_clones, _) = rewrite.apply(
        &mut functions,
        &input.contracts,
        input.entry,
        budget,
        environment,
    )?;
    if !functions.is_sorted_by_key(|function| function.machine) {
        functions.sort_by_key(|function| function.machine);
    }
    Ok(RewrittenBodies {
        functions,
        inlined_callees,
        specialized_clones,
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

// The same closed-world census used for entry normalization includes callbacks,
// installations, native addresses and independent roots. Absent facts keep
// every body. Descriptors can publish a code address even without an invocation.

#[cfg(test)]
fn internal_body(
    contracts: &selected_instructions::SelectedProgramContracts,
    entry: semantic_vocabulary::MachineId,
    machine: semantic_vocabulary::MachineId,
) -> bool {
    machine != entry
        && !contracts.requires_entry_integer_normalization(machine)
        // Even an intrinsic lowered to plain instructions needs its original
        // function and site provenance when projecting native boundary evidence.
        && !contracts.publication().owns_boundary(machine)
        && contracts.function_abi(machine).is_some_and(|abi| {
            abi.assembly_return.is_none() && abi.assembly_hardware_entry.is_none()
        })
        && !contracts
            .publication()
            .code_catalogs()
            .callables()
            .descriptors
            .iter()
            .any(|descriptor| descriptor.machine == machine)
}
