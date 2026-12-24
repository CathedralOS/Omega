// We construct the `PostAllocationMachinePlan` from validated register homes and
// machine effects, resolving each instruction's physical operands and selecting
// its unique baseline machine alternative. Each function's effects are derived,
// read by its baseline rows and by the selected declared-form rules, and
// released before the worker takes another function.

use std::sync::Arc;

use super::OptimizedPostAllocationMachinePipelineError;
use super::optimization::{
    DeclaredFormRules, FunctionRuleRun, PostAllocationMachineOptimizationRun,
};
use optimization_core::OptimizationWorkBudget;
use post_allocation_machine::{
    MachineAlternativeChoiceRule, PhysicalAddressOperation as Address, PhysicalOperandFootprint,
    PostAllocationMachineBlock, PostAllocationMachineFunction, PostAllocationMachineInstruction,
    PostAllocationMachinePlan,
};
use register_homes::{
    AllocatedProgramFacts, FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome,
};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterClassId, RegisterOperandAccess, RegisterUnitId,
    RegisterUnitList, RegisterWriteSemantics, TargetRegisterEnvironmentIdentity,
    ValidatedPhysicalRegisterModel,
};
use selected_instruction_analyses::{MachineEffectDerivation, MachineEffectStageError};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, SelectedBlock, SelectedInstruction,
    SelectedInstructionPlan, VirtualRegisterId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPostAllocationMachinePlan {
    plan: Arc<PostAllocationMachinePlan>,
}

impl ValidatedPostAllocationMachinePlan {
    pub fn plan(&self) -> &PostAllocationMachinePlan {
        &self.plan
    }

    pub fn shared_plan(&self) -> Arc<PostAllocationMachinePlan> {
        Arc::clone(&self.plan)
    }

    pub(crate) fn new(plan: PostAllocationMachinePlan) -> Self {
        Self {
            plan: Arc::new(plan),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PostAllocationMachineError {
    MachineEffects(MachineEffectStageError),
    TargetMismatch,
    SelectedRootMismatch,
    RangeRootMismatch,
    HomeRootMismatch,
    RegisterEnvironmentMismatch,
    PhysicalRegisterModelMismatch,
    RegisterConstraintCatalogMismatch,
    PostAllocationManifestMismatch,
    PreservationRootMismatch,
    OptimizationUnitMismatch,
    WorkScheduleMismatch,
    FunctionMismatch {
        function: usize,
    },
    BlockMismatch {
        function: usize,
        block: usize,
    },
    InstructionMismatch {
        function: usize,
        instruction: u32,
    },
    MissingHome {
        function: usize,
        register: u32,
    },
    UnknownView {
        function: usize,
        register: u32,
        view: u16,
    },
    HomeClassMismatch {
        function: usize,
        register: u32,
    },
    MissingApplicabilityOperand {
        instruction: u32,
        operand: u16,
    },
    NoApplicableAlternative {
        instruction: u32,
    },
    AmbiguousApplicableAlternatives {
        instruction: u32,
    },
}

stage_error_display!(
    PostAllocationMachineError,
    "invalid post-allocation machine sidecar"
);

pub(crate) struct PlanSources<'a> {
    pub(crate) allocation: AllocatedProgramFacts<'a>,
    pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
    pub(crate) physical: &'a ValidatedPhysicalRegisterModel,
    pub(crate) constraints: &'a PreparedRegisterConstraintCatalog,
    pub(crate) effects: &'a MachineEffectDerivation<'a>,
}

pub(crate) fn compute_post_allocation_machine_plan(
    sources: &PlanSources<'_>,
    rules: &DeclaredFormRules,
    budget: OptimizationWorkBudget,
) -> Result<
    (
        PostAllocationMachinePlan,
        PostAllocationMachineOptimizationRun,
    ),
    OptimizedPostAllocationMachinePipelineError,
> {
    validate_roots(sources).map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
    let allocation = sources.allocation;
    let selected_plan = allocation.selected.plan;
    let lowered = lower_functions(
        selected_plan,
        sources.effects,
        allocation.homes,
        sources.physical,
        rules,
    )?;
    let mut functions = Vec::with_capacity(lowered.len());
    let mut runs = Vec::with_capacity(lowered.len());
    for (function, run) in lowered {
        functions.push(function);
        runs.push(run);
    }
    let optimization = rules
        .finish(&functions, runs, budget)
        .map_err(OptimizedPostAllocationMachinePipelineError::Optimization)?;
    // `validate_roots` proved the effects roots name this selected program.
    let plan = PostAllocationMachinePlan {
        selected: Arc::clone(&allocation.effects.selected),
        homes: register_homes::RegisterHomePlanHandle::of(allocation.homes),
        post_allocation_manifest: Arc::clone(allocation.publication.record()),
        target: selected_plan.target,
        register_environment: sources.register_environment,
        physical_register_model: sources.physical.identity(),
        register_constraints: allocation.effects.register_constraints,
        machine_effect_catalog: allocation.effects.machine_effect_catalog,
        choice_rule: MachineAlternativeChoiceRule::UniqueApplicableInCatalogOrderV1,
        functions,
    };
    Ok((plan, optimization))
}

fn validate_roots(sources: &PlanSources<'_>) -> Result<(), PostAllocationMachineError> {
    let PlanSources {
        allocation,
        register_environment,
        physical,
        constraints,
        effects: _, // Every lowered row checks its effects against the selected instruction.
    } = *sources;
    let AllocatedProgramFacts {
        selected,
        effects,
        ranges,
        legality,
        homes,
        ..
    } = allocation;
    let manifest = allocation.publication.record();
    let same_arc = |a: &Arc<SelectedInstructionPlan>, b: &SelectedInstructionPlan| {
        std::ptr::eq(Arc::as_ptr(a), b) || **a == *b
    };
    if !same_arc(&effects.selected, selected.plan) || !same_arc(&ranges.selected, selected.plan) {
        return Err(PostAllocationMachineError::SelectedRootMismatch);
    }
    if effects.optimization_unit != selected.optimization_unit
        || ranges.optimization_unit != selected.optimization_unit
    {
        return Err(PostAllocationMachineError::OptimizationUnitMismatch);
    }
    if effects.work_schedule != selected.work_schedule
        || ranges.work_schedule != selected.work_schedule
    {
        return Err(PostAllocationMachineError::WorkScheduleMismatch);
    }
    // Each analysis names the program it describes; the live ranges were
    // checked against the selected program above.
    if !same_arc(&legality.selected, selected.plan) {
        return Err(PostAllocationMachineError::RangeRootMismatch);
    }
    if !same_arc(&homes.selected, selected.plan) {
        return Err(PostAllocationMachineError::HomeRootMismatch);
    }
    if effects.register_environment != register_environment
        || legality.register_environment != register_environment
        || homes.register_environment != register_environment
    {
        return Err(PostAllocationMachineError::RegisterEnvironmentMismatch);
    }
    if manifest.target != selected.plan.target
        || !manifest.selected.names(selected.plan)
        || !manifest.homes.names(homes)
        || manifest.register_environment != register_environment
    {
        return Err(PostAllocationMachineError::PostAllocationManifestMismatch);
    }
    let preservation = allocation.preservation;
    if !preservation.selected.names(selected.plan)
        || !preservation.homes.names(homes)
        || (!Arc::ptr_eq(&preservation.post_allocation_manifest, manifest)
            && *preservation.post_allocation_manifest != **manifest)
        || preservation.register_environment != register_environment
        || preservation.physical_register_model != physical.identity()
        || preservation.target != selected.plan.target
        || preservation.budget != allocation.publication.budget()
    {
        return Err(PostAllocationMachineError::PreservationRootMismatch);
    }
    if effects.target != selected.plan.target {
        return Err(PostAllocationMachineError::TargetMismatch);
    }
    if physical.model().architecture != selected.plan.target.architecture {
        return Err(PostAllocationMachineError::PhysicalRegisterModelMismatch);
    }
    if constraints.physical_identity() != physical.identity()
        || constraints.identity() != effects.register_constraints
    {
        return Err(PostAllocationMachineError::RegisterConstraintCatalogMismatch);
    }
    Ok(())
}

/// Reusable O(1) epoch-stamped lookup table mapping `VirtualRegisterId` to the
/// first matching assignment index across all functions in `lower_functions`.
#[derive(Default)]
struct HomeLookupScratch {
    slots: Vec<(u32, u32)>, // (epoch, assignment_index)
    epoch: u32,
}

impl HomeLookupScratch {
    fn prepare<'homes>(
        &mut self,
        homes: &'homes FunctionRegisterHomes,
    ) -> PreparedHomes<'homes, '_> {
        let sorted_storage;
        let (assignments, max_id) = if homes
            .assignments
            .is_sorted_by_key(|home| home.virtual_register)
        {
            let max_id = homes
                .assignments
                .last()
                .map_or(0, |home| home.virtual_register.0 as usize);
            (PreparedAssignments::Borrowed(&homes.assignments), max_id)
        } else {
            let mut sorted = homes.assignments.iter().collect::<Vec<_>>();
            sorted.sort_by_key(|home| home.virtual_register);
            let max_id = sorted
                .last()
                .map_or(0, |home| home.virtual_register.0 as usize);
            sorted_storage = sorted;
            (PreparedAssignments::Sorted(sorted_storage), max_id)
        };
        let len = homes.assignments.len();
        let dense_limit = len.saturating_mul(4).saturating_add(256);
        let dense_slots = if len > 0 && max_id <= dense_limit {
            if self.epoch == u32::MAX {
                self.slots.fill((0, 0));
                self.epoch = 1;
            } else {
                self.epoch += 1;
            }
            let epoch = self.epoch;
            if self.slots.len() <= max_id {
                self.slots.resize(max_id + 1, (0, 0));
            }
            match &assignments {
                PreparedAssignments::Borrowed(slice) => {
                    for (idx, home) in slice.iter().enumerate() {
                        let slot = &mut self.slots[home.virtual_register.0 as usize];
                        if slot.0 != epoch {
                            *slot = (epoch, idx as u32);
                        }
                    }
                }
                PreparedAssignments::Sorted(vec) => {
                    for (idx, home) in vec.iter().enumerate() {
                        let slot = &mut self.slots[home.virtual_register.0 as usize];
                        if slot.0 != epoch {
                            *slot = (epoch, idx as u32);
                        }
                    }
                }
            }
            Some((self.slots.as_slice(), epoch))
        } else {
            None
        };
        PreparedHomes {
            assignments,
            dense_slots,
        }
    }
}

enum PreparedAssignments<'homes> {
    Borrowed(&'homes [VirtualRegisterHome]), // Already sorted by `virtual_register`.
    Sorted(Vec<&'homes VirtualRegisterHome>), // Stable-sorted index when upstream order wasn't monotonic.
}

// Stable-sorted view over a function's home assignments paired with an optional
// epoch-stamped O(1) dense index so lookups avoid `partition_point` on sparse gaps.
struct PreparedHomes<'homes, 'scratch> {
    assignments: PreparedAssignments<'homes>,
    dense_slots: Option<(&'scratch [(u32, u32)], u32)>,
}

impl<'homes, 'scratch> PreparedHomes<'homes, 'scratch> {
    #[cfg(test)]
    fn borrowed_slice(assignments: &'homes [VirtualRegisterHome]) -> Self {
        Self {
            assignments: PreparedAssignments::Borrowed(assignments),
            dense_slots: None,
        }
    }

    #[inline]
    fn get(&self, register: VirtualRegisterId) -> Option<&'homes VirtualRegisterHome> {
        let dense = register.0 as usize;
        if let Some((slots, epoch)) = self.dense_slots {
            let &(slot_epoch, idx) = slots.get(dense)?;
            if slot_epoch != epoch {
                return None;
            }
            let idx = idx as usize;
            return match &self.assignments {
                PreparedAssignments::Borrowed(slice) => slice.get(idx),
                PreparedAssignments::Sorted(vec) => vec.get(idx).copied(),
            };
        }
        match &self.assignments {
            PreparedAssignments::Borrowed(assignments) => {
                let index = assignments.partition_point(|home| home.virtual_register < register);
                assignments
                    .get(index)
                    .filter(|home| home.virtual_register == register)
            }
            PreparedAssignments::Sorted(assignments) => {
                let index = assignments.partition_point(|home| home.virtual_register < register);
                assignments
                    .get(index)
                    .copied()
                    .filter(|home| home.virtual_register == register)
            }
        }
    }
}

#[derive(Clone)]
struct ViewInfo {
    present: bool,
    class: RegisterClassId,
    write_semantics: Option<RegisterWriteSemantics>,
    read_units: RegisterUnitList,
    write_units: RegisterUnitList,
}

fn merge_two_sorted_units(left: &[RegisterUnitId], right: &[RegisterUnitId]) -> RegisterUnitList {
    if left.is_empty() {
        return RegisterUnitList::from_slice(right);
    }
    if right.is_empty() {
        return RegisterUnitList::from_slice(left);
    }
    if left.len() == 1 && right.len() == 1 {
        let a = left[0];
        let b = right[0];
        return if a == b {
            RegisterUnitList::from_slice(&[a])
        } else if a < b {
            RegisterUnitList::from_slice(&[a, b])
        } else {
            RegisterUnitList::from_slice(&[b, a])
        };
    }
    RegisterUnitList::from_sorted_dedup(left.iter().copied().chain(right.iter().copied()))
}

fn lower_functions(
    selected: &SelectedInstructionPlan,
    effects: &MachineEffectDerivation<'_>,
    homes: &RegisterHomePlan,
    physical: &ValidatedPhysicalRegisterModel,
    rules: &DeclaredFormRules,
) -> Result<
    Vec<(PostAllocationMachineFunction, FunctionRuleRun)>,
    OptimizedPostAllocationMachinePipelineError,
> {
    let max_view_id = physical
        .model()
        .views
        .iter()
        .map(|view| usize::from(view.id.0))
        .max()
        .unwrap_or(0);
    let mut view_info = vec![
        ViewInfo {
            present: false,
            class: RegisterClassId(0),
            write_semantics: None,
            read_units: RegisterUnitList::new(),
            write_units: RegisterUnitList::new(),
        };
        max_view_id + 1
    ];
    for view in &physical.model().views {
        view_info[usize::from(view.id.0)] = ViewInfo {
            present: true,
            class: view.class,
            write_semantics: Some(view.write_semantics),
            read_units: RegisterUnitList::from_slice(&view.units),
            write_units: RegisterUnitList::from_slice(&view.write_units),
        };
    }
    let mut candidates: Vec<(usize, usize, Arc<[Arc<MachineAlternative>]>)> = Vec::new();
    let mut home_lookup = HomeLookupScratch::default();
    let lower_one = |function_index: usize,
                     candidates: &mut Vec<(usize, usize, Arc<[Arc<MachineAlternative>]>)>,
                     home_lookup: &mut HomeLookupScratch| {
        candidates.clear();
        let function = &selected.functions[function_index];
        let home_function = homes
            .functions
            .get(function_index)
            .filter(|home| home.machine == function.machine)
            .or_else(|| homes.function(function.machine))
            .ok_or(PostAllocationMachineError::FunctionMismatch {
                function: function_index,
            })
            .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
        let prepared_effects = effects
            .prepare_function(function_index)
            .map_err(MachineEffectStageError::Analysis)
            .map_err(PostAllocationMachineError::MachineEffects)
            .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
        let prepared_homes = home_lookup.prepare(home_function);
        let mut blocks = Vec::with_capacity(function.blocks.len());
        for (block_index, block) in function.blocks.iter().enumerate() {
            let mut instructions = Vec::with_capacity(block.instructions.len() + 1);
            for (inst_index, sel_inst) in selected_instructions(block).enumerate() {
                let record_candidate = rules.admits(sel_inst.kind);
                let built = prepared_effects
                    .for_instruction(sel_inst, |alternatives| {
                        let built = build_instruction(
                            function_index,
                            sel_inst,
                            alternatives,
                            &prepared_homes,
                            physical,
                            &view_info,
                        );
                        if record_candidate && built.is_ok() {
                            candidates.push((block_index, inst_index, Arc::from(alternatives)));
                        }
                        built
                    })
                    .map_err(MachineEffectStageError::Analysis)
                    .map_err(PostAllocationMachineError::MachineEffects)
                    .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?
                    .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
                instructions.push(built);
            }
            blocks.push(PostAllocationMachineBlock {
                block: block.id,
                instructions,
            });
        }
        let mut lowered_function = PostAllocationMachineFunction {
            machine: function.machine,
            outgoing_arguments: function.outgoing_arguments.clone(),
            local_storage_slots: function.local_storage_slots.clone(),
            blocks,
        };
        let run = rules
            .run_with_candidates(
                function_index,
                &selected.functions[function_index],
                &mut lowered_function,
                candidates,
            )
            .map_err(OptimizedPostAllocationMachinePipelineError::Optimization)?;
        Ok((lowered_function, run))
    };
    (0..selected.functions.len())
        .map(|function_index| lower_one(function_index, &mut candidates, &mut home_lookup))
        .collect()
}

fn selected_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    block.instructions.iter().chain(std::iter::once(terminator))
}

fn build_instruction(
    function_index: usize,
    selected: &SelectedInstruction,
    alternatives: &[Arc<MachineAlternative>],
    homes: &PreparedHomes<'_, '_>,
    physical: &ValidatedPhysicalRegisterModel,
    view_info: &[ViewInfo],
) -> Result<PostAllocationMachineInstruction, PostAllocationMachineError> {
    let mismatch = PostAllocationMachineError::InstructionMismatch {
        function: function_index,
        instruction: selected.id.0,
    };
    let address = Address::resolve(selected.kind).map_err(|_| mismatch)?;
    let mut operands = Vec::with_capacity(selected.operands.len());
    let mut read_op_count = 0usize;
    let mut first_read_op = 0usize;
    let mut second_read_op = 0usize;
    let mut write_op_count = 0usize;
    let mut first_write_op = 0usize;
    let mut second_write_op = 0usize;
    for (op_idx, operand) in selected.operands.iter().enumerate() {
        let home =
            homes
                .get(operand.virtual_register)
                .ok_or(PostAllocationMachineError::MissingHome {
                    function: function_index,
                    register: operand.virtual_register.0,
                })?;
        let info = view_info
            .get(usize::from(home.view.0))
            .filter(|info| info.present)
            .ok_or(PostAllocationMachineError::UnknownView {
                function: function_index,
                register: operand.virtual_register.0,
                view: home.view.0,
            })?;
        if home.class != operand.class || info.class != operand.class {
            return Err(PostAllocationMachineError::HomeClassMismatch {
                function: function_index,
                register: operand.virtual_register.0,
            });
        }
        if operand.fixed_view.is_some_and(|fixed| fixed != home.view) {
            return Err(PostAllocationMachineError::HomeClassMismatch {
                function: function_index,
                register: operand.virtual_register.0,
            });
        }
        let reads = reads(operand.access);
        let writes = writes(operand.access);
        if reads && !info.read_units.as_slice().is_empty() {
            if read_op_count == 0 {
                first_read_op = op_idx;
            } else if read_op_count == 1 {
                second_read_op = op_idx;
            }
            read_op_count += 1;
        }
        if writes && !info.write_units.as_slice().is_empty() {
            if write_op_count == 0 {
                first_write_op = op_idx;
            } else if write_op_count == 1 {
                second_write_op = op_idx;
            }
            write_op_count += 1;
        }
        operands.push(PhysicalOperandFootprint {
            operand: operand.operand,
            virtual_register: operand.virtual_register,
            class: operand.class,
            view: home.view,
            access: operand.access,
            storage_units: info.read_units.clone(),
            read_units: if reads {
                info.read_units.clone()
            } else {
                RegisterUnitList::new()
            },
            write_units: if writes {
                info.write_units.clone()
            } else {
                RegisterUnitList::new()
            },
            write_semantics: if writes { info.write_semantics } else { None },
        });
    }
    let alternative = choose_alternative(selected.id.0, &operands, alternatives, physical)?;
    let implicit_uses_slice = selected.implicit_uses.as_slice();
    let implicit_defs_slice = selected.implicit_defs.as_slice();
    let clobbers_slice = selected.clobbers.as_slice();
    let implicit_unit_uses = if implicit_uses_slice.is_empty() {
        RegisterUnitList::new()
    } else {
        RegisterUnitList::from_slice(implicit_uses_slice)
    };
    let implicit_unit_defs = if implicit_defs_slice.is_empty() {
        RegisterUnitList::new()
    } else {
        RegisterUnitList::from_slice(implicit_defs_slice)
    };
    let implicit_unit_clobbers = if clobbers_slice.is_empty() {
        RegisterUnitList::new()
    } else {
        RegisterUnitList::from_slice(clobbers_slice)
    };
    let unit_uses = if read_op_count == 0 {
        implicit_unit_uses.clone()
    } else if read_op_count == 1 && implicit_uses_slice.is_empty() {
        operands[first_read_op].read_units.clone()
    } else if read_op_count == 2 && implicit_uses_slice.is_empty() {
        merge_two_sorted_units(
            operands[first_read_op].read_units.as_slice(),
            operands[second_read_op].read_units.as_slice(),
        )
    } else if read_op_count == 1 {
        merge_two_sorted_units(
            implicit_uses_slice,
            operands[first_read_op].read_units.as_slice(),
        )
    } else {
        RegisterUnitList::from_sorted_dedup(
            implicit_uses_slice
                .iter()
                .copied()
                .chain(operands.iter().flat_map(|op| op.read_units.iter().copied())),
        )
    };
    let unit_defs = if write_op_count == 0 {
        implicit_unit_defs.clone()
    } else if write_op_count == 1 && implicit_defs_slice.is_empty() {
        operands[first_write_op].write_units.clone()
    } else if write_op_count == 2 && implicit_defs_slice.is_empty() {
        merge_two_sorted_units(
            operands[first_write_op].write_units.as_slice(),
            operands[second_write_op].write_units.as_slice(),
        )
    } else if write_op_count == 1 {
        merge_two_sorted_units(
            implicit_defs_slice,
            operands[first_write_op].write_units.as_slice(),
        )
    } else {
        RegisterUnitList::from_sorted_dedup(
            implicit_defs_slice.iter().copied().chain(
                operands
                    .iter()
                    .flat_map(|op| op.write_units.iter().copied()),
            ),
        )
    };
    let unit_clobbers = implicit_unit_clobbers.clone();
    Ok(PostAllocationMachineInstruction {
        instruction: selected.id,
        alternative,
        operands: operands.into_boxed_slice(),
        address: address.map(Box::new),
        implicit_unit_uses,
        implicit_unit_defs,
        implicit_unit_clobbers,
        unit_uses,
        unit_defs,
        unit_clobbers,
    })
}

const fn reads(access: RegisterOperandAccess) -> bool {
    matches!(
        access,
        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
    )
}

const fn writes(access: RegisterOperandAccess) -> bool {
    matches!(
        access,
        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
    )
}

fn choose_alternative(
    instruction: u32,
    operands: &[PhysicalOperandFootprint],
    alternatives: &[Arc<MachineAlternative>],
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Arc<MachineAlternative>, PostAllocationMachineError> {
    if alternatives.len() == 1
        && matches!(
            alternatives[0].applicability,
            MachineAlternativeApplicability::Always
        )
    {
        return Ok(Arc::clone(&alternatives[0]));
    }
    // Every alternative is evaluated so a later applicability error still wins
    // over ambiguity; only the single applicable Arc handle is cloned.
    let mut chosen = None;
    let mut ambiguous = false;
    for alternative in alternatives {
        if is_applicable(instruction, operands, alternative.applicability, physical)? {
            ambiguous |= chosen.replace(alternative).is_some();
        }
    }
    match chosen {
        _ if ambiguous => {
            Err(PostAllocationMachineError::AmbiguousApplicableAlternatives { instruction })
        }
        Some(alternative) => Ok(Arc::clone(alternative)),
        None => Err(PostAllocationMachineError::NoApplicableAlternative { instruction }),
    }
}

fn is_applicable(
    instruction: u32,
    operands: &[PhysicalOperandFootprint],
    applicability: MachineAlternativeApplicability,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<bool, PostAllocationMachineError> {
    let view = |operand| {
        operands
            .get(usize::from(operand))
            .filter(|candidate| candidate.operand == operand)
            .or_else(|| {
                operands
                    .iter()
                    .find(|candidate| candidate.operand == operand)
            })
            .map(|operand| operand.view)
            .ok_or(PostAllocationMachineError::MissingApplicabilityOperand {
                instruction,
                operand,
            })
    };
    let aliases = |left, right| physical.model().aliases(left, right);
    Ok(match applicability {
        MachineAlternativeApplicability::Always => true,
        MachineAlternativeApplicability::ResultAliasesOperand { result, operand } => {
            aliases(view(result)?, view(operand)?)
        }
        MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
            result,
            aliased_operand,
            distinct_operand,
        } => {
            let result = view(result)?;
            aliases(result, view(aliased_operand)?) && !aliases(result, view(distinct_operand)?)
        }
        MachineAlternativeApplicability::ResultAliasesOperands {
            result,
            left,
            right,
        } => {
            let result = view(result)?;
            aliases(result, view(left)?) && aliases(result, view(right)?)
        }
        MachineAlternativeApplicability::ResultDistinctFromOperands {
            result,
            left,
            right,
        } => {
            let result = view(result)?;
            !aliases(result, view(left)?) && !aliases(result, view(right)?)
        }
        MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
            left,
            right,
            excluded_view,
        } => !aliases(view(left)?, excluded_view) || !aliases(view(right)?, excluded_view),
        // Reserved for `post_allocation::optimization`; never chosen as a baseline form.
        MachineAlternativeApplicability::OptimizationSelected { .. } => false,
    })
}

#[cfg(test)]
mod tests {
    use post_allocation_machine::PhysicalOperandFootprint;
    use register_model::{
        RegisterClassId, RegisterOperandAccess, RegisterUnitList, RegisterViewId,
        ValidatedPhysicalRegisterModel,
    };
    use selected_instructions::{
        MachineAlternative, MachineAlternativeApplicability, MachineAlternativeFamily,
        MachineAlternativeKey, MachineLatencyKnowledge, MachineSizeKnowledge, VirtualRegisterId,
    };
    use std::sync::Arc;

    use super::choose_alternative;

    fn physical() -> &'static ValidatedPhysicalRegisterModel {
        target_x86_64::validated_x86_64_physical_register_model()
    }

    fn view(physical: &ValidatedPhysicalRegisterModel, name: &str) -> RegisterViewId {
        physical.model().view_named(name).unwrap().id
    }

    fn operand(number: u16, view: RegisterViewId) -> PhysicalOperandFootprint {
        PhysicalOperandFootprint {
            operand: number,
            virtual_register: VirtualRegisterId(u32::from(number)),
            class: RegisterClassId(0),
            view,
            access: if number == 2 {
                RegisterOperandAccess::Def
            } else {
                RegisterOperandAccess::Use
            },
            storage_units: RegisterUnitList::new(),
            read_units: RegisterUnitList::new(),
            write_units: RegisterUnitList::new(),
            write_semantics: None,
        }
    }

    fn alternative(
        variant: u32,
        applicability: MachineAlternativeApplicability,
    ) -> Arc<MachineAlternative> {
        Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::ExactSubtractI64,
                variant,
            },
            applicability,
            size: MachineSizeKnowledge::ExactBytes(3),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: selected_instructions::MachineEncodedEffects::fallthrough_v1(
                vec![0, 1],
                vec![2],
            ),
        })
    }

    #[test]
    fn malformed_indexed_address_cannot_become_an_addressless_instruction() {
        use register_model::{RegisterConstraintFamily, RegisterConstraintKey};
        use selected_instructions::{
            MachineBarrier, MachineCallEffect, MachineCleanupEffect, MachineMemoryEffect,
            MachineTrapBehavior, SelectedInstructionId, SelectedInstructionKind,
        };

        let selected = super::SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 3,
                signed: false,
            },
            constraint: RegisterConstraintKey {
                family: RegisterConstraintFamily::Instruction,
                variant: 0,
            },
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: Default::default(),
        };
        let effects = selected_instructions::InstructionMachineEffects {
            instruction: selected.id,
            kind: selected.kind,
            constraint: selected.constraint,
            unit_uses: RegisterUnitList::new(),
            unit_defs: RegisterUnitList::new(),
            unit_clobbers: RegisterUnitList::new(),
            memory: MachineMemoryEffect::NoneV1,
            trap: MachineTrapBehavior::NeverV1,
            barrier: MachineBarrier::None,
            call: MachineCallEffect::NoneV1,
            cleanup: MachineCleanupEffect::NoneV1,
            provenance: selected.provenance.clone(),
            alternatives: Arc::from([alternative(0, MachineAlternativeApplicability::Always)]),
        };
        assert!(matches!(
            super::build_instruction(
                3,
                &selected,
                &effects.alternatives,
                &super::PreparedHomes::borrowed_slice(&[]),
                physical(),
                &[],
            ),
            Err(super::PostAllocationMachineError::InstructionMismatch {
                function: 3,
                instruction: 7
            })
        ));
    }

    fn subtract_alternatives() -> Vec<Arc<MachineAlternative>> {
        vec![
            alternative(
                0,
                MachineAlternativeApplicability::ResultAliasesOperands {
                    result: 2,
                    left: 0,
                    right: 1,
                },
            ),
            alternative(
                1,
                MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                    result: 2,
                    aliased_operand: 0,
                    distinct_operand: 1,
                },
            ),
            alternative(
                2,
                MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                    result: 2,
                    aliased_operand: 1,
                    distinct_operand: 0,
                },
            ),
            alternative(
                3,
                MachineAlternativeApplicability::ResultDistinctFromOperands {
                    result: 2,
                    left: 0,
                    right: 1,
                },
            ),
        ]
    }

    #[test]
    fn x86_subtract_home_partition_selects_each_unique_variant() {
        let physical = physical();
        let rax = view(physical, "rax");
        let rbx = view(physical, "rbx");
        let rcx = view(physical, "rcx");
        let alternatives = subtract_alternatives();
        for (views, expected) in [
            ([rax, rax, rax], 0),
            ([rax, rbx, rax], 1),
            ([rbx, rax, rax], 2),
            ([rax, rbx, rcx], 3),
        ] {
            let operands = views
                .into_iter()
                .enumerate()
                .map(|(number, view)| operand(u16::try_from(number).unwrap(), view))
                .collect::<Vec<_>>();
            assert_eq!(
                choose_alternative(7, &operands, &alternatives, physical)
                    .unwrap()
                    .key
                    .variant,
                expected
            );
        }
    }

    #[test]
    fn x86_lea_add_accepts_r12_as_a_rex_extended_sib_index() {
        let physical = physical();
        let rax = view(physical, "rax");
        let r12 = view(physical, "r12");
        let add = Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::ExactAddI64,
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(5),
            },
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: selected_instructions::MachineEncodedEffects::fallthrough_v1(
                vec![0, 1],
                vec![2],
            ),
        });
        let operands = [operand(0, r12), operand(1, r12), operand(2, rax)];
        assert_eq!(
            choose_alternative(8, &operands, std::slice::from_ref(&add), physical)
                .unwrap()
                .key,
            add.key
        );
    }

    #[test]
    fn the_legality_rule_never_chooses_an_optimizer_selected_form() {
        let physical = physical();
        let rax = view(physical, "rax");
        let operands = [operand(2, rax)];
        let alternatives = [
            alternative(0, MachineAlternativeApplicability::Always),
            alternative(
                1,
                MachineAlternativeApplicability::OptimizationSelected {
                    optimization:
                        optimization_core::Optimization::X86SelectXorZeroI64Materialization,
                },
            ),
        ];
        assert_eq!(
            choose_alternative(9, &operands, &alternatives, physical)
                .unwrap()
                .key
                .variant,
            0
        );
        assert_eq!(
            choose_alternative(9, &operands, &alternatives[1..], physical),
            Err(super::PostAllocationMachineError::NoApplicableAlternative { instruction: 9 })
        );
    }
}
