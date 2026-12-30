// We construct the `PostAllocationMachinePlan` from validated register homes and
// machine effects, resolving each instruction's physical operands and selecting
// its unique baseline machine alternative. Each function's effects are derived,
// read by its baseline rows and by the selected declared-form rules, and
// released before the worker takes another function.

use std::sync::Arc;

use super::OptimizedPostAllocationMachinePipelineError;
use super::optimization::{
    DeclaredFormRules, FormCandidate, FunctionRuleRun, PostAllocationMachineOptimizationRun,
};
use arena::DirectProbeTable;
use optimization_core::OptimizationWorkBudget;
use post_allocation_machine::{
    InstructionUnitEffects, MachineAlternativeChoiceRule, MachineRows, MachineRowsBuilder,
    NewMachineInstruction, PhysicalAddressOperation as Address, PhysicalOperandFootprint,
    PostAllocationMachinePlan, TooManyMachineRows,
};
use register_homes::{
    AllocatedProgramFacts, FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome,
};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterClassId, RegisterOperandAccess, RegisterUnitList,
    RegisterWriteSemantics, TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
};
use selected_instruction_analyses::{MachineEffectDerivation, MachineEffectStageError};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, SelectedBlock, SelectedFunction,
    SelectedInstruction, SelectedInstructionPlan, VirtualRegisterId,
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
    TooManyRows,
}

impl From<TooManyMachineRows> for PostAllocationMachineError {
    fn from(_: TooManyMachineRows) -> Self {
        Self::TooManyRows
    }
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
    let (rows, runs) = lower_functions(
        selected_plan,
        sources.effects,
        allocation.homes,
        sources.physical,
        rules,
    )?;
    let optimization = rules
        .finish(rows.instruction_count() as u64, runs, budget)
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
        rows,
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
    let same_arc = |left: &Arc<SelectedInstructionPlan>, right: &SelectedInstructionPlan| {
        std::ptr::eq(Arc::as_ptr(left), right) || **left == *right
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

/// Index assignments directly in input order. A new generation hides every
/// previous function's homes, including when the next function has none.
#[derive(Default)]
struct HomeLookupScratch {
    slots: selected_instructions::scratch::StampMap<VirtualRegisterHome>,
}

impl HomeLookupScratch {
    fn prepare(&mut self, assignments: &[VirtualRegisterHome]) {
        self.slots.clear();
        self.slots.prepare_len(assignments.len());
        for &home in assignments {
            self.slots
                .get_or_insert_with(home.virtual_register.0, || home);
        }
    }

    #[inline]
    fn get(&self, register: VirtualRegisterId) -> Option<&VirtualRegisterHome> {
        self.slots.get(register.0)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ViewInfo {
    present: bool,
    inline_units: bool,
    class: RegisterClassId,
    write_semantics: Option<RegisterWriteSemantics>,
    read_units: RegisterUnitList,
    write_units: RegisterUnitList,
    units_mask: crate::register_mask::RegisterMask,
}

pub(crate) fn build_view_info(physical: &ValidatedPhysicalRegisterModel) -> Vec<ViewInfo> {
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
            inline_units: false,
            class: RegisterClassId(0),
            write_semantics: None,
            read_units: RegisterUnitList::new(),
            write_units: RegisterUnitList::new(),
            units_mask: crate::register_mask::RegisterMask::EMPTY,
        };
        max_view_id + 1
    ];
    for view in &physical.model().views {
        let mut units_mask = crate::register_mask::RegisterMask::EMPTY;
        let mut inline_units = true;
        for unit in &view.units {
            let bit = usize::from(unit.0);
            if bit < crate::register_mask::RegisterMask::CAPACITY {
                units_mask.set(bit);
            } else {
                inline_units = false;
            }
        }
        view_info[usize::from(view.id.0)] = ViewInfo {
            present: true,
            inline_units,
            class: view.class,
            write_semantics: Some(view.write_semantics),
            read_units: RegisterUnitList::from_slice(&view.units),
            write_units: RegisterUnitList::from_slice(&view.write_units),
            units_mask,
        };
    }
    view_info
}

/// Sorted unions of unit lists. A program repeats the same few pairs, so each
/// union is worked out once.
#[derive(Default)]
struct UnitListUnions {
    known: DirectProbeTable<(u32, u32), RegisterUnitList>,
}

impl UnitListUnions {
    /// `joined` itself while nothing has been added to it, so a list with one
    /// contributor keeps that contributor's order.
    #[inline]
    fn join(&mut self, joined: RegisterUnitList, added: RegisterUnitList) -> RegisterUnitList {
        if added.is_empty() || (joined == added && joined.len() <= 1) {
            return joined;
        }
        if joined.is_empty() {
            return added;
        }
        let first = joined.index();
        let second = added.index();
        let pair = if first <= second {
            (first, second)
        } else {
            (second, first)
        };
        if let Some(union) = self.known.get(pair) {
            return union;
        }
        let union = RegisterUnitList::from_sorted_dedup(joined.into_iter().chain(added));
        self.known.insert(pair, union);
        union
    }
}

/// Tables one lowering reuses across functions.
#[derive(Default)]
pub(crate) struct LoweringScratch {
    home_lookup: HomeLookupScratch,
    unions: UnitListUnions,
}

/// Lower one allocated function into its single-function `MachineRows` and run
/// declared post-allocation form rules immediately while effects are hot.
pub(crate) fn lower_single_function_rows<'effects>(
    function_index: usize,
    function: &SelectedFunction,
    homes: &FunctionRegisterHomes,
    effects: &impl Fn() -> Result<
        &'effects selected_instruction_analyses::PreparedFunctionEffects<'effects, 'effects>,
        selected_instruction_analyses::MachineEffectError,
    >,
    preverified: Option<&selected_instructions::PreparedMachineEffectCatalog>,
    physical: &ValidatedPhysicalRegisterModel,
    view_info: &[ViewInfo],
    rules: &DeclaredFormRules,
    scratch: &mut LoweringScratch,
    candidates: &mut Vec<FormCandidate>,
) -> Result<(MachineRows, FunctionRuleRun), OptimizedPostAllocationMachinePipelineError> {
    let instruction_count: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    let mut rows = MachineRowsBuilder::with_capacity(1, function.blocks.len(), instruction_count);
    let lowering = LoweringContext {
        views: InstructionLoweringViews {
            physical,
            view_info,
        },
        rules,
    };
    lowering
        .lower_function(
            function_index,
            effects,
            preverified,
            function,
            homes,
            &mut rows,
            candidates,
            scratch,
        )
        .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
    let run = rules
        .run_with_candidates(function_index, function, &mut rows, candidates)
        .map_err(OptimizedPostAllocationMachinePipelineError::Optimization)?;
    Ok((rows.finish(), run))
}

fn lower_functions(
    selected: &SelectedInstructionPlan,
    effects: &MachineEffectDerivation<'_>,
    homes: &RegisterHomePlan,
    physical: &ValidatedPhysicalRegisterModel,
    rules: &DeclaredFormRules,
) -> Result<(MachineRows, Vec<FunctionRuleRun>), OptimizedPostAllocationMachinePipelineError> {
    let view_info = build_view_info(physical);
    use worker_budget::prelude::*;
    let ranges = optimization_core::function_ranges::instruction_ranges(
        selected.functions.iter().map(|function| {
            function
                .blocks
                .iter()
                .map(|block| block.instructions.len() + 1)
                .sum()
        }),
        worker_budget::current_workers(),
    );
    let lowering = LoweringContext {
        views: InstructionLoweringViews {
            physical,
            view_info: &view_info,
        },
        rules,
    };
    let parts = ranges
        .into_par_iter()
        .map(|(range, instruction_count)| {
            let block_count = range
                .clone()
                .map(|index| selected.functions[index].blocks.len())
                .sum();
            let mut rows =
                MachineRowsBuilder::with_capacity(range.len(), block_count, instruction_count);
            let mut runs = Vec::with_capacity(range.len());
            let mut scratch = LoweringScratch::default();
            let mut candidates = Vec::new();
            for function_index in range {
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
                let prepared = effects.prepare_function(function_index).map_err(|error| {
                    OptimizedPostAllocationMachinePipelineError::PostAllocation(
                        PostAllocationMachineError::MachineEffects(
                            MachineEffectStageError::Analysis(error),
                        ),
                    )
                })?;
                lowering
                    .lower_function(
                        function_index,
                        &|| Ok(&prepared),
                        None,
                        function,
                        home_function,
                        &mut rows,
                        &mut candidates,
                        &mut scratch,
                    )
                    .map_err(OptimizedPostAllocationMachinePipelineError::PostAllocation)?;
                runs.push(
                    rules
                        .run_with_candidates(function_index, function, &mut rows, &candidates)
                        .map_err(OptimizedPostAllocationMachinePipelineError::Optimization)?,
                );
            }
            Ok::<_, OptimizedPostAllocationMachinePipelineError>((rows, runs))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut runs = Vec::with_capacity(selected.functions.len());
    let mut builders = Vec::with_capacity(parts.len());
    for (rows, local_runs) in parts {
        runs.extend(local_runs);
        builders.push(rows);
    }
    let rows = MachineRowsBuilder::join_ranges(builders).map_err(|error| {
        OptimizedPostAllocationMachinePipelineError::PostAllocation(error.into())
    })?;
    Ok((rows, runs))
}

#[derive(Clone, Copy)]
struct InstructionLoweringViews<'a> {
    physical: &'a ValidatedPhysicalRegisterModel,
    view_info: &'a [ViewInfo],
}

struct LoweringContext<'a> {
    views: InstructionLoweringViews<'a>,
    rules: &'a DeclaredFormRules,
}

/// Stage 05 checked the operands, provenance and implicit units of unchanged
/// instructions. Calls still need record resolution. Delegate malformed stores
/// and missing or ambiguous declarations to the original diagnostic path.
#[inline]
pub(crate) fn for_instruction_preverified<'effects, T>(
    effects: &impl Fn() -> Result<
        &'effects selected_instruction_analyses::PreparedFunctionEffects<'effects, 'effects>,
        selected_instruction_analyses::MachineEffectError,
    >,
    preverified: Option<&selected_instructions::PreparedMachineEffectCatalog>,
    instruction: &SelectedInstruction,
    consume: impl FnOnce(&Arc<[Arc<MachineAlternative>]>) -> T,
) -> Result<T, selected_instruction_analyses::MachineEffectError> {
    use selected_instructions::SelectedInstructionKind;
    if let Some(catalog) = preverified
        && instruction.kind.call_target().is_none()
        && !matches!(
            instruction.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
        && !matches!(instruction.kind, SelectedInstructionKind::Store { byte_size, .. } if !matches!(byte_size, 1 | 2 | 4 | 8))
        && let Some(Some(declaration)) = catalog.find_declaration(
            selected_instructions::instructions::machine_semantic_kind(instruction.kind),
            instruction.constraint,
        )
    {
        return Ok(consume(&declaration.alternatives));
    }
    effects()?.for_instruction(instruction, consume)
}

impl LoweringContext<'_> {
    /// Append one function's baseline rows and record which of them a selected
    /// rule may rewrite.
    fn lower_function<'effects>(
        &self,
        function_index: usize,
        prepared_effects: &impl Fn() -> Result<
            &'effects selected_instruction_analyses::PreparedFunctionEffects<'effects, 'effects>,
            selected_instruction_analyses::MachineEffectError,
        >,
        preverified: Option<&selected_instructions::PreparedMachineEffectCatalog>,
        function: &SelectedFunction,
        homes: &FunctionRegisterHomes,
        rows: &mut MachineRowsBuilder,
        candidates: &mut Vec<FormCandidate>,
        scratch: &mut LoweringScratch,
    ) -> Result<(), PostAllocationMachineError> {
        let LoweringScratch {
            home_lookup,
            unions,
        } = scratch;
        candidates.clear();
        let effect_error = |error| {
            PostAllocationMachineError::MachineEffects(MachineEffectStageError::Analysis(error))
        };
        home_lookup.prepare(&homes.assignments);
        rows.begin_function(
            function.machine,
            &function.local_storage_slots,
            &function.outgoing_arguments,
        )?;
        for (block_index, block) in function.blocks.iter().enumerate() {
            rows.begin_block(block.id)?;
            for (instruction_index, instruction) in selected_instructions(block).enumerate() {
                if let selected_instructions::SelectedInstructionKind::AccessorScalarAccess {
                    contract,
                    ..
                } = instruction.kind
                {
                    function.payloads.accessor_contracts.get(contract).ok_or(
                        PostAllocationMachineError::InstructionMismatch {
                            function: function_index,
                            instruction: instruction.id.0,
                        },
                    )?;
                }
                for_instruction_preverified(
                    prepared_effects,
                    preverified,
                    instruction,
                    |alternatives| {
                        append_instruction(
                            function_index,
                            instruction,
                            alternatives,
                            home_lookup,
                            self.views,
                            rows,
                            unions,
                        )?;
                        if self.rules.admits(instruction.kind) {
                            candidates.push(FormCandidate {
                                block: block_index,
                                instruction: instruction_index,
                                alternatives: Arc::clone(alternatives),
                            });
                        }
                        Ok::<(), PostAllocationMachineError>(())
                    },
                )
                .map_err(effect_error)??;
            }
        }
        Ok(())
    }
}

fn append_instruction(
    function_index: usize,
    selected: &SelectedInstruction,
    alternatives: &[Arc<MachineAlternative>],
    homes: &HomeLookupScratch,
    views: InstructionLoweringViews<'_>,
    rows: &mut MachineRowsBuilder,
    unions: &mut UnitListUnions,
) -> Result<(), PostAllocationMachineError> {
    let InstructionLoweringViews {
        physical,
        view_info,
    } = views;
    let mismatch = PostAllocationMachineError::InstructionMismatch {
        function: function_index,
        instruction: selected.id.0,
    };
    let address = Address::resolve(selected.kind).map_err(|_| mismatch)?;
    let mut unit_uses = selected.implicit_uses;
    let mut unit_defs = selected.implicit_defs;
    for operand in &selected.operands {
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
        if home.class != operand.class
            || info.class != operand.class
            || operand.fixed_view.is_some_and(|fixed| fixed != home.view)
        {
            return Err(PostAllocationMachineError::HomeClassMismatch {
                function: function_index,
                register: operand.virtual_register.0,
            });
        }
        let read_units = if reads(operand.access) {
            info.read_units
        } else {
            RegisterUnitList::EMPTY
        };
        let (write_units, write_semantics) = if writes(operand.access) {
            (info.write_units, info.write_semantics)
        } else {
            (RegisterUnitList::EMPTY, None)
        };
        unit_uses = unions.join(unit_uses, read_units);
        unit_defs = unions.join(unit_defs, write_units);
        rows.push_operand(PhysicalOperandFootprint {
            operand: operand.operand,
            virtual_register: operand.virtual_register,
            class: operand.class,
            view: home.view,
            access: operand.access,
            storage_units: info.read_units,
            read_units,
            write_units,
            write_semantics,
        });
    }
    let alternative = choose_alternative_with_views(
        selected.id.0,
        rows.open_operands(),
        alternatives,
        physical,
        view_info,
    )?;
    rows.push_instruction(NewMachineInstruction {
        instruction: selected.id,
        alternative,
        address,
        units: InstructionUnitEffects {
            implicit_uses: selected.implicit_uses,
            implicit_defs: selected.implicit_defs,
            implicit_clobbers: selected.clobbers,
            uses: unit_uses,
            defs: unit_defs,
            clobbers: selected.clobbers,
        },
    })?;
    Ok(())
}

fn selected_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    block.instructions.iter().chain(std::iter::once(terminator))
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

#[cfg(test)]
fn choose_alternative<'alternatives>(
    instruction: u32,
    operands: &[PhysicalOperandFootprint],
    alternatives: &'alternatives [Arc<MachineAlternative>],
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<&'alternatives Arc<MachineAlternative>, PostAllocationMachineError> {
    choose_alternative_with_views(instruction, operands, alternatives, physical, &[])
}

fn choose_alternative_with_views<'alternatives>(
    instruction: u32,
    operands: &[PhysicalOperandFootprint],
    alternatives: &'alternatives [Arc<MachineAlternative>],
    physical: &ValidatedPhysicalRegisterModel,
    view_info: &[ViewInfo],
) -> Result<&'alternatives Arc<MachineAlternative>, PostAllocationMachineError> {
    if alternatives.len() == 1
        && matches!(
            alternatives[0].applicability,
            MachineAlternativeApplicability::Always
        )
    {
        return Ok(&alternatives[0]);
    }
    // Every alternative is evaluated so a later applicability error still wins
    // over ambiguity.
    let mut chosen = None;
    let mut ambiguous = false;
    for alternative in alternatives {
        if is_applicable(
            instruction,
            operands,
            alternative.applicability,
            physical,
            view_info,
        )? {
            ambiguous |= chosen.replace(alternative).is_some();
        }
    }
    match chosen {
        _ if ambiguous => {
            Err(PostAllocationMachineError::AmbiguousApplicableAlternatives { instruction })
        }
        Some(alternative) => Ok(alternative),
        None => Err(PostAllocationMachineError::NoApplicableAlternative { instruction }),
    }
}

fn is_applicable(
    instruction: u32,
    operands: &[PhysicalOperandFootprint],
    applicability: MachineAlternativeApplicability,
    physical: &ValidatedPhysicalRegisterModel,
    view_info: &[ViewInfo],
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
    let aliases = |left: register_model::RegisterViewId, right: register_model::RegisterViewId| {
        if left == right {
            return true;
        }
        if let (Some(l), Some(r)) = (
            view_info.get(usize::from(left.0)),
            view_info.get(usize::from(right.0)),
        ) && l.present
            && r.present
            && l.inline_units
            && r.inline_units
        {
            return l.units_mask.intersects(r.units_mask);
        }
        physical.model().aliases(left, right)
    };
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
    fn home_lookup_resets_between_functions_and_accepts_unordered_registers() {
        let mut lookup = super::HomeLookupScratch::default();
        let home = |register, view| super::VirtualRegisterHome {
            virtual_register: super::VirtualRegisterId(register),
            class: super::RegisterClassId(1),
            view: RegisterViewId(view),
        };
        let first = home(70000, 2);
        let second = home(1, 3);
        lookup.prepare(&[first, second]);
        assert_eq!(lookup.get(first.virtual_register), Some(&first));
        assert_eq!(lookup.get(second.virtual_register), Some(&second));
        lookup.prepare(&[home(1, 4)]);
        assert_eq!(lookup.get(first.virtual_register), None);
        assert_eq!(lookup.get(second.virtual_register), Some(&home(1, 4)));
        lookup.prepare(&[]);
        assert_eq!(lookup.get(second.virtual_register), None);
    }

    #[test]
    fn unit_unions_are_sorted_and_a_lone_contributor_keeps_its_order() {
        use register_model::RegisterUnitId;
        let list =
            |units: &[u16]| RegisterUnitList::from_iter(units.iter().copied().map(RegisterUnitId));
        let mut unions = super::UnitListUnions::default();
        let (unordered, other) = (list(&[9, 2]), list(&[4, 2]));
        assert_eq!(unions.join(RegisterUnitList::EMPTY, unordered), unordered);
        assert_eq!(unions.join(unordered, RegisterUnitList::EMPTY), unordered);
        for _ in 0..2 {
            assert_eq!(unions.join(unordered, other), list(&[2, 4, 9]));
            assert_eq!(unions.join(other, unordered), list(&[2, 4, 9]));
            assert_eq!(unions.join(unordered, unordered), list(&[2, 9]));
        }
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
            super::append_instruction(
                3,
                &selected,
                &effects.alternatives,
                &super::HomeLookupScratch::default(),
                super::InstructionLoweringViews {
                    physical: physical(),
                    view_info: &[],
                },
                &mut Default::default(),
                &mut Default::default(),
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
