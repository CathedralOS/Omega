// We construct the baseline `PostAllocationMachinePlan` from validated register
// homes and pre-allocation machine effects, resolving each instruction's
// physical operands and selecting its unique baseline machine alternative.

use std::sync::Arc;

use post_allocation_machine::{
    MachineAlternativeChoiceRule, PhysicalAddressOperation as Address, PhysicalOperandFootprint,
    PostAllocationMachineBlock, PostAllocationMachineFunction, PostAllocationMachineInstruction,
    PostAllocationMachinePlan,
};
use register_homes::{
    AllocatedProgramFacts, FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome,
};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterOperandAccess, RegisterUnitList,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    BlockMachineEffects, InstructionMachineEffects, MachineAlternative,
    MachineAlternativeApplicability, PreAllocationMachineEffectPlan, SelectedBlock,
    SelectedInstruction, SelectedInstructionKind as Kind, SelectedInstructionPlan,
    VirtualRegisterId,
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
}

pub(crate) fn compute_post_allocation_machine_plan(
    sources: &PlanSources<'_>,
) -> Result<PostAllocationMachinePlan, PostAllocationMachineError> {
    validate_roots(sources)?;
    let allocation = sources.allocation;
    let selected_plan = allocation.selected.plan;
    let functions = build_functions(
        selected_plan,
        allocation.effects,
        allocation.homes,
        sources.physical,
    )?;
    // `validate_roots` proved the effects plan names this selected program.
    Ok(PostAllocationMachinePlan {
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
    })
}

fn validate_roots(sources: &PlanSources<'_>) -> Result<(), PostAllocationMachineError> {
    let PlanSources {
        allocation,
        register_environment,
        physical,
        constraints,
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

// Stable-sorted view over a function's home assignments so lookups find the
// first matching entry in O(1) for dense virtual-register IDs (or O(log n)
// via `partition_point`) without altering duplicate-home precedence.
enum PreparedHomes<'homes> {
    Borrowed(&'homes [VirtualRegisterHome]), // Already sorted by `virtual_register`.
    Sorted(Vec<&'homes VirtualRegisterHome>), // Stable-sorted index when upstream order wasn't monotonic.
}

impl<'homes> PreparedHomes<'homes> {
    fn new(homes: &'homes FunctionRegisterHomes) -> Self {
        if homes
            .assignments
            .is_sorted_by_key(|home| home.virtual_register)
        {
            Self::Borrowed(&homes.assignments)
        } else {
            let mut assignments = homes.assignments.iter().collect::<Vec<_>>();
            assignments.sort_by_key(|home| home.virtual_register);
            Self::Sorted(assignments)
        }
    }

    fn get(&self, register: VirtualRegisterId) -> Option<&'homes VirtualRegisterHome> {
        let dense = register.0 as usize;
        match self {
            Self::Borrowed(assignments) => {
                if let Some(home) = assignments
                    .get(dense)
                    .filter(|home| home.virtual_register == register)
                    && dense
                        .checked_sub(1)
                        .is_none_or(|prev| assignments[prev].virtual_register < register)
                {
                    return Some(home);
                }
                if let Some(prev) = dense.checked_sub(1)
                    && let Some(home) = assignments
                        .get(prev)
                        .filter(|home| home.virtual_register == register)
                    && prev
                        .checked_sub(1)
                        .is_none_or(|earlier| assignments[earlier].virtual_register < register)
                {
                    return Some(home);
                }
                let index = assignments.partition_point(|home| home.virtual_register < register);
                assignments
                    .get(index)
                    .filter(|home| home.virtual_register == register)
            }
            Self::Sorted(assignments) => {
                if let Some(&home) = assignments
                    .get(dense)
                    .filter(|home| home.virtual_register == register)
                    && dense
                        .checked_sub(1)
                        .is_none_or(|prev| assignments[prev].virtual_register < register)
                {
                    return Some(home);
                }
                if let Some(prev) = dense.checked_sub(1)
                    && let Some(&home) = assignments
                        .get(prev)
                        .filter(|home| home.virtual_register == register)
                    && prev
                        .checked_sub(1)
                        .is_none_or(|earlier| assignments[earlier].virtual_register < register)
                {
                    return Some(home);
                }
                let index = assignments.partition_point(|home| home.virtual_register < register);
                assignments
                    .get(index)
                    .copied()
                    .filter(|home| home.virtual_register == register)
            }
        }
    }
}

fn build_functions(
    selected: &SelectedInstructionPlan,
    effects: &PreAllocationMachineEffectPlan,
    homes: &RegisterHomePlan,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<PostAllocationMachineFunction>, PostAllocationMachineError> {
    let build_one =
        |(function_index, function): (usize, &selected_instructions::SelectedFunction)| {
            let effect_function = effects
                .functions
                .get(function_index)
                .filter(|effects| effects.machine == function.machine)
                .ok_or(PostAllocationMachineError::FunctionMismatch {
                    function: function_index,
                })?;
            let home_function = homes
                .functions
                .get(function_index)
                .filter(|home| home.machine == function.machine)
                .or_else(|| homes.function(function.machine))
                .ok_or(PostAllocationMachineError::FunctionMismatch {
                    function: function_index,
                })?;
            if effect_function.blocks.len() != function.blocks.len() {
                return Err(PostAllocationMachineError::FunctionMismatch {
                    function: function_index,
                });
            }
            let prepared_homes = PreparedHomes::new(home_function);
            let mut blocks = Vec::with_capacity(function.blocks.len());
            for (block_index, block) in function.blocks.iter().enumerate() {
                blocks.push(build_block(
                    function_index,
                    block_index,
                    block,
                    &effect_function.blocks[block_index],
                    &prepared_homes,
                    physical,
                )?);
            }
            Ok(PostAllocationMachineFunction {
                machine: function.machine,
                outgoing_arguments: function.outgoing_arguments.clone(),
                local_storage_slots: function.local_storage_slots.clone(),
                blocks,
            })
        };
    if worker_budget::current_workers() > 1 && selected.functions.len() >= 2 {
        use worker_budget::prelude::*;
        (0..selected.functions.len())
            .into_par_iter()
            .map(|index| build_one((index, &selected.functions[index])))
            .collect()
    } else {
        let mut built = Vec::with_capacity(selected.functions.len());
        for (index, function) in selected.functions.iter().enumerate() {
            built.push(build_one((index, function))?);
        }
        Ok(built)
    }
}

fn build_block(
    function_index: usize,
    block_index: usize,
    selected: &SelectedBlock,
    effects: &BlockMachineEffects,
    homes: &PreparedHomes<'_>,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<PostAllocationMachineBlock, PostAllocationMachineError> {
    if effects.block != selected.id {
        return Err(PostAllocationMachineError::BlockMismatch {
            function: function_index,
            block: block_index,
        });
    }
    if effects.instructions.len() != selected.instructions.len() + 1 {
        return Err(PostAllocationMachineError::BlockMismatch {
            function: function_index,
            block: block_index,
        });
    }
    let mut instructions = Vec::with_capacity(effects.instructions.len());
    for (selected, effects) in selected_instructions(selected).zip(&effects.instructions) {
        instructions.push(build_instruction(
            function_index,
            selected,
            effects,
            homes,
            physical,
        )?);
    }
    Ok(PostAllocationMachineBlock {
        block: selected.id,
        instructions,
    })
}

fn selected_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    block.instructions.iter().chain(std::iter::once(terminator))
}

fn build_instruction(
    function_index: usize,
    selected: &SelectedInstruction,
    effects: &InstructionMachineEffects,
    homes: &PreparedHomes<'_>,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<PostAllocationMachineInstruction, PostAllocationMachineError> {
    if effects.instruction != selected.id || effects.kind != selected.kind {
        return Err(PostAllocationMachineError::InstructionMismatch {
            function: function_index,
            instruction: selected.id.0,
        });
    }
    let mut operands = Vec::with_capacity(selected.operands.len());
    for operand in &selected.operands {
        let home =
            homes
                .get(operand.virtual_register)
                .ok_or(PostAllocationMachineError::MissingHome {
                    function: function_index,
                    register: operand.virtual_register.0,
                })?;
        let view =
            physical
                .model()
                .view(home.view)
                .ok_or(PostAllocationMachineError::UnknownView {
                    function: function_index,
                    register: operand.virtual_register.0,
                    view: home.view.0,
                })?;
        if home.class != operand.class || view.class != operand.class {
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
        operands.push(PhysicalOperandFootprint {
            operand: operand.operand,
            virtual_register: operand.virtual_register,
            class: operand.class,
            view: home.view,
            access: operand.access,
            storage_units: RegisterUnitList::from_slice(&view.units),
            read_units: if reads {
                RegisterUnitList::from_slice(&view.units)
            } else {
                RegisterUnitList::new()
            },
            write_units: if writes {
                RegisterUnitList::from_slice(&view.write_units)
            } else {
                RegisterUnitList::new()
            },
            write_semantics: writes.then_some(view.write_semantics),
        });
    }
    let alternative =
        choose_alternative(selected.id.0, &operands, &effects.alternatives, physical)?;
    let unit_uses = RegisterUnitList::from_sorted_dedup(
        effects
            .unit_uses
            .iter()
            .copied()
            .chain(operands.iter().flat_map(|op| op.read_units.iter().copied())),
    );
    let unit_defs = RegisterUnitList::from_sorted_dedup(
        effects.unit_defs.iter().copied().chain(
            operands
                .iter()
                .flat_map(|op| op.write_units.iter().copied()),
        ),
    );
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    let address = match selected.kind {
        Kind::Load64 { byte_offset } => Some(Address::Load64 {
            base_operand: 0,
            byte_offset,
        }),
        Kind::Load8 { byte_offset } => Some(Address::Load8 {
            base_operand: 0,
            byte_offset,
        }),
        Kind::Load16 { byte_offset } => Some(Address::Load16 {
            base_operand: 0,
            byte_offset,
        }),
        Kind::Load32 { byte_offset } => Some(Address::Load32 {
            base_operand: 0,
            byte_offset,
        }),
        Kind::LoadPacked { byte_offset, width } => Some(Address::LoadPacked {
            base_operand: 0,
            byte_offset,
            width,
        }),
        Kind::StorePacked { byte_offset, width } => Some(Address::StorePacked {
            base_operand: 0,
            byte_offset,
            width,
        }),
        Kind::Store {
            byte_offset,
            byte_size,
        } => Some(Address::Store {
            base_operand: 0,
            byte_offset,
            byte_size,
        }),
        Kind::AddressOffset { byte_offset } => Some(Address::AddressOffset {
            base_operand: 0,
            byte_offset,
        }),
        Kind::Store64 { slot, byte_offset } => Some(Address::Store64 { slot, byte_offset }),
        Kind::Load8Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 1,
        }),
        Kind::Load16Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 2,
        }),
        Kind::Load32Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 4,
        }),
        Kind::Load64Frame { slot, byte_offset } | Kind::LoadFloat64Frame { slot, byte_offset } => {
            Some(Address::LoadFrame {
                slot,
                byte_offset,
                byte_size: 8,
            })
        }
        Kind::PackedLoad256Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 32,
        }),
        Kind::PackedLoad512Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 64,
        }),
        Kind::PackedLoad128Frame { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 16,
        }),
        Kind::PackedLoad128FramePair { slot, byte_offset } => Some(Address::LoadFrame {
            slot,
            byte_offset,
            byte_size: 32,
        }),
        Kind::Store8Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 1,
        }),
        Kind::Store16Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 2,
        }),
        Kind::Store32Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 4,
        }),
        Kind::StoreFloat64Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 8,
        }),
        Kind::PackedStore256Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 32,
        }),
        Kind::PackedStore512Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 64,
        }),
        Kind::PackedStore128Frame { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 16,
        }),
        Kind::PackedStore128FramePair { slot, byte_offset } => Some(Address::StoreFrame {
            slot,
            byte_offset,
            byte_size: 32,
        }),
        Kind::FrameAddress { slot, byte_offset } => {
            Some(Address::FrameAddress { slot, byte_offset })
        }
        kind @ (Kind::Load16Indexed | Kind::Load32Indexed | Kind::Load64Indexed) => {
            Some(Address::LoadScaledIndex {
                base_operand: 0,
                index_operand: 1,
                element_bytes: kind.indexed_load_bytes().expect("indexed width"),
            })
        }
        Kind::Load8Indexed => Some(Address::Load8Indexed {
            base_operand: 0,
            index_operand: 1,
        }),
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } => Some(Address::LoadIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size,
            scale,
        }),
        Kind::StoreIndexed {
            byte_offset,
            byte_size,
            scale,
        } => Some(Address::StoreIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size,
            scale,
        }),
        Kind::CompareMemI64 {
            byte_offset,
            mem_on_left,
        } => Some(Address::CompareMemI64 {
            base_operand: 1,
            byte_offset,
            mem_on_left,
        }),
        Kind::CompareMemI64Immediate {
            byte_offset,
            byte_size,
            ..
        } => Some(Address::CompareMemI64Immediate {
            base_operand: 0,
            byte_offset,
            byte_size,
        }),
        Kind::AddMemI64 { byte_offset } => Some(Address::AddMemI64 {
            base_operand: 1,
            byte_offset,
        }),
        Kind::AccessorScalarAccess {
            form,
            contract,
            byte_offset,
        } => Some(Address::AccessorScalarAccess {
            base_operand: 0,
            byte_offset,
            form,
            contract,
        }),
        Kind::HostedWriteByteI32 { slot } => Some(Address::HostedWriteByteI32 { slot }),
        Kind::SaveFloatingControl { slot } => Some(Address::SaveFloatingControl { slot }),
        Kind::RestoreFloatingControl { slot } => Some(Address::RestoreFloatingControl { slot }),
        _ => None,
    };
    Ok(PostAllocationMachineInstruction {
        instruction: selected.id,
        alternative,
        operands: operands.into_boxed_slice(),
        address: address.map(Box::new),
        implicit_unit_uses: effects.unit_uses.clone(),
        implicit_unit_defs: effects.unit_defs.clone(),
        implicit_unit_clobbers: effects.unit_clobbers.clone(),
        unit_uses,
        unit_defs,
        unit_clobbers: effects.unit_clobbers.clone(),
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
