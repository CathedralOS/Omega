pub(crate) mod admission;
pub(crate) mod case_payload_address;
pub(crate) mod rewrite;
pub(crate) mod slot;
pub(crate) mod snapshot_copy;
pub(crate) mod unit_effects;

use std::sync::Arc;

use optimization_core::OptimizationUnitIdentity;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{
    SelectedFunction, SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
    SelectedStructuralTransport, VirtualRegister, VirtualRegisterId,
};
use semantic_vocabulary::{EdgeId, PlaceId, ScalarType, ValueId, WorkScheduleIdentity};

pub use rewrite::{
    spill_selected_runtime_value, spill_selected_runtime_value_with_crossing_status,
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSpillSpanPolicy {
    UnitWriteBounded,
    UnitWriteCrossing,
}

validated_transformed_receipt!(ValidatedRuntimeSpill, RuntimeSpillReceipt);

rewrite_receipt!(RuntimeSpillReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSpillError {
    SourceMismatch,
    UnsupportedValue,
    UnsupportedControlFlow,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
}

failed_display!(RuntimeSpillError, "invalid runtime-value spill");

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VictimLineage {
    Scalar(ValueId),
    Structural {
        place: PlaceId,
        byte_offset: u32,
    },
    /// Selection scratch with no Psi value or place, such as a `VECTOR128`
    /// register that vector promotion created.
    Scratch,
}

/// How a spill moves its value between its register and its stack slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpillWidth {
    /// An 8-byte `Store64`/`Load64` pair, through a general-purpose carrier
    /// when the value lives in another class.
    Word,
    /// A 16-byte `PackedStore128`/`PackedLoad128` pair through a `FrameAddress`
    /// pointer, for a 128-bit value that fills its vector register.
    Packed128,
}

impl SpillWidth {
    /// The private slot's size and alignment: one naturally aligned word or
    /// one naturally aligned 16-byte vector.
    pub(crate) fn slot_shape(self) -> (u32, u16) {
        match self {
            SpillWidth::Word => (8, 8),
            SpillWidth::Packed128 => (16, 16),
        }
    }
}

pub(crate) struct StorageDefinition {
    pub block_index: usize,
    pub position: StoragePosition,
    pub register: VirtualRegisterId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StoragePosition {
    AfterInstruction(SelectedInstructionId),
    AfterUseDef {
        instruction: SelectedInstructionId,
        operand: u16,
    },
    BlockStart,
}

pub(crate) struct StructuralArgumentUse {
    pub block: usize,
    pub edge: EdgeId,
    pub place: PlaceId,
    pub source_byte_offset: u32,
    pub byte_size: u32,
    pub source_read_roles: Vec<selected_instructions::SelectedMemoryAccessRole>,
    pub loads: Vec<SelectedInstructionId>,
    pub dedicated_reload: bool,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct BitsConversion<'source> {
    pub to_bits: &'source RegisterInstructionConstraint,
    pub from_bits: &'source RegisterInstructionConstraint,
    pub to_kind: SelectedInstructionKind,
    pub from_kind: SelectedInstructionKind,
}

pub(crate) fn stored_transport_size(transport: SelectedStructuralTransport) -> Option<u32> {
    match transport {
        SelectedStructuralTransport::Unused
        | SelectedStructuralTransport::Address { .. }
        | SelectedStructuralTransport::ScalarReference {
            source: selected_instructions::SelectedScalarReferenceSource::Canonical { .. },
            ..
        } => None,
        SelectedStructuralTransport::ScalarReference {
            source: selected_instructions::SelectedScalarReferenceSource::Descriptor,
            ..
        } => Some(16),
        SelectedStructuralTransport::WholeValue { byte_size, .. } => Some(byte_size),
    }
}

pub(crate) fn next_chunk(byte_size: u32, offset: u32) -> Option<u8> {
    [8u32, 4, 2, 1]
        .into_iter()
        .find(|width| *width <= byte_size - offset)
        .map(|width| width as u8)
}

pub(crate) fn surviving_home_exists(
    environment: &ValidatedTargetRegisterEnvironment,
    class: RegisterClassId,
    implicit_use_units: &BTreeSet<RegisterUnitId>,
    pinned_units: &BTreeSet<RegisterUnitId>,
    written_units: &BTreeSet<RegisterUnitId>,
) -> bool {
    let reserved = environment.reservations().reserved_units();
    let physical = environment.physical().model();
    physical
        .classes
        .iter()
        .find(|row| row.id == class)
        .is_some_and(|row| {
            row.views.iter().any(|view_id| {
                physical
                    .views
                    .get(usize::from(view_id.0))
                    .is_some_and(|view| {
                        view.id == *view_id
                            && view.allocatable
                            && view.units.iter().chain(&view.write_units).all(|unit| {
                                !implicit_use_units.contains(unit)
                                    && !pinned_units.contains(unit)
                                    && !written_units.contains(unit)
                                    && reserved.binary_search(unit).is_err()
                            })
                    })
            })
        })
}

pub(crate) fn control(
    terminator: &selected_instructions::SelectedTerminator,
) -> (
    &selected_instructions::SelectedInstruction,
    [Option<&selected_instructions::SelectedSuccessor>; 2],
) {
    use selected_instructions::SelectedTerminator;
    match terminator {
        selected_instructions::terminator_no_successor_pattern!(instruction, ..) => {
            (instruction, [None, None])
        }
        SelectedTerminator::Jump {
            instruction,
            successor,
        } => (instruction, [Some(successor), None]),
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => (instruction, [Some(when_nonzero), Some(when_zero)]),
        selected_instructions::conditional_branch_less_pair_pattern!(
            instruction,
            when_less,
            when_not_less,
            ..
        ) => (instruction, [Some(when_less), Some(when_not_less)]),
    }
}

pub(crate) fn next_instruction_id(function: &SelectedFunction) -> Option<u32> {
    function
        .blocks
        .maximum_instruction_id()
        .map_or(0, |instruction| instruction.0)
        .checked_add(1)
}

pub(crate) fn next_register_id(function: &SelectedFunction) -> Option<u32> {
    u32::try_from(function.virtual_registers.len()).ok()
}

pub(crate) fn control_mut(
    terminator: &mut selected_instructions::SelectedTerminator,
) -> &mut selected_instructions::SelectedInstruction {
    selected_instructions::terminator_instruction_mut(terminator)
}

pub(crate) fn control_successors_mut(
    terminator: &mut selected_instructions::SelectedTerminator,
) -> [Option<&mut selected_instructions::SelectedSuccessor>; 2] {
    use selected_instructions::SelectedTerminator;
    match terminator {
        selected_instructions::terminator_no_successor_pattern!(..) => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero), Some(when_zero)],
        selected_instructions::conditional_branch_less_pair_pattern!(
            when_less,
            when_not_less,
            ..
        ) => [Some(when_less), Some(when_not_less)],
    }
}

/// Which blocks of one function dominate which. The recovery loop builds one
/// per selected program and passes it to every spill, split and
/// rematerialization it tries there, so each attempt answers its dominance
/// question by lookup instead of walking the whole graph twice. Those
/// rewrites change instructions inside blocks, never blocks or edges.
pub(crate) struct BlockDominance {
    function: usize,
    // Preorder entry and exit counters of each block in the dominator tree.
    // `UNREACHED` marks a block the entry cannot reach.
    enter: Vec<u32>,
    exit: Vec<u32>,
}

impl BlockDominance {
    const UNREACHED: u32 = u32::MAX;

    /// Builds the dominator tree (Cooper, Harvey and Kennedy's iterative
    /// algorithm over reverse postorder) and numbers it once for O(1) queries.
    pub(crate) fn of_function(
        function_index: usize,
        function: &SelectedFunction,
    ) -> Result<Self, RuntimeSpillError> {
        let block_count = function.blocks.len();
        let position = |id: selected_instructions::SelectedBlockId| {
            if function
                .blocks
                .get(id.0 as usize)
                .is_some_and(|block| block.id == id)
            {
                Ok(id.0 as usize)
            } else {
                function
                    .block_index(id)
                    .ok_or(RuntimeSpillError::SourceMismatch)
            }
        };
        let entry = position(function.entry_block)?;
        // Successors are resolved only for blocks the entry reaches.
        let mut successors: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        let resolve =
            |block: usize, successors: &mut Vec<Vec<usize>>| -> Result<(), RuntimeSpillError> {
                for successor in control(&function.blocks[block].terminator)
                    .1
                    .into_iter()
                    .flatten()
                {
                    successors[block].push(position(successor.block)?);
                }
                Ok(())
            };
        let mut visited = vec![false; block_count];
        let mut postorder = Vec::with_capacity(block_count);
        let mut walk: Vec<(usize, usize)> = vec![(entry, 0)];
        visited[entry] = true;
        resolve(entry, &mut successors)?;
        while let Some(&(block, next)) = walk.last() {
            if let Some(&successor) = successors[block].get(next) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                if !visited[successor] {
                    visited[successor] = true;
                    resolve(successor, &mut successors)?;
                    walk.push((successor, 0));
                }
            } else {
                postorder.push(block);
                walk.pop();
            }
        }
        let mut rank = vec![u32::MAX; block_count];
        for (order, &block) in postorder.iter().rev().enumerate() {
            rank[block] = order as u32;
        }
        let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        for &block in &postorder {
            for &successor in &successors[block] {
                predecessors[successor].push(block);
            }
        }
        let mut immediate = vec![usize::MAX; block_count];
        immediate[entry] = entry;
        let intersect = |immediate: &[usize], mut left: usize, mut right: usize| {
            while left != right {
                while rank[left] > rank[right] {
                    left = immediate[left];
                }
                while rank[right] > rank[left] {
                    right = immediate[right];
                }
            }
            left
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &block in postorder.iter().rev() {
                if block == entry {
                    continue;
                }
                let mut chosen = usize::MAX;
                for &predecessor in &predecessors[block] {
                    if immediate[predecessor] == usize::MAX {
                        continue;
                    }
                    chosen = if chosen == usize::MAX {
                        predecessor
                    } else {
                        intersect(&immediate, predecessor, chosen)
                    };
                }
                if chosen != immediate[block] {
                    immediate[block] = chosen;
                    changed = true;
                }
            }
        }
        let mut children: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        for &block in &postorder {
            if block != entry {
                children[immediate[block]].push(block);
            }
        }
        let mut enter = vec![Self::UNREACHED; block_count];
        let mut exit = vec![Self::UNREACHED; block_count];
        let mut counter = 0u32;
        let mut walk: Vec<(usize, usize)> = vec![(entry, 0)];
        enter[entry] = counter;
        while let Some(&(block, next)) = walk.last() {
            if let Some(&child) = children[block].get(next) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                counter += 1;
                enter[child] = counter;
                walk.push((child, 0));
            } else {
                counter += 1;
                exit[block] = counter;
                walk.pop();
            }
        }
        Ok(Self {
            function: function_index,
            enter,
            exit,
        })
    }

    pub(crate) fn function(&self) -> usize {
        self.function
    }

    /// Whether every path from the entry to `block` passes through `anchor`.
    /// A block the entry cannot reach is dominated by nothing.
    pub(crate) fn dominates(&self, anchor: usize, block: usize) -> bool {
        let (Some(&anchor_enter), Some(&block_enter)) =
            (self.enter.get(anchor), self.enter.get(block))
        else {
            return false;
        };
        anchor_enter != Self::UNREACHED
            && block_enter != Self::UNREACHED
            && anchor_enter <= block_enter
            && self.exit[block] <= self.exit[anchor]
    }
}

/// Refuse a rewrite unless the entry reaches `anchor` and `anchor` dominates
/// every block in `use_blocks`.
pub(crate) fn require_dominated_uses(
    dominance: &BlockDominance,
    function_index: usize,
    function: &SelectedFunction,
    anchor: usize,
    use_blocks: &[usize],
) -> Result<(), RuntimeSpillError> {
    if dominance.function != function_index || dominance.enter.len() != function.blocks.len() {
        return Err(RuntimeSpillError::SourceMismatch);
    }
    if !dominance.dominates(anchor, anchor)
        || use_blocks
            .iter()
            .any(|&block| !dominance.dominates(anchor, block))
    {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(())
}

pub(crate) struct RuntimeSpillDerivation<'source> {
    pub function: &'source SelectedFunction,
    /// Ascending, one entry per block that uses the victim.
    pub use_blocks: Vec<usize>,
    pub shared_reload: Vec<bool>,
    pub dedicated_tie_uses: Vec<BTreeSet<(usize, u16)>>,
    pub span_closes: Vec<Vec<usize>>,
    pub crossed_unit_write: bool,
    pub retained_uses: BTreeSet<(SelectedInstructionId, u16)>,
    pub victim: &'source VirtualRegister,
    pub lineage: VictimLineage,
    pub address_scalar_type: ScalarType,
    pub definitions: Vec<StorageDefinition>,
    pub assignment: slot::Assignment,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub first_instruction: u32,
    pub first_register: u32,
    pub address: &'source RegisterInstructionConstraint,
    pub load: &'source RegisterInstructionConstraint,
    pub store: &'source RegisterInstructionConstraint,
    pub carrier_class: RegisterClassId,
    pub bits_conversion: Option<BitsConversion<'source>>,
    pub width: SpillWidth,
}

pub(crate) fn derive_runtime_spill<'source>(
    source: &'source impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    budget: optimization_core::OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<RuntimeSpillDerivation<'source>, RuntimeSpillError> {
    use operation_evidence::provenance::ValueDefinitionSite;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        LocalStorageSlotId, SelectedBlockOrigin, SelectedCasePayloadTransport,
        SelectedInstructionKind, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
        SelectedSuccessorRole, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{EdgeId, IntegerSign, IntegerType, OperationId};
    use slot::{bits_transport, entry_definitions};
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeSpillError::SourceMismatch
        })?;
    let victim = function
        .virtual_register(register)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| RuntimeSpillError::UnsupportedValue)?;
    let entry_boundary = function.is_entry_register(victim);
    let (lineage, definition, block_index) = match victim.origin {
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (
                VictimLineage::Scalar(source_value),
                Some(instruction),
                block_index,
            )
        }
        VirtualRegisterOrigin::BlockParameter {
            source_value,
            block,
            parameter_index,
        } => {
            let block_index = function
                .block_index(block)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            if block == function.entry_block
                || !matches!(victim.definition_site,
                Some(ValueDefinitionSite::BlockParameter { block: semantic_block, position })
                    if semantic_block == function.blocks[block_index].source_block()
                        && position as usize == parameter_index)
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (VictimLineage::Scalar(source_value), None, block_index)
        }
        VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index,
        } => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if !matches!(victim.definition_site,
                Some(ValueDefinitionSite::FunctionParameter(position))
                    if position as usize == parameter_index)
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (VictimLineage::Scalar(source_value), None, block_index)
        }
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        } => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if victim.definition_site.is_some()
                || !function
                    .structural
                    .as_ref()
                    .and_then(|contract| contract.parameters.get(parameter_index))
                    .is_some_and(|parameter| {
                        parameter.semantic.place == place && parameter.target.place == place
                    })
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (
                VictimLineage::Structural {
                    place,
                    byte_offset: 0,
                },
                None,
                block_index,
            )
        }
        VirtualRegisterOrigin::AbiTransport { place, .. } if entry_boundary => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            (
                VictimLineage::Structural {
                    place,
                    byte_offset: 0,
                },
                None,
                block_index,
            )
        }
        VirtualRegisterOrigin::StructuralObservation {
            instruction,
            place,
            byte_offset,
        }
        | VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset,
        } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (
                VictimLineage::Structural { place, byte_offset },
                Some(instruction),
                block_index,
            )
        }
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (VictimLineage::Scratch, Some(instruction), block_index)
        }
        _ => return Err(RuntimeSpillError::UnsupportedValue),
    };
    // The spill width comes from the value's scalar type, never from its
    // register class: an `f64` in a vector register spills 8 bytes, a 128-bit
    // packed vector spills all 16. Scratch is admitted only as a whole packed
    // vector, the one scratch shape whose width the type states.
    let width = match victim.scalar_type {
        ScalarType::Callable(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_) => {
            Some(SpillWidth::Word)
        }
        ScalarType::Integer(integer) => match integer.bits() {
            Some(8 | 16 | 32 | 64) => Some(SpillWidth::Word),
            Some(128) => Some(SpillWidth::Packed128),
            _ => None,
        },
    };
    let Some(width) = width else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    let packed = width == SpillWidth::Packed128;
    if (lineage == VictimLineage::Scratch && !packed)
        || (victim.entry_fixed_view.is_some() && !entry_boundary)
        || !(matches!(
            victim.definition_site,
            Some(ValueDefinitionSite::FunctionParameter(_))
                | Some(ValueDefinitionSite::BlockParameter { .. })
                | Some(ValueDefinitionSite::Node { .. })
        ) || (victim.definition_site.is_none()
            && matches!(
                victim.origin,
                VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::AbiTransport { .. }
                    | VirtualRegisterOrigin::StructuralObservation { .. }
                    | VirtualRegisterOrigin::InstructionScratch { .. }
            )))
    {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    let private_slot = LocalStorageSlotId::Spill { register };
    if function
        .local_storage_slots
        .iter()
        .any(|storage| storage.id == private_slot)
    {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    let mut definitions = if let Some(instruction) = definition {
        vec![StorageDefinition {
            block_index,
            position: StoragePosition::AfterInstruction(instruction),
            register,
        }]
    } else if entry_boundary {
        entry_definitions(block_index, victim)
    } else {
        let VictimLineage::Scalar(source_value) = lineage else {
            return Err(RuntimeSpillError::UnsupportedValue);
        };
        parameter_definitions(function, block_index, victim, source_value)?
    };
    let mut redefinitions: Vec<BTreeSet<usize>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut usedef_writes: Vec<BTreeSet<usize>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut dedicated_tie_uses: Vec<BTreeSet<(usize, u16)>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut defined = definition.is_none();
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    let mut flexible_uses = vec![false; function.blocks.len()];
    let mut use_positions: Vec<slot::BlockUsePositions> = function
        .blocks
        .iter()
        .map(|_| slot::BlockUsePositions::default())
        .collect();
    let mut structural_uses: Vec<StructuralArgumentUse> = Vec::new();
    let is_frame_address = definition.is_some_and(|def_id| {
        function
            .blocks
            .instruction_index_in_block(block_index, def_id)
            .and_then(|idx| function.blocks[block_index].instructions.get(idx))
            .is_some_and(|inst| matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }))
    });
    let establishing: BTreeSet<(OperationId, PlaceId)> = if is_frame_address {
        definition
            .into_iter()
            .flat_map(|definition| {
                function.memory_accesses.iter().filter_map(move |access| {
                    match (access.origin, access.role) {
                        (
                            SelectedMemoryAccessOrigin::Operation(operation),
                            SelectedMemoryAccessRole::AddressLocal { .. },
                        ) if access.instruction == definition => Some((operation, access.place)),
                        _ => None,
                    }
                })
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    let established_stores: BTreeSet<SelectedInstructionId> = if establishing.is_empty() {
        BTreeSet::new()
    } else {
        function
            .memory_accesses
            .iter()
            .filter_map(|access| match (access.origin, access.role) {
                (
                    SelectedMemoryAccessOrigin::Operation(operation),
                    SelectedMemoryAccessRole::WritePlace,
                ) if establishing.contains(&(operation, access.place)) => Some(access.instruction),
                _ => None,
            })
            .collect()
    };
    let mut retained_uses = BTreeSet::new();
    for (current_block_index, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(current_block_index, register)
        {
            continue;
        }
        let previous_uses = uses;
        let (terminal, successors) = control(&block.terminator);
        for operand in &terminal.operands {
            if operand.virtual_register != register {
                continue;
            }
            match operand.access {
                RegisterOperandAccess::Use
                    if operand.tied_to.is_none()
                        && !operand.early_clobber
                        && operand.class == victim.class =>
                {
                    if terminal
                        .operands
                        .iter()
                        .any(|other| other.tied_to == Some(operand.operand))
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    if operand.fixed_view.is_none() {
                        flexible_uses[current_block_index] = true;
                    }
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                }
                _ => return Err(RuntimeSpillError::UnsupportedUse),
            }
        }
        for successor in successors.into_iter().flatten() {
            if packed
                && crate::allocation::rewrites::runtime_split::admission::names_structurally(
                    successor, register,
                )
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            for binding in &successor.bindings {
                let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register
                    && (definition.is_some() || successor.block != function.blocks[block_index].id)
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                if argument != register {
                    continue;
                }
                if lineage != VictimLineage::Scalar(binding.semantic.argument)
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                flexible_uses[current_block_index] = true;
                use_positions[current_block_index].end_of_block = true;
                uses = uses
                    .checked_add(1)
                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
            }
            for binding in &successor.structural_bindings {
                if matches!(binding.transport,
                    SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    }
                    | SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    } if argument == register)
                {
                    flexible_uses[current_block_index] = true;
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    continue;
                }
                let Some(byte_size) = stored_transport_size(binding.transport) else {
                    continue;
                };
                let SelectedStructuralTransport::WholeValue {
                    argument,
                    source_byte_offset,
                    ..
                } = binding.transport
                else {
                    continue;
                };
                if argument != register {
                    continue;
                }
                if successor.role != SelectedSuccessorRole::EdgeTransferContinuation
                    || !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
                        if Some(edge) == successor.psi_edge && target == successor.source_target)
                {
                    return Err(RuntimeSpillError::UnsupportedControlFlow);
                }
                if definition.is_none()
                    && !entry_boundary
                    && successor.block == function.blocks[block_index].id
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                structural_uses.push(StructuralArgumentUse {
                    block: current_block_index,
                    edge: successor
                        .psi_edge
                        .ok_or(RuntimeSpillError::UnsupportedControlFlow)?,
                    place: binding.semantic.argument.place,
                    source_byte_offset,
                    byte_size,
                    source_read_roles: binding.source_read_roles().collect(),
                    loads: Vec::new(),
                    dedicated_reload: false,
                });
            }
            if let Some(case) = &successor.structural_case {
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if parameter == register
                                && (definition.is_some()
                                    || successor.block != function.blocks[block_index].id)
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            if argument != register {
                                continue;
                            }
                            if packed
                                || payload.semantic.parameter.scalar_type.as_checking()
                                    != victim.scalar_type
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            if let VictimLineage::Structural { place, byte_offset } = lineage
                                && (case.source.place() != Some(place)
                                    || byte_offset != payload.semantic.field_byte_offset)
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            flexible_uses[current_block_index] = true;
                            use_positions[current_block_index].end_of_block = true;
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeSpillError::IdentityOverflow)?;
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == register =>
                        {
                            return Err(RuntimeSpillError::UnsupportedUse);
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some((start_idx, end_idx, has_interior)) = function
            .blocks
            .block_register_instruction_span_detail(current_block_index, register)
        {
            let mut visit_instruction =
                |instruction_index: usize,
                 instruction: &selected_instructions::SelectedInstruction|
                 -> Result<(), RuntimeSpillError> {
                    for operand in &instruction.operands {
                        if operand.virtual_register != register {
                            continue;
                        }
                        match operand.access {
                            RegisterOperandAccess::Def
                                if !defined
                                    && current_block_index == block_index
                                    && Some(instruction.id) == definition =>
                            {
                                defined = true;
                            }
                            RegisterOperandAccess::Def
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.class == victim.class =>
                            {
                                if redefinitions[current_block_index].insert(instruction_index) {
                                    definitions.push(StorageDefinition {
                                        block_index: current_block_index,
                                        position: StoragePosition::AfterInstruction(instruction.id),
                                        register,
                                    });
                                } else if usedef_writes[current_block_index]
                                    .contains(&instruction_index)
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                            }
                            RegisterOperandAccess::Use
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if established_stores.contains(&instruction.id) {
                                    if operand.operand != 0
                                        || !matches!(
                                            instruction.kind,
                                            SelectedInstructionKind::Store { .. }
                                                | SelectedInstructionKind::ZeroBytes
                                                | SelectedInstructionKind::PackedStore128 { .. }
                                                | SelectedInstructionKind::PackedStore64 { .. }
                                                | SelectedInstructionKind::PackedStore32 { .. }
                                        )
                                    {
                                        return Err(RuntimeSpillError::UnsupportedUse);
                                    }
                                    retained_uses.insert((instruction.id, operand.operand));
                                    continue;
                                }
                                let mut tied_writes = instruction
                                    .operands
                                    .iter()
                                    .filter(|other| other.tied_to == Some(operand.operand));
                                let tied = tied_writes.next();
                                if let Some(other) = tied
                                    && (other.access != RegisterOperandAccess::Def
                                        || other.virtual_register != register
                                        || tied_writes.next().is_some())
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                                if let Some(other) = tied
                                    && other.early_clobber
                                    && operand.fixed_view.is_none()
                                    && instruction.operands.iter().any(|co| {
                                        co.operand != operand.operand
                                            && co.virtual_register == register
                                            && matches!(
                                                co.access,
                                                RegisterOperandAccess::Use
                                                    | RegisterOperandAccess::UseDef
                                            )
                                            && co.fixed_view.is_none()
                                    })
                                {
                                    dedicated_tie_uses[current_block_index]
                                        .insert((instruction_index, operand.operand));
                                    let dedicated =
                                        &mut use_positions[current_block_index].dedicated;
                                    if dedicated.last() != Some(&instruction_index) {
                                        dedicated.push(instruction_index);
                                    }
                                }
                                use_positions[current_block_index].record_use(
                                    instruction_index,
                                    operand.fixed_view.is_some(),
                                    &mut flexible_uses[current_block_index],
                                );
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            RegisterOperandAccess::UseDef
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if established_stores.contains(&instruction.id)
                                    || instruction
                                        .operands
                                        .iter()
                                        .any(|other| other.tied_to == Some(operand.operand))
                                    || !redefinitions[current_block_index].insert(instruction_index)
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                                usedef_writes[current_block_index].insert(instruction_index);
                                definitions.push(StorageDefinition {
                                    block_index: current_block_index,
                                    position: StoragePosition::AfterUseDef {
                                        instruction: instruction.id,
                                        operand: operand.operand,
                                    },
                                    register,
                                });
                                use_positions[current_block_index].record_use(
                                    instruction_index,
                                    operand.fixed_view.is_some(),
                                    &mut flexible_uses[current_block_index],
                                );
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            _ => return Err(RuntimeSpillError::UnsupportedUse),
                        }
                    }
                    Ok(())
                };
            if !has_interior {
                visit_instruction(start_idx, &block.instructions[start_idx])?;
                if end_idx > start_idx {
                    visit_instruction(end_idx, &block.instructions[end_idx])?;
                }
            } else {
                for (offset, instruction) in
                    block.instructions[start_idx..=end_idx].iter().enumerate()
                {
                    visit_instruction(start_idx + offset, instruction)?;
                }
            }
        }
        if uses != previous_uses {
            use_blocks.push(current_block_index);
        }
    }
    if !defined || uses == 0 {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    let keys = environment.selected_keys();
    let address = environment
        .constraint(
            keys.frame_address
                .ok_or(RuntimeSpillError::ConstraintMismatch)?,
        )
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let (load_key, store_key) = match width {
        SpillWidth::Word => (
            keys.load64.ok_or(RuntimeSpillError::ConstraintMismatch)?,
            keys.store64.ok_or(RuntimeSpillError::ConstraintMismatch)?,
        ),
        // A target without 128-bit packed moves (aarch64 today) cannot spill
        // a packed vector; it never creates one either.
        SpillWidth::Packed128 => match (keys.packed_load_128, keys.packed_store_128) {
            (Some(load), Some(store)) => (load, store),
            _ => return Err(RuntimeSpillError::UnsupportedValue),
        },
    };
    let load = environment
        .constraint(load_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let store = environment
        .constraint(store_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    if !load.implicit_uses.is_empty() {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let carrier_class = address
        .operands
        .first()
        .map_or(Err(RuntimeSpillError::ConstraintMismatch), |operand| {
            Ok(operand.class)
        })?;
    if packed {
        packed_rows_fit(environment, victim, address, load, store, carrier_class)?;
    }
    for (row, accesses) in [
        (address, &[RegisterOperandAccess::Def][..]),
        (
            load,
            &[RegisterOperandAccess::Use, RegisterOperandAccess::Def][..],
        ),
        (
            store,
            if store.operands.len() == 2 {
                &[RegisterOperandAccess::Use, RegisterOperandAccess::Def][..]
            } else {
                &[RegisterOperandAccess::Use][..]
            },
        ),
    ] {
        if packed {
            break;
        }
        if row.operands.len() != accesses.len() || !row.implicit_defs.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
        for (ordinal, (operand, access)) in row.operands.iter().zip(accesses).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access != *access
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber != (row.key == store.key && ordinal == 1)
            {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        }
    }
    if !packed
        && [address, load, store]
            .iter()
            .flat_map(|row| row.operands.iter())
            .any(|operand| operand.class != carrier_class)
    {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let access_rows = [address, load, store];
    if access_rows.iter().any(|writer| {
        writer.clobbers.iter().any(|unit| {
            access_rows
                .iter()
                .any(|reader| reader.implicit_uses.contains(unit))
        })
    }) {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let bits_conversion = if packed || victim.class == carrier_class {
        None
    } else {
        Some(bits_transport(environment, victim, carrier_class)?)
    };
    // A packed store takes the slot address first, so it writes what
    // `FrameAddress` writes too.
    let reload_clobbers: Vec<RegisterUnitId> = address
        .clobbers
        .iter()
        .chain(&load.clobbers)
        .copied()
        .collect();
    let store_clobbers: Vec<RegisterUnitId> = if packed {
        address
            .clobbers
            .iter()
            .chain(&store.clobbers)
            .copied()
            .collect()
    } else {
        store.clobbers.clone()
    };
    let store_cost = if packed {
        3
    } else {
        (if bits_conversion.is_some() { 3 } else { 1 }) + store.operands.len() - 1
    };
    let function_scan = crate::allocation::rewrites::function_scan(function)
        .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let mut steps = crate::allocation::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total.checked_add(uses.checked_mul(if bits_conversion.is_some() { 6 } else { 4 })?)
        })
        .and_then(|total| {
            total.checked_add(
                structural_uses
                    .len()
                    .checked_mul(if bits_conversion.is_some() { 6 } else { 4 })?,
            )
        })
        .and_then(|total| total.checked_add(definitions.len().checked_mul(store_cost)?))
        .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
        .and_then(|total| total.checked_add(function_scan))
        .and_then(|total| {
            total.checked_add(if access_rows.iter().any(|row| !row.clobbers.is_empty()) {
                function_scan
            } else {
                0
            })
        })
        .and_then(|total| total.checked_add(function.memory_accesses.len().checked_mul(3)?))
        .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let charged =
        |steps: usize| u64::try_from(steps).map_err(|_| RuntimeSpillError::IdentityOverflow);
    let ceiling = crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
        .ok_or(RuntimeSpillError::IdentityOverflow)?
        .validation_steps();
    if charged(steps)? > ceiling {
        return Err(RuntimeSpillError::WorkBudgetExceeded);
    }
    require_dominated_uses(
        dominance,
        function_index,
        function,
        block_index,
        &use_blocks,
    )?;
    let first_instruction =
        next_instruction_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let first_register = next_register_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let any_flexible = flexible_uses.iter().any(|&flexible| flexible);
    let mut implicit_use_units = BTreeSet::new();
    let mut pinned_units = BTreeSet::new();
    let mut base_excluded_mask = 0u128;
    let mut can_use_unit_mask = false;
    if any_flexible {
        let model = environment.physical().model();
        can_use_unit_mask = model.views.iter().all(|v| {
            v.units
                .iter()
                .chain(&v.write_units)
                .all(|u| (u.0 as usize) < 128)
        });
        let mut units_mask = 0u128;
        let mut views_mask = 0u128;
        let mut seen_units = Vec::new();
        let mut seen_views = Vec::new();
        let mut mark_unit = |unit: RegisterUnitId| {
            let idx = usize::from(unit.0);
            if idx < 128 {
                units_mask |= 1u128 << idx;
            } else {
                if idx >= seen_units.len() {
                    seen_units.resize(idx + 1, false);
                }
                seen_units[idx] = true;
            }
        };
        let mut mark_view = |view: register_model::RegisterViewId| {
            let idx = usize::from(view.0);
            if idx < 128 {
                views_mask |= 1u128 << idx;
            } else {
                if idx >= seen_views.len() {
                    seen_views.resize(idx + 1, false);
                }
                seen_views[idx] = true;
            }
        };
        for register in &function.virtual_registers {
            if let Some(view) = register.entry_fixed_view {
                mark_view(view);
            } else if register.id.0 as usize >= 256 {
                for tail in &function.virtual_registers[register.id.0 as usize..] {
                    if let Some(view) = tail.entry_fixed_view {
                        mark_view(view);
                    }
                }
                break;
            }
        }
        let mut block_units_mask = 0u128;
        let mut block_views_mask = 0u128;
        for block_index in 0..function.blocks.len() {
            if let Some((implicit_mask, _, _, fixed_mask, has_high)) =
                function.blocks.block_unit_masks(block_index)
                && !has_high
            {
                block_units_mask |= implicit_mask as u128;
                block_views_mask |= fixed_mask as u128;
            } else if let Some((units, views)) = function
                .blocks
                .block_implicit_units_and_fixed_views(block_index)
            {
                for &unit in units {
                    mark_unit(unit);
                }
                for &view in views {
                    mark_view(view);
                }
            }
        }
        for &unit in address
            .implicit_uses
            .iter()
            .chain(&load.implicit_uses)
            .chain(&store.implicit_uses)
        {
            mark_unit(unit);
        }
        if let Some(conversion) = &bits_conversion {
            for &unit in conversion
                .to_bits
                .implicit_uses
                .iter()
                .chain(&conversion.from_bits.implicit_uses)
            {
                mark_unit(unit);
            }
        }
        units_mask |= block_units_mask;
        views_mask |= block_views_mask;
        can_use_unit_mask &= seen_units.is_empty();
        if can_use_unit_mask {
            let mut pinned_mask = 0u128;
            let mut vm = views_mask;
            while vm != 0 {
                let bit = vm.trailing_zeros() as usize;
                vm &= vm - 1;
                if let Some(view) = model.views.get(bit) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_mask |= 1u128 << u.0;
                    }
                }
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_mask |= 1u128 << u.0;
                    }
                }
            }
            let mut reserved_mask = 0u128;
            for &u in environment.reservations().reserved_units() {
                if (u.0 as usize) < 128 {
                    reserved_mask |= 1u128 << u.0;
                }
            }
            base_excluded_mask = units_mask | pinned_mask | reserved_mask;
        } else {
            let mut um = units_mask;
            while um != 0 {
                let bit = um.trailing_zeros() as u16;
                um &= um - 1;
                implicit_use_units.insert(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_units.iter().enumerate() {
                if seen && let Ok(id) = u16::try_from(idx) {
                    implicit_use_units.insert(RegisterUnitId(id));
                }
            }
            let mut pinned_mask = 0u128;
            let mut vm = views_mask;
            while vm != 0 {
                let bit = vm.trailing_zeros() as usize;
                vm &= vm - 1;
                if let Some(view) = model.views.get(bit) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        if (u.0 as usize) < 128 {
                            pinned_mask |= 1u128 << u.0;
                        } else {
                            pinned_units.insert(u);
                        }
                    }
                }
            }
            while pinned_mask != 0 {
                let bit = pinned_mask.trailing_zeros() as u16;
                pinned_mask &= pinned_mask - 1;
                pinned_units.insert(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_units.insert(u);
                    }
                }
            }
        }
    }
    let surviving_home_exists_mask = |excluded_mask: u128| -> bool {
        let physical = environment.physical().model();
        physical
            .classes
            .iter()
            .find(|row| row.id == victim.class)
            .is_some_and(|row| {
                row.views.iter().any(|view_id| {
                    physical
                        .views
                        .get(usize::from(view_id.0))
                        .is_some_and(|view| {
                            view.id == *view_id
                                && view.allocatable
                                && view
                                    .units
                                    .iter()
                                    .chain(&view.write_units)
                                    .all(|unit| (excluded_mask & (1u128 << unit.0)) == 0)
                        })
                })
            })
    };
    let empty_writes = BTreeSet::new();
    let base_surviving_home = any_flexible
        && if can_use_unit_mask {
            surviving_home_exists_mask(base_excluded_mask)
        } else {
            surviving_home_exists(
                environment,
                victim.class,
                &implicit_use_units,
                &pinned_units,
                &empty_writes,
            )
        };
    let shared_reload: Vec<bool> = flexible_uses
        .iter()
        .map(|&flexible| flexible && base_surviving_home)
        .collect();
    let mut crossed_unit_writes: Vec<BTreeSet<usize>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    if span_policy == RuntimeSpillSpanPolicy::UnitWriteCrossing {
        for &block_index in &use_blocks {
            if !shared_reload[block_index] {
                continue;
            }
            let block = &function.blocks[block_index];
            let has_structural = structural_uses
                .iter()
                .any(|pending| pending.block == block_index);
            let first_unpinned = use_positions[block_index].unpinned.first().copied();
            let last_unpinned = use_positions[block_index]
                .unpinned
                .iter()
                .next_back()
                .copied();
            let mut open = false;
            let mut written_mask = 0u128;
            let mut written = BTreeSet::new();
            if let Some(start_idx) = first_unpinned {
                for (offset, instruction) in block.instructions[start_idx..].iter().enumerate() {
                    let index = start_idx + offset;
                    if !has_structural && last_unpinned.is_none_or(|last| index >= last) {
                        break;
                    }
                    if use_positions[block_index]
                        .unpinned
                        .binary_search(&index)
                        .is_ok()
                    {
                        open = true;
                    }
                    if redefinitions[block_index].contains(&index) {
                        open = false;
                        written_mask = 0;
                        written.clear();
                        continue;
                    }
                    if instruction.clobbers.is_empty() && instruction.implicit_defs.is_empty()
                        || !open
                    {
                        continue;
                    }
                    if can_use_unit_mask
                        && instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                            .all(|u| (u.0 as usize) < 128)
                    {
                        let mut trial_mask = written_mask;
                        for &u in instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                        {
                            trial_mask |= 1u128 << u.0;
                        }
                        if surviving_home_exists_mask(base_excluded_mask | trial_mask) {
                            written_mask = trial_mask;
                            crossed_unit_writes[block_index].insert(index);
                        } else {
                            open = false;
                            written_mask = 0;
                        }
                    } else {
                        let mut trial = written.clone();
                        trial.extend(instruction.clobbers.iter().copied());
                        trial.extend(instruction.implicit_defs.iter().copied());
                        if surviving_home_exists(
                            environment,
                            victim.class,
                            &implicit_use_units,
                            &pinned_units,
                            &trial,
                        ) {
                            written = trial;
                            crossed_unit_writes[block_index].insert(index);
                        } else {
                            open = false;
                            written.clear();
                        }
                    }
                }
            }
        }
    }
    let crossed_unit_write = crossed_unit_writes.iter().any(|set| !set.is_empty());
    let mut span_closes: Vec<Vec<usize>> = vec![Vec::new(); function.blocks.len()];
    for &block_index in &use_blocks {
        if !shared_reload[block_index]
            && redefinitions[block_index].is_empty()
            && !structural_uses
                .iter()
                .any(|pending| pending.block == block_index)
        {
            continue;
        }
        if let Some(writers) = function.blocks.block_unit_writer_indices(block_index) {
            let crossed = &crossed_unit_writes[block_index];
            if redefinitions[block_index].is_empty() && crossed.is_empty() {
                span_closes[block_index] = writers.to_vec();
            } else {
                let mut closes: Vec<usize> = redefinitions[block_index].iter().copied().collect();
                if crossed.is_empty() {
                    closes.extend_from_slice(writers);
                } else {
                    for &index in writers {
                        if !crossed.contains(&index) {
                            closes.push(index);
                        }
                    }
                }
                closes.sort_unstable();
                closes.dedup();
                span_closes[block_index] = closes;
            }
        } else {
            let block = &function.blocks[block_index];
            span_closes[block_index] = block
                .instructions
                .iter()
                .enumerate()
                .filter_map(|(index, instruction)| {
                    (redefinitions[block_index].contains(&index)
                        || ((!instruction.clobbers.is_empty()
                            || !instruction.implicit_defs.is_empty())
                            && !crossed_unit_writes[block_index].contains(&index)))
                    .then_some(index)
                })
                .collect();
        }
    }
    if !structural_uses.is_empty() {
        let mut chunk_loads: std::collections::BTreeMap<
            (EdgeId, PlaceId),
            Vec<&selected_instructions::SelectedMemoryAccess>,
        > = std::collections::BTreeMap::new();
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessOrigin::Edge(edge) = access.origin
                && matches!(
                    access.role,
                    SelectedMemoryAccessRole::ReadPlace
                        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                )
            {
                chunk_loads
                    .entry((edge, access.place))
                    .or_default()
                    .push(access);
            }
        }
        for accesses in chunk_loads.values_mut() {
            accesses.sort_by_key(|access| access.byte_offset);
        }
        steps = structural_uses
            .iter()
            .try_fold(function_scan, |total, pending| {
                total.checked_add(
                    chunk_loads
                        .get(&(pending.edge, pending.place))
                        .map_or(0, Vec::len),
                )
            })
            .and_then(|walks| steps.checked_add(walks))
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
        if charged(steps)? > ceiling {
            return Err(RuntimeSpillError::WorkBudgetExceeded);
        }
        for pending in &mut structural_uses {
            if pending.byte_size == 0 {
                pending.dedicated_reload = true;
                use_positions[pending.block].end_of_block = true;
                continue;
            }
            let Some(accesses) = chunk_loads.get(&(pending.edge, pending.place)) else {
                return Err(RuntimeSpillError::UnsupportedUse);
            };
            let block = &function.blocks[pending.block];
            let mut positions = Vec::with_capacity(accesses.len());
            let mut read_instructions = Vec::with_capacity(accesses.len());
            let mut pinned = false;
            let mut offset = 0u32;
            for access in accesses.iter().filter(|access| {
                access.byte_offset >= pending.source_byte_offset
                    && access.byte_offset - pending.source_byte_offset < pending.byte_size
                    && pending.source_read_roles.contains(&access.role)
            }) {
                let Some(index) = function
                    .blocks
                    .instruction_index_in_block(pending.block, access.instruction)
                else {
                    continue;
                };
                let instruction = &block.instructions[index];
                if instruction.kind == SelectedInstructionKind::CopyBytes {
                    let Some(use_index) = snapshot_copy::source_use(
                        block,
                        index,
                        register,
                        pending.source_byte_offset,
                        pending.byte_size,
                        &mut steps,
                        ceiling,
                    )?
                    else {
                        continue;
                    };
                    let source_use = &block.instructions[use_index];
                    if read_instructions.contains(&access.instruction) {
                        continue;
                    }
                    if offset != 0
                        || access.byte_offset != pending.source_byte_offset
                        || access.byte_count != pending.byte_size
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    pinned |= source_use.operands[0].fixed_view.is_some();
                    positions.push(use_index);
                    pending.loads.push(source_use.id);
                    read_instructions.push(access.instruction);
                    offset = pending.byte_size;
                    continue;
                }
                if !instruction
                    .operands
                    .first()
                    .is_some_and(|operand| operand.virtual_register == register)
                {
                    continue;
                }
                if read_instructions.contains(&access.instruction) {
                    continue;
                }
                let Some(width) = next_chunk(pending.byte_size, offset) else {
                    return Err(RuntimeSpillError::UnsupportedUse);
                };
                let source_offset = pending
                    .source_byte_offset
                    .checked_add(offset)
                    .ok_or(RuntimeSpillError::UnsupportedUse)?;
                if access.byte_offset != source_offset || access.byte_count != u32::from(width) {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                let Some(index) = function
                    .blocks
                    .instruction_index_in_block(pending.block, access.instruction)
                else {
                    return Err(RuntimeSpillError::UnsupportedUse);
                };
                let instruction = &block.instructions[index];
                let expected_kind = match width {
                    8 => SelectedInstructionKind::Load64 {
                        byte_offset: source_offset,
                    },
                    4 => SelectedInstructionKind::Load32 {
                        byte_offset: source_offset,
                    },
                    2 => SelectedInstructionKind::Load16 {
                        byte_offset: source_offset,
                    },
                    _ => SelectedInstructionKind::Load8 {
                        byte_offset: source_offset,
                    },
                };
                let Some(address) = instruction.operands.first() else {
                    return Err(RuntimeSpillError::UnsupportedUse);
                };
                if instruction.kind != expected_kind
                    || address.virtual_register != register
                    || address.access != RegisterOperandAccess::Use
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                pinned |= address.fixed_view.is_some();
                positions.push(index);
                pending.loads.push(access.instruction);
                read_instructions.push(access.instruction);
                offset += u32::from(width);
            }
            if offset != pending.byte_size {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            let first = *positions.iter().min().unwrap();
            pending.dedicated_reload = span_closes[pending.block]
                .last()
                .is_some_and(|&last| last >= first)
                || (pending.loads.len() > 1 && (!shared_reload[pending.block] || pinned));
            if pending.dedicated_reload {
                use_positions[pending.block].end_of_block = true;
            }
        }
    }
    unit_effects::preserve_live_units(
        function_index,
        function,
        &definitions,
        &use_positions,
        &reload_clobbers,
        &store_clobbers,
    )?;
    // Shared slots hold 8 bytes, so a packed vector keeps a private slot.
    let reuse_slots = !packed
        && function
            .local_storage_slots
            .len()
            .checked_mul(function_scan)
            .and_then(|slot_scan| steps.checked_add(slot_scan))
            .map(charged)
            .transpose()?
            .is_some_and(|total| total <= ceiling);
    let assignment = slot::assign(
        function,
        register,
        &definitions,
        &use_positions,
        &shared_reload,
        &span_closes,
        reuse_slots,
    );
    Ok(RuntimeSpillDerivation {
        function,
        use_blocks,
        shared_reload,
        dedicated_tie_uses,
        span_closes,
        crossed_unit_write,
        retained_uses,
        victim,
        lineage,
        address_scalar_type: ScalarType::Integer(unsigned),
        definitions,
        assignment,
        structural_uses,
        first_instruction,
        first_register,
        address,
        load,
        store,
        carrier_class,
        bits_conversion,
        width,
    })
}

/// Check the rows a 16-byte spill uses: `FrameAddress` defines a pointer,
/// `PackedLoad128` reads 16 bytes through it into the victim's class and
/// `PackedStore128` writes 16 bytes from it. Every allocatable view of the
/// victim's class must be exactly 128 bits, so those 16 bytes are the whole
/// register: nothing is truncated and nothing wider is left behind.
fn packed_rows_fit(
    environment: &ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    address: &RegisterInstructionConstraint,
    load: &RegisterInstructionConstraint,
    store: &RegisterInstructionConstraint,
    pointer_class: RegisterClassId,
) -> Result<(), RuntimeSpillError> {
    use register_model::RegisterOperandAccess::{Def, Use};
    let physical = environment.physical().model();
    let class_views = physical
        .classes
        .iter()
        .find(|row| row.id == victim.class)
        .map(|row| row.views.as_slice())
        .unwrap_or_default();
    let whole_register = !class_views.is_empty()
        && class_views.iter().all(|view_id| {
            physical
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| view.id == *view_id && view.bits == 128)
        });
    if !whole_register {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    for (row, shape) in [
        (address, &[(Def, pointer_class)][..]),
        (load, &[(Use, pointer_class), (Def, victim.class)][..]),
        (store, &[(Use, pointer_class), (Use, victim.class)][..]),
    ] {
        if row.operands.len() != shape.len() || !row.implicit_defs.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
        for (ordinal, (operand, (access, class))) in row.operands.iter().zip(shape).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access != *access
                || operand.class != *class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        }
    }
    Ok(())
}

pub(crate) fn parameter_definitions(
    function: &SelectedFunction,
    destination: usize,
    victim: &VirtualRegister,
    source_value: ValueId,
) -> Result<Vec<StorageDefinition>, RuntimeSpillError> {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedCasePayloadTransport, SelectedSuccessorRole,
        SelectedTerminator, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use slot::physical_definition;
    let mut definitions = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for successor in control(&block.terminator).1.into_iter().flatten() {
            if successor.block != function.blocks[destination].id {
                continue;
            }
            if successor.role != SelectedSuccessorRole::EdgeTransferContinuation
                || !matches!(block.terminator, SelectedTerminator::Jump { .. })
                || !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
                    if Some(edge) == successor.psi_edge && target == successor.source_target)
            {
                return Err(RuntimeSpillError::UnsupportedControlFlow);
            }
            if let Some(case) = &successor.structural_case {
                let mut payloads = case
                    .payloads
                    .iter()
                    .filter(|payload| payload.semantic.parameter.value == source_value);
                if let Some(payload) = payloads.next() {
                    if payloads.next().is_some()
                        || successor
                            .bindings
                            .iter()
                            .any(|binding| binding.semantic.parameter == source_value)
                        || payload.semantic.parameter.scalar_type.as_checking()
                            != victim.scalar_type
                        || Some(payload.semantic.parameter.definition_site)
                            != victim.definition_site
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                        ..
                    } = payload.transport
                    else {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    };
                    if parameter != victim.id {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    let value = function
                        .virtual_register(argument)
                        .ok_or(RuntimeSpillError::UnsupportedValue)?;
                    if value.scalar_type != victim.scalar_type
                        || value.class != victim.class
                        || value.definition_site.is_some()
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let VirtualRegisterOrigin::StructuralObservation {
                        instruction,
                        place,
                        byte_offset,
                    } = value.origin
                    else {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    };
                    if case.source.place() != Some(place)
                        || byte_offset != payload.semantic.field_byte_offset
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let (owner, load) = physical_definition(function, argument)?;
                    let (byte_count, displacement) = match (
                        payload.semantic.parameter.scalar_type.as_checking(),
                        load.kind,
                    ) {
                        (
                            ScalarType::Integer(integer),
                            SelectedInstructionKind::Load32 { byte_offset },
                        ) if integer.bits() == Some(32) => (4, byte_offset),
                        (
                            ScalarType::Integer(integer),
                            SelectedInstructionKind::Load64 { byte_offset },
                        ) if integer.bits() == Some(64) => (8, byte_offset),
                        _ => return Err(RuntimeSpillError::UnsupportedValue),
                    };
                    if owner != block_index
                        || load.id != instruction
                        || !case_payload_address::case_payload_address_corresponds(
                            function,
                            block_index,
                            load,
                            case.source,
                            successor
                                .psi_edge
                                .ok_or(RuntimeSpillError::UnsupportedControlFlow)?,
                            byte_offset,
                            byte_count,
                            displacement,
                        )
                        || !load.operands.iter().any(|operand| {
                            operand.virtual_register == argument
                                && operand.access == RegisterOperandAccess::Def
                        })
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    definitions.push(StorageDefinition {
                        block_index,
                        position: StoragePosition::AfterInstruction(instruction),
                        register: argument,
                    });
                    continue;
                }
            }
            let mut bindings = successor.bindings.iter().filter(|binding| {
                matches!(binding.transport,
                SelectedValueTransport::Registers { parameter, .. } if parameter == victim.id)
            });
            let binding = bindings.next().ok_or(RuntimeSpillError::UnsupportedUse)?;
            if bindings.next().is_some()
                || binding.semantic.parameter != source_value
                || binding.semantic.scalar_type != victim.scalar_type
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            let SelectedValueTransport::Registers { argument, .. } = binding.transport else {
                return Err(RuntimeSpillError::UnsupportedUse);
            };
            let value = function
                .virtual_register(argument)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            if value.scalar_type != victim.scalar_type || value.class != victim.class {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            let VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value: argument_value,
            } = value.origin
            else {
                return Err(RuntimeSpillError::UnsupportedValue);
            };
            if argument_value != binding.semantic.argument {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            let (owner, definition) = physical_definition(function, argument)?;
            if owner != block_index
                || definition.id != instruction
                || !definition.operands.iter().any(|operand| {
                    operand.virtual_register == argument
                        && operand.access == RegisterOperandAccess::Def
                })
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            definitions.push(StorageDefinition {
                block_index,
                position: StoragePosition::AfterInstruction(instruction),
                register: argument,
            });
        }
    }
    if definitions.is_empty() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(definitions)
}
