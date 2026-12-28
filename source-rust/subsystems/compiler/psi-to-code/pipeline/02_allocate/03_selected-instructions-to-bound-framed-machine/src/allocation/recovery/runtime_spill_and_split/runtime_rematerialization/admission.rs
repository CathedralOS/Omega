// Validates whether a virtual register can be rematerialized before its uses and constructs the per-use regeneration template.

#![deny(clippy::wildcard_enum_match_arm)]

use operation_evidence::provenance::ValueDefinitionSite;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, RematerializationClass, SelectedCasePayloadTransport,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    SelectedStructuralTransport, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{OperationId, PlaceId, ScalarType, ValueId};

use super::RuntimeRematerializationError;
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::{
    BlockDominance, control, next_instruction_id, next_register_id, require_dominated_uses,
    resident_whole_value, slot::BlockUsePositions, unit_effects,
};
use crate::allocation::rewrites::selected_operands::selected_operand;

/// Function-wide lookup index shared across every candidate in one
/// `rematerialize_local_batch` pass, avoiding repeated O(M) memory-access
/// scans and O(N) instruction/register scans per candidate.
pub(crate) struct BatchAdmitContext {
    inst_accesses: arena::CsrTable<u32>, // Indices into `function.memory_accesses` grouped by `SelectedInstructionId.0`.
    op_writes: Vec<(OperationId, PlaceId, u32)>, // Sorted `(operation, place, access_idx)` for O(log M) `WritePlace` lookup.
    written_places: selected_instructions::scratch::SortedScratchSet<PlaceId>, // Sorted dedup set of places with any write memory access role.
    base_scan: usize, // Precomputed `rewrite_scan` step cost shared across the batch.
    budget_limit: u64, // Validation-step ceiling from `required_rewrite_budget`.
    first_instruction: u32, // First fresh `SelectedInstructionId` available for the batch.
    first_register: u32, // First fresh `VirtualRegisterId` available for the batch.
}

impl BatchAdmitContext {
    pub(crate) fn build(
        plan: &selected_instructions::SelectedInstructionPlan,
        function: &SelectedFunction,
        budget: OptimizationWorkBudget,
    ) -> Option<Self> {
        let base_scan = crate::allocation::rewrites::rewrite_scan(plan, function)?;
        let budget_limit =
            crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)?
                .validation_steps();
        let first_instruction = next_instruction_id(function)?;
        let first_register = next_register_id(function)?;

        if function.memory_accesses.is_empty() {
            let inst_accesses = arena::CsrBuilder::new(0)
                .start_fill::<u32>()
                .ok()?
                .finish()
                .ok()?;
            return Some(Self {
                inst_accesses,
                op_writes: Vec::new(),
                written_places: selected_instructions::scratch::SortedScratchSet::new(),
                base_scan,
                budget_limit,
                first_instruction,
                first_register,
            });
        }
        let mut max_instruction = 0u32;
        let mut write_count = 0usize;
        let mut written_places_buf = Vec::new();
        for access in &function.memory_accesses {
            let next_inst = access.instruction.0.checked_add(1)?;
            if next_inst > max_instruction {
                max_instruction = next_inst;
            }
            if is_write_memory_access_role(access.role) {
                written_places_buf.push(access.place);
                if access.role == SelectedMemoryAccessRole::WritePlace
                    && matches!(access.origin, SelectedMemoryAccessOrigin::Operation(_))
                {
                    write_count += 1;
                }
            }
        }
        let mut written_places = selected_instructions::scratch::SortedScratchSet::new();
        written_places.reset_from(written_places_buf);
        let mut instruction_builder = arena::CsrBuilder::new(max_instruction);
        let mut op_writes = Vec::with_capacity(write_count);
        for (access_index, access) in function.memory_accesses.iter().enumerate() {
            instruction_builder.count(access.instruction.0).ok()?;
            if access.role == SelectedMemoryAccessRole::WritePlace
                && let SelectedMemoryAccessOrigin::Operation(operation) = access.origin
            {
                op_writes.push((operation, access.place, access_index as u32));
            }
        }
        let mut instruction_fill = instruction_builder.start_fill::<u32>().ok()?;
        for (access_index, access) in function.memory_accesses.iter().enumerate() {
            instruction_fill
                .push(access.instruction.0, access_index as u32)
                .ok()?;
        }
        let inst_accesses = instruction_fill.finish().ok()?;
        if !op_writes.is_sorted_by_key(|&(operation, place, _)| (operation, place)) {
            op_writes.sort_unstable_by_key(|&(operation, place, _)| (operation, place));
        }

        Some(Self {
            inst_accesses,
            op_writes,
            written_places,
            base_scan,
            budget_limit,
            first_instruction,
            first_register,
        })
    }

    #[inline]
    fn is_place_written(&self, place: PlaceId) -> bool {
        self.written_places.contains(&place)
    }

    fn accesses_for_instruction(&self, instruction: SelectedInstructionId) -> &[u32] {
        self.inst_accesses.get(instruction.0).unwrap_or(&[])
    }

    fn operation_writes(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> &[(OperationId, PlaceId, u32)] {
        let start = self
            .op_writes
            .partition_point(|&(entry_operation, entry_place, _)| {
                (entry_operation, entry_place) < (operation, place)
            });
        let mut end = start;
        while end < self.op_writes.len()
            && self.op_writes[end].0 == operation
            && self.op_writes[end].1 == place
        {
            end += 1;
        }
        &self.op_writes[start..end]
    }
}

/// What each regenerated register restates. A `MaterializeI64` result
/// names the Psi value it carries; a `FrameAddress` result may instead be
/// selection scratch that names only its defining instruction.
#[derive(Clone, Copy)]
pub(crate) enum Lineage {
    Value(ValueId),
    Scratch,
    AbiTransport { place: PlaceId, byte_offset: u32 },
}

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    pub use_blocks: Vec<usize>, // Strictly ascending block indices that have at least one rewritten use.
    pub body_use: Option<(usize, usize)>, // Instruction and operand indices, meaningful for a single body use.
    pub uses: usize, // Total rewritten use count across `use_blocks` (always >= 1).
    pub initializer: Option<SelectedInstructionId>, // Operation-backed store that initializes a local-batch address and must keep the original register.
    pub victim: &'source VirtualRegister,
    pub lineage: Lineage,
    pub kind: SelectedInstructionKind, // Definition instruction kind regenerated before each use.
    pub operands: &'source selected_instructions::SelectedOperands, // Verified inputs followed by a single output.
    pub provenance: SelectedInstructionProvenance,
    pub first_instruction: u32, // Starting fresh `SelectedInstructionId`.
    pub first_register: u32,    // Starting fresh `VirtualRegisterId`.
    pub row: &'source RegisterInstructionConstraint,
    pub clobbers_live_units: bool, // False for x86-64 `FrameAddress` when `slot.alignment <= 16` (`lea` does not touch `RFLAGS`).
}

pub(crate) struct BatchAdmitState<'a> {
    pub(crate) context: &'a BatchAdmitContext,
    pub(crate) uses: &'a mut [BlockUsePositions],
}

struct BatchAdmitTarget<'a> {
    pending_constants: usize,
    context: Option<&'a BatchAdmitContext>,
    uses: Option<&'a mut [BlockUsePositions]>,
}

pub(crate) fn admit_with_context<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
    pending_constants: usize,
    context: Option<&BatchAdmitContext>,
) -> Result<Admission<'source>, RuntimeRematerializationError> {
    admit_inner(
        source,
        function_index,
        register,
        environment,
        budget,
        dominance,
        BatchAdmitTarget {
            context,
            uses: None,
            pending_constants,
        },
    )
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
    pending_constants: usize,
) -> Result<Admission<'source>, RuntimeRematerializationError> {
    admit_with_context(
        source,
        function_index,
        register,
        environment,
        budget,
        dominance,
        pending_constants,
        None,
    )
}

pub(crate) fn admit_in_batch<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
    batch: BatchAdmitState<'_>,
) -> Result<Admission<'source>, RuntimeRematerializationError> {
    admit_inner(
        source,
        function_index,
        register,
        environment,
        budget,
        dominance,
        BatchAdmitTarget {
            context: Some(batch.context),
            uses: Some(batch.uses),
            pending_constants: 0,
        },
    )
}

/// Only encodings that preserve flags for every legal assignment, including
/// when the destination aliases an input. For example, a shift by one can
/// become SHL instead of LEA after coloring and must stay out of this list.
pub(crate) fn x86_scalar_input_count(
    architecture: target::Architecture,
    kind: SelectedInstructionKind,
) -> Option<usize> {
    use SelectedInstructionKind as Kind;
    if architecture != target::Architecture::X86_64 {
        return None;
    }
    if matches!(
        kind,
        Kind::AddShiftedLeftI64 { shift: 1..=3 } | Kind::ByteViewAddress | Kind::WrappingAddI64
    ) {
        return Some(2);
    }
    let extension = matches!(
        kind,
        Kind::ZeroExtendU8
            | Kind::ZeroExtendU16
            | Kind::ZeroExtendU32
            | Kind::SignExtendI8
            | Kind::SignExtendI16
            | Kind::SignExtendI32
    );
    let subtract = matches!(
        kind,
        Kind::WrappingSubtractI64Immediate {
            immediate: semantic_vocabulary::IntegerValue::Unsigned(value)
        } if value <= i32::MAX as u128
    );
    (extension || subtract || super::single_lea_offset(architecture, kind)).then_some(1)
}

fn admit_inner<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
    batch: BatchAdmitTarget<'_>,
) -> Result<Admission<'source>, RuntimeRematerializationError> {
    let BatchAdmitTarget {
        context: batch_ctx,
        uses: batch_uses,
        pending_constants,
    } = batch;
    let local_batch = batch_uses.is_some();
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeRematerializationError::SourceMismatch
        })?;
    let victim = function
        .virtual_register(register)
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let (definition, lineage) = match victim.origin {
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => (instruction, Lineage::Value(source_value)),
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            (instruction, Lineage::Scratch)
        }
        VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset,
        } => (instruction, Lineage::AbiTransport { place, byte_offset }),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {
            return Err(RuntimeRematerializationError::UnsupportedValue);
        }
    };
    if victim.entry_fixed_view.is_some() {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let block_index = function
        .blocks
        .instruction_block(definition)
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let defined_instruction = function
        .blocks
        .instruction_index_in_block(block_index, definition)
        .and_then(|inst_index| function.blocks[block_index].instructions.get(inst_index))
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let keys = environment.selected_keys_ref();
    let mut initializer = None;
    let mut input_count = 0;
    let abi_stack_alignment_bytes = 16u16;
    let mut frame_address_alignment_is_one = false;
    let valid_pure_lineage = || match lineage {
        Lineage::Value(_) => matches!(
            victim.definition_site,
            None | Some(ValueDefinitionSite::FunctionParameter(_))
                | Some(ValueDefinitionSite::BlockParameter { .. })
                | Some(ValueDefinitionSite::TransportParameter { .. })
                | Some(ValueDefinitionSite::Node { .. })
        ),
        Lineage::AbiTransport { .. } | Lineage::Scratch => victim.definition_site.is_none(),
    };
    let has_memory_access = || match batch_ctx {
        Some(context) => !context.accesses_for_instruction(definition).is_empty(),
        None => function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == definition),
    };
    let remat_class = defined_instruction.kind.rematerialization_class();
    let is_pure_constant = defined_instruction
        .kind
        .is_pure_constant_rematerialization();
    let scalar_inputs =
        x86_scalar_input_count(environment.target().architecture, defined_instruction.kind);
    let row_key = match remat_class {
        RematerializationClass::MaterializeI64 => {
            let scalar_payload = match victim.scalar_type {
                ScalarType::Callable(_) | ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => {
                    true
                }
                ScalarType::Integer(integer) => {
                    matches!(integer.bits(), Some(1..=64))
                }
            };
            if !valid_pure_lineage()
                || !scalar_payload
                || !function.blocks.has_materialize_definition(register)
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.materialize_i64
        }
        RematerializationClass::MaterializeScalarFloatImmediate => {
            if !valid_pure_lineage()
                || !matches!(victim.scalar_type, ScalarType::IeeeFloat(_))
                || !function.blocks.has_materialize_definition(register)
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.materialize_scalar_float_immediate
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::PackedMaterializeZero => {
            if !valid_pure_lineage()
                || !function.blocks.has_materialize_definition(register)
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.packed_materialize_zero
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::PackedMaterializeZero256 => {
            if !valid_pure_lineage()
                || !function.blocks.has_materialize_definition(register)
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.packed_materialize_zero_256
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::PackedMaterializeZero512 => {
            if !valid_pure_lineage()
                || !function.blocks.has_materialize_definition(register)
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.packed_materialize_zero_512
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::LocalFrameAddress => {
            let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } = defined_instruction.kind
            else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            frame_address_alignment_is_one = function
                .contracts
                .local_storage_slots
                .iter()
                .find(|entry| entry.id == slot)
                .is_some_and(|entry| entry.alignment <= abi_stack_alignment_bytes);
            // A frame address is the frame base plus a constant, and the
            // frame is fixed for the whole body: encoding admission resolves
            // every `FrameAddress` of a slot to one displacement, wherever
            // it sits (`frame_address::resolve`). Keep the original block
            // address and its unique evidence row. Copies at uses compute
            // the same address without creating another establishment.
            if !matches!(victim.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(64))
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            let mut check_access = |access: &selected_instructions::SelectedMemoryAccess| -> Result<(), RuntimeRematerializationError> {
                if !matches!((lineage, access.role),
                    (Lineage::AbiTransport { place, byte_offset: offset }, SelectedMemoryAccessRole::AddressLocal { slot: established })
                    if place == access.place && offset == access.byte_offset && offset == byte_offset && established == slot)
                {
                    return Err(RuntimeRematerializationError::UnsupportedValue);
                }
                match access.origin {
                    SelectedMemoryAccessOrigin::Block(_) => {}
                    SelectedMemoryAccessOrigin::Operation(operation)
                        if local_batch
                            && initializer.is_none()
                            && byte_offset == 0
                            && slot
                                == (LocalStorageSlotId::Structural {
                                    operation,
                                    place: access.place,
                                }) =>
                    {
                        let write = if let Some(context) = batch_ctx {
                            let matching = context.operation_writes(operation, access.place);
                            let [(_, _, write_idx)] = matching else {
                                return Err(RuntimeRematerializationError::UnsupportedValue);
                            };
                            &function.memory_accesses[*write_idx as usize]
                        } else {
                            let mut writes = function.memory_accesses.iter().filter(|write| {
                                write.origin == access.origin
                                    && write.role == SelectedMemoryAccessRole::WritePlace
                                    && write.place == access.place
                            });
                            let write = writes
                                .next()
                                .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
                            if writes.next().is_some() {
                                return Err(RuntimeRematerializationError::UnsupportedValue);
                            }
                            write
                        };
                        if write.byte_offset != 0 || write.byte_count != access.byte_count {
                            return Err(RuntimeRematerializationError::UnsupportedValue);
                        }
                        let position = function
                            .blocks
                            .instruction_index_in_block(block_index, write.instruction)
                            .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
                        let store = &function.blocks[block_index].instructions[position];
                        if !matches!(store.kind, SelectedInstructionKind::Store { byte_offset: 0, byte_size } if u32::from(byte_size) == write.byte_count)
                            || !store.operands.first().is_some_and(|operand| {
                                operand.operand == 0
                                    && operand.virtual_register == register
                                    && operand.access == RegisterOperandAccess::Use
                            })
                        {
                            return Err(RuntimeRematerializationError::UnsupportedValue);
                        }
                        initializer = Some(write.instruction);
                    }
                    SelectedMemoryAccessOrigin::Operation(_)
                    | SelectedMemoryAccessOrigin::Edge(_) => {
                        return Err(RuntimeRematerializationError::UnsupportedValue);
                    }
                }
                Ok(())
            };
            if let Some(context) = batch_ctx {
                for &access_idx in context.accesses_for_instruction(definition) {
                    check_access(&function.memory_accesses[access_idx as usize])?;
                }
            } else {
                for access in function
                    .memory_accesses
                    .iter()
                    .filter(|access| access.instruction == definition)
                {
                    check_access(access)?;
                }
            }
            keys.frame_address
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::IncomingFrameAddress => {
            if local_batch
                || !valid_pure_lineage()
                || !matches!(victim.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(64))
                || has_memory_access()
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            frame_address_alignment_is_one = true;
            keys.frame_address
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::ByteLiteralImageAddress => {
            if local_batch || !valid_pure_lineage() || has_memory_access() {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.byte_literal_image_address
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::IncomingFrameLoad => {
            if local_batch || !valid_pure_lineage() || has_memory_access() {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            frame_address_alignment_is_one = true;
            let incoming_key = if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            ) {
                keys.load64_frame
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::Load32Frame {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            ) {
                keys.load32_frame
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::Load16Frame {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            ) {
                keys.load16_frame
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::Load8Frame {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            ) {
                keys.load8_frame
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::LoadFloat64Frame {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            ) {
                keys.load_float64_frame
            } else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            incoming_key.ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::PackedBroadcastGpr => {
            let [scalar, _] = defined_instruction.operands.as_slice() else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            if local_batch
                || !valid_pure_lineage()
                || has_memory_access()
                || !function
                    .virtual_register(scalar.virtual_register)
                    .is_some_and(|source| {
                        source.entry_fixed_view.is_none()
                            && (!function.is_entry_register(source)
                                || matches!(
                                    source.origin,
                                    VirtualRegisterOrigin::EntryParameter { .. }
                                ))
                            && stable_input(function, source, block_index, definition, dominance)
                    })
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            input_count = 1;
            // Wide GPR broadcasts use the corresponding GPR-to-vector load row.
            let key = if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedBroadcastGpr512 { .. }
            ) {
                keys.packed_load_512
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedBroadcastGpr256 { .. }
            ) {
                keys.packed_load_256
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedBroadcastGpr { .. }
            ) {
                keys.packed_broadcast_gpr
            } else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            key.ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::ReadOnlyPackedLoad => {
            if local_batch || !valid_pure_lineage() {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            let [base_op, def_op] = defined_instruction.operands.as_slice() else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            if base_op.access != RegisterOperandAccess::Use
                || base_op.fixed_view.is_some()
                || base_op.tied_to.is_some()
                || base_op.early_clobber
                || def_op.virtual_register != register
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            let base_register = base_op.virtual_register;
            if !is_provably_readonly_single_def_base(
                function,
                base_register,
                block_index,
                dominance,
                definition,
                batch_ctx,
            ) {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            input_count = 1;
            let load_key = if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedLoad512 { .. }
            ) {
                keys.packed_load_512
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedLoad256 { .. }
            ) {
                keys.packed_load_256
            } else if matches!(
                defined_instruction.kind,
                SelectedInstructionKind::PackedLoad128 { .. }
            ) {
                keys.packed_load_128
            } else {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            };
            load_key.ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        RematerializationClass::None => {
            input_count = scalar_inputs.ok_or(RuntimeRematerializationError::UnsupportedValue)?;
            if local_batch || !valid_pure_lineage() || has_memory_access() {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.for_semantic(selected_instructions::instructions::machine_semantic_kind(
                defined_instruction.kind,
            ))
            .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
    };
    if local_batch && initializer.is_none() {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let row = environment
        .constraint(row_key)
        .ok_or(RuntimeRematerializationError::ConstraintMismatch)?;
    let (row_operand, input_rows) = row
        .operands
        .as_slice()
        .split_last()
        .ok_or(RuntimeRematerializationError::ConstraintMismatch)?;
    if input_rows.len() != input_count
        || input_rows.iter().any(|input| {
            input.access != RegisterOperandAccess::Use
                || input.fixed_view.is_some()
                || input.tied_to.is_some()
                || input.early_clobber
        })
    {
        return Err(RuntimeRematerializationError::ConstraintMismatch);
    }
    let (def_operand, inputs) = defined_instruction
        .operands
        .as_slice()
        .split_last()
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    if defined_instruction.constraint != row.key
        || defined_instruction.implicit_uses != row.implicit_uses
        || defined_instruction.implicit_defs != row.implicit_defs
        || defined_instruction.clobbers != row.clobbers
        || inputs.len() != input_count
        || inputs.iter().zip(input_rows).any(|(input, constraint)| {
            *input != selected_operand(constraint, input.virtual_register)
        })
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    // No allocated value may live in a unit the definition reads, so every
    // copy reads what the original read (the stack pointer).
    let physical = environment.physical().model();
    let reads_only_fixed_units = row.implicit_uses.iter().all(|unit| {
        !physical.views.iter().any(|view| {
            view.allocatable && (view.units.contains(unit) || view.write_units.contains(unit))
        })
    });
    if !row.implicit_defs.is_empty()
        || !reads_only_fixed_units
        || (local_batch
            && row
                .implicit_uses
                .iter()
                .any(|unit| row.clobbers.contains(unit)))
        || ((is_pure_constant || scalar_inputs.is_some())
            && (!row.implicit_uses.is_empty() || !row.clobbers.is_empty()))
        || row_operand.access != RegisterOperandAccess::Def
        || row_operand.class != victim.class
        || row_operand.fixed_view.is_some()
        || row_operand.tied_to.is_some()
        || row_operand.early_clobber
    {
        return Err(RuntimeRematerializationError::ConstraintMismatch);
    }
    if *def_operand != selected_operand(row_operand, register)
        || matches!(victim.origin, VirtualRegisterOrigin::InstructionScratch { operand, .. }
            if operand != def_operand.operand)
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let mut defined = false;
    let mut body_use = None;
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    // Where copies go, for the clobber check: before each using
    // instruction and before a using terminator.
    // On x86-64, `FrameAddress` with `alignment_bytes == 1` (`slot.alignment <= 16`)
    // encodes as `lea` and does not modify `RFLAGS`; only `alignment_bytes != 1`
    // emits alignment arithmetic that clobbers `condition_flags`.
    let clobbers_live_units = !row.clobbers.is_empty()
        && !(environment.target().architecture == target::Architecture::X86_64
            && frame_address_alignment_is_one
            && physical
                .view_named("condition_flags")
                .is_some_and(|flags| row.clobbers.iter().all(|unit| flags.units.contains(unit))));
    // Non-constant rematerialization retains `defined_instruction` and clones
    // `defined_instruction.provenance` onto each regenerated copy when
    // `initializer.is_none()`; refuse before scanning all blocks if that would
    // duplicate `WorkSettlement` entries or obligations.
    if !is_pure_constant
        && initializer.is_none()
        && (!defined_instruction.provenance.work.is_empty()
            || defined_instruction.provenance.has_any_obligations())
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let track_positions = clobbers_live_units;
    let mut use_positions: Vec<BlockUsePositions> = Vec::new();
    if track_positions {
        use_positions.resize_with(function.blocks.len(), BlockUsePositions::default);
    }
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
            if local_batch {
                return Err(RuntimeRematerializationError::UnsupportedUse);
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
                        return Err(RuntimeRematerializationError::UnsupportedUse);
                    }
                    if track_positions {
                        use_positions[current_block_index].end_of_block = true;
                    }
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                }
                RegisterOperandAccess::Use
                | RegisterOperandAccess::Def
                | RegisterOperandAccess::UseDef => {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
            }
        }
        let mut retains_edge_address = false;
        for successor in successors.into_iter().flatten() {
            for binding in &successor.bindings {
                let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
                if argument != register {
                    continue;
                }
                if local_batch
                    || !matches!(lineage, Lineage::Value(source_value) if source_value == binding.semantic.argument)
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
                if track_positions {
                    use_positions[current_block_index].end_of_block = true;
                }
                uses = uses
                    .checked_add(1)
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
            }
            if successor.structural_bindings.iter().any(|binding| {
                // Selection elides the descriptor copy on a self-transfer.
                // The edge still records its source pointer. Leave that evidence
                // on its original definition and shorten only executable uses.
                if let SelectedStructuralTransport::WholeValue { argument, .. } = binding.transport
                    && argument == register
                    && successor.role
                        == selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
                    && resident_whole_value(defined_instruction.kind, binding.transport)
                {
                    retains_edge_address = true;
                    return false;
                }
                matches!(binding.transport,
                SelectedStructuralTransport::WholeValue { argument, .. }
                | SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                }
                | SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                } if argument == register)
            }) {
                return Err(RuntimeRematerializationError::UnsupportedUse);
            }
            if let Some(case) = &successor.structural_case {
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == register
                ) {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if parameter == register {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if argument != register {
                                continue;
                            }
                            if local_batch
                                || payload.semantic.parameter.scalar_type.as_checking()
                                    != victim.scalar_type
                            {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if track_positions {
                                use_positions[current_block_index].end_of_block = true;
                            }
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == register =>
                        {
                            return Err(RuntimeRematerializationError::UnsupportedUse);
                        }
                        SelectedCasePayloadTransport::Unmaterialized { .. }
                        | SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
        // Scalar recipes handle instruction reads only. An outgoing argument
        // or a terminator use would need a separate proof of input liveness.
        if scalar_inputs.is_some() && uses != previous_uses {
            return Err(RuntimeRematerializationError::UnsupportedUse);
        }
        if let Some((start_idx, end_idx)) = function
            .blocks
            .block_register_instruction_span(current_block_index, register)
        {
            for (offset, instruction) in block.instructions[start_idx..=end_idx].iter().enumerate()
            {
                for (operand_index, operand) in instruction.operands.iter().enumerate() {
                    if operand.virtual_register != register {
                        continue;
                    }
                    if retains_edge_address {
                        return Err(RuntimeRematerializationError::UnsupportedUse);
                    }
                    match operand.access {
                        RegisterOperandAccess::Def
                            if !defined
                                && current_block_index == block_index
                                && instruction.id == definition =>
                        {
                            defined = true;
                        }
                        RegisterOperandAccess::Use
                            if (defined || current_block_index != block_index)
                                && instruction.id != definition
                                && operand.tied_to.is_none()
                                && !operand.early_clobber
                                && operand.class == victim.class =>
                        {
                            if instruction
                                .operands
                                .iter()
                                .any(|other| other.tied_to == Some(operand.operand))
                            {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if Some(instruction.id) == initializer {
                                if operand.operand != 0 {
                                    return Err(RuntimeRematerializationError::UnsupportedUse);
                                }
                                continue;
                            }
                            // Foreign-call bindings retain a separate producer identity.
                            if scalar_inputs.is_some()
                                && matches!(
                                    instruction.kind,
                                    SelectedInstructionKind::NormalizedForeignCall { .. }
                                )
                            {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            body_use = Some((start_idx + offset, operand_index));
                            if local_batch && operand.fixed_view.is_some() {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if track_positions {
                                let recorded = if operand.fixed_view.is_some() {
                                    &mut use_positions[current_block_index].pinned
                                } else {
                                    &mut use_positions[current_block_index].unpinned
                                };
                                if recorded.last() != Some(&(start_idx + offset)) {
                                    recorded.push(start_idx + offset);
                                }
                            }
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        }
                        RegisterOperandAccess::Def
                        | RegisterOperandAccess::Use
                        | RegisterOperandAccess::UseDef => {
                            return Err(RuntimeRematerializationError::UnsupportedUse);
                        }
                    }
                }
            }
        }
        if uses != previous_uses {
            if scalar_inputs.is_some() {
                let (last_use, _) =
                    body_use.ok_or(RuntimeRematerializationError::UnsupportedUse)?;
                if !inputs.iter().all(|input| {
                    read_at_or_after(
                        function,
                        current_block_index,
                        last_use,
                        input.virtual_register,
                    )
                }) {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
            }
            use_blocks.push(current_block_index);
        }
    }
    if !defined || uses == 0 {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    // Rebuilding a fresh copy immediately before its only consumer makes
    // no progress, even when the consumer reads that copy more than once.
    if !inputs.is_empty()
        && (scalar_inputs.is_some() || uses == 1)
        && use_blocks.as_slice() == [block_index]
        && function
            .blocks
            .instruction_index_in_block(block_index, definition)
            .is_some_and(|position| {
                let last_use = body_use.map_or(
                    function.blocks[block_index].instructions.len(),
                    |(position, _)| position,
                );
                last_use == position + 1
            })
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    if scalar_inputs.is_some() {
        for (position, input) in inputs.iter().enumerate() {
            if inputs[..position]
                .iter()
                .any(|previous| previous.virtual_register == input.virtual_register)
            {
                continue;
            }
            if input.virtual_register == register
                || !function
                    .virtual_register(input.virtual_register)
                    .is_some_and(|source| {
                        source.class == input.class
                            && stable_input(function, source, block_index, definition, dominance)
                    })
            {
                return Err(RuntimeRematerializationError::UnsupportedUse);
            }
        }
    }
    let base_scan = match batch_ctx {
        Some(context) => context.base_scan,
        None => crate::allocation::rewrites::rewrite_scan(plan, function)
            .ok_or(RuntimeRematerializationError::IdentityOverflow)?,
    };
    // Each queued constant adds one instruction to the sequential scan.
    // The original extent conservatively bounds the growing budget from below.
    let steps = base_scan
        .checked_add(pending_constants)
        .ok_or(RuntimeRematerializationError::IdentityOverflow)?
        .checked_add(
            uses.checked_mul(2)
                .ok_or(RuntimeRematerializationError::IdentityOverflow)?,
        )
        .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    if let Some(context) = batch_ctx {
        let charged =
            u64::try_from(steps).map_err(|_| RuntimeRematerializationError::IdentityOverflow)?;
        if charged > context.budget_limit {
            return Err(RuntimeRematerializationError::WorkBudgetExceeded);
        }
    } else {
        crate::allocation::rewrites::charge_steps(
            steps,
            crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
                .ok_or(RuntimeRematerializationError::IdentityOverflow)?,
            || RuntimeRematerializationError::IdentityOverflow,
            || RuntimeRematerializationError::WorkBudgetExceeded,
        )?;
    }
    let spill_error = |error| match error {
        crate::allocation::RuntimeSpillError::SourceMismatch => {
            RuntimeRematerializationError::SourceMismatch
        }
        crate::allocation::RuntimeSpillError::UnsupportedValue
        | crate::allocation::RuntimeSpillError::UnsupportedControlFlow
        | crate::allocation::RuntimeSpillError::UnsupportedUse
        | crate::allocation::RuntimeSpillError::ConstraintMismatch
        | crate::allocation::RuntimeSpillError::WorkBudgetExceeded
        | crate::allocation::RuntimeSpillError::IdentityOverflow
        | crate::allocation::RuntimeSpillError::ClobberedSpillReload => {
            RuntimeRematerializationError::UnsupportedUse
        }
    };
    require_dominated_uses(
        dominance,
        function_index,
        function,
        block_index,
        &use_blocks,
    )
    .map_err(spill_error)?;
    if let Some(batch) = batch_uses {
        if clobbers_live_units {
            for (block, positions) in batch.iter_mut().zip(use_positions) {
                block.unpinned.extend(positions.unpinned);
            }
        }
    } else if track_positions {
        // x86-64 `FrameAddress` with `alignment_bytes != 1` clobbers the
        // condition flags, so no copy may land where a flag value is still live.
        unit_effects::preserve_live_units(
            function_index,
            function,
            &[],
            &use_positions,
            &row.clobbers,
            &[],
        )
        .map_err(spill_error)?;
    }
    let (first_instruction, first_register) = match batch_ctx {
        Some(context) => (context.first_instruction, context.first_register),
        None => (
            next_instruction_id(function).ok_or(RuntimeRematerializationError::IdentityOverflow)?,
            next_register_id(function).ok_or(RuntimeRematerializationError::IdentityOverflow)?,
        ),
    };
    Ok(Admission {
        function,
        use_blocks,
        body_use,
        initializer,
        uses,
        victim,
        lineage,
        kind: defined_instruction.kind,
        operands: &defined_instruction.operands,
        provenance: match lineage {
            Lineage::Value(source_value) if is_pure_constant => {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![source_value],
                        ..Default::default()
                    },
                )
            }
            Lineage::Value(_) | Lineage::Scratch | Lineage::AbiTransport { .. }
                if initializer.is_some() =>
            {
                SelectedInstructionProvenance::from_data(Default::default())
            }
            Lineage::Value(_) | Lineage::Scratch | Lineage::AbiTransport { .. } => {
                defined_instruction.provenance.clone()
            }
        },
        first_instruction,
        first_register,
        row,
        clobbers_live_units,
    })
}

pub(crate) struct OwnedRematTemplate {
    pub(crate) register: VirtualRegisterId,
    pub(crate) use_blocks: Vec<usize>,
    pub(crate) uses: usize,
    pub(crate) victim: VirtualRegister,
    pub(crate) lineage: Lineage,
    pub(crate) kind: SelectedInstructionKind,
    pub(crate) provenance: SelectedInstructionProvenance,
    pub(crate) row_key: register_model::RegisterConstraintKey,
    pub(crate) row_operand: register_model::RegisterOperandConstraint,
    pub(crate) row_implicit_uses: register_model::RegisterUnitList,
    pub(crate) row_implicit_defs: register_model::RegisterUnitList,
    pub(crate) row_clobbers: register_model::RegisterUnitList,
}

impl OwnedRematTemplate {
    pub(crate) fn materialize(
        &self,
        next_instruction: &mut u32,
        next_register: &mut u32,
    ) -> Result<Materialization, RuntimeRematerializationError> {
        let instruction = SelectedInstructionId(fresh(next_instruction)?);
        let register = VirtualRegisterId(fresh(next_register)?);
        let operands = vec![selected_operand(&self.row_operand, register)];
        Ok(Materialization {
            register: VirtualRegister {
                id: register,
                scalar_type: self.victim.scalar_type,
                class: self.victim.class,
                origin: match self.lineage {
                    Lineage::Value(source_value) => VirtualRegisterOrigin::InstructionResult {
                        instruction,
                        source_value,
                    },
                    Lineage::AbiTransport { place, byte_offset } => {
                        VirtualRegisterOrigin::AbiTransport {
                            instruction,
                            place,
                            byte_offset,
                        }
                    }
                    Lineage::Scratch => VirtualRegisterOrigin::InstructionScratch {
                        instruction,
                        operand: self.row_operand.operand,
                    },
                },
                definition_site: self.victim.definition_site,
                entry_fixed_view: None,
            },
            instruction: SelectedInstruction {
                id: instruction,
                kind: self.kind,
                constraint: self.row_key,
                operands: operands.into(),
                implicit_uses: self.row_implicit_uses,
                implicit_defs: self.row_implicit_defs,
                clobbers: self.row_clobbers,
                provenance: self.provenance.clone(),
            },
        })
    }
}

impl Admission<'_> {
    pub(crate) fn can_batch_zero_input(&self) -> bool {
        if self.operands.len() != 1 || self.initializer.is_some() || self.clobbers_live_units {
            return false;
        }
        let settlements = &self.function.boundary_settlements;
        if settlements.is_empty() {
            return true;
        }
        !self.use_blocks.iter().any(|&block_index| {
            let block_id = self.function.blocks[block_index].id;
            settlements
                .iter()
                .any(|settlement| settlement.block == block_id)
        })
    }

    pub(crate) fn into_owned_template(self) -> OwnedRematTemplate {
        debug_assert_eq!(self.operands.len(), 1);
        OwnedRematTemplate {
            register: self.victim.id,
            use_blocks: self.use_blocks,
            uses: self.uses,
            victim: self.victim.clone(),
            lineage: self.lineage,
            kind: self.kind,
            provenance: self.provenance,
            row_key: self.row.key,
            row_operand: self.row.operands[0],
            row_implicit_uses: register_model::RegisterUnitList::from_slice(
                &self.row.implicit_uses,
            ),
            row_implicit_defs: register_model::RegisterUnitList::from_slice(
                &self.row.implicit_defs,
            ),
            row_clobbers: register_model::RegisterUnitList::from_slice(&self.row.clobbers),
        }
    }
}

pub(crate) fn fresh(next: &mut u32) -> Result<u32, RuntimeRematerializationError> {
    let result = *next;
    *next = next
        .checked_add(1)
        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    Ok(result)
}

pub(crate) struct Materialization {
    pub register: VirtualRegister,
    pub instruction: SelectedInstruction,
}

pub(crate) fn materialization(
    admitted: &Admission<'_>,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<Materialization, RuntimeRematerializationError> {
    let instruction = SelectedInstructionId(fresh(next_instruction)?);
    let register = VirtualRegisterId(fresh(next_register)?);
    let mut operands = admitted.operands.clone();
    let output = operands
        .last_mut()
        .ok_or(RuntimeRematerializationError::ConstraintMismatch)?;
    output.virtual_register = register;
    Ok(Materialization {
        register: VirtualRegister {
            id: register,
            scalar_type: admitted.victim.scalar_type,
            class: admitted.victim.class,
            origin: match admitted.lineage {
                Lineage::Value(source_value) => VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value,
                },
                Lineage::AbiTransport { place, byte_offset } => {
                    VirtualRegisterOrigin::AbiTransport {
                        instruction,
                        place,
                        byte_offset,
                    }
                }
                Lineage::Scratch => VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand: output.operand,
                },
            },
            definition_site: admitted.victim.definition_site,
            entry_fixed_view: None,
        },
        instruction: SelectedInstruction {
            id: instruction,
            kind: admitted.kind,
            constraint: admitted.row.key,
            operands,
            implicit_uses: admitted.row.implicit_uses.as_slice().into(),
            implicit_defs: admitted.row.implicit_defs.as_slice().into(),
            clobbers: admitted.row.clobbers.as_slice().into(),
            provenance: admitted.provenance.clone(),
        },
    })
}

fn is_write_memory_access_role(role: SelectedMemoryAccessRole) -> bool {
    match role {
        SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. }
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. } => true,
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

/// Reject repeated definitions and edge parameters. An empty inner option
/// means the caller must prove that the register is a live-in.
fn single_def_info(
    function: &SelectedFunction,
    virtual_register_id: VirtualRegisterId,
) -> Option<Option<(usize, &SelectedInstruction)>> {
    if matches!(
        function
            .virtual_register(virtual_register_id)
            .map(|vreg| vreg.origin),
        Some(VirtualRegisterOrigin::BlockParameter { .. })
    ) {
        return None;
    }
    let mut found: Option<(usize, &SelectedInstruction)> = None;
    for (b_idx, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(b_idx, virtual_register_id)
        {
            continue;
        }
        if let Some((span_start, span_end)) = function
            .blocks
            .block_register_instruction_span(b_idx, virtual_register_id)
        {
            for instruction in &block.instructions[span_start..=span_end] {
                for operand in &instruction.operands {
                    if operand.virtual_register != virtual_register_id
                        || operand.access == RegisterOperandAccess::Use
                    {
                        continue;
                    }
                    if found.is_some() || operand.access != RegisterOperandAccess::Def {
                        return None;
                    }
                    found = Some((b_idx, instruction));
                }
            }
        }
        let (term, successors) = control(&block.terminator);
        if term.operands.iter().any(|operand| {
            operand.virtual_register == virtual_register_id
                && operand.access != RegisterOperandAccess::Use
        }) {
            return None;
        }
        for succ in successors.into_iter().flatten() {
            for binding in &succ.bindings {
                if matches!(
                    binding.transport,
                    SelectedValueTransport::Registers { parameter, .. } if parameter == virtual_register_id
                ) {
                    return None;
                }
            }
            if let Some(case) = &succ.structural_case
                && case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == virtual_register_id
                    )
                })
            {
                return None;
            }
        }
    }
    Some(found)
}

/// A live-in has no writes. Otherwise the only write must be the declared
/// producer and must precede the original computation on every path.
fn stable_input(
    function: &SelectedFunction,
    source: &VirtualRegister,
    block: usize,
    computation: SelectedInstructionId,
    dominance: &BlockDominance,
) -> bool {
    match single_def_info(function, source.id) {
        None => false,
        Some(None) => function.is_entry_register(source),
        Some(Some((definition_block, instruction))) => {
            if function.is_entry_register(source)
                || source.entry_fixed_view.is_some()
                || source.origin.origin_instruction() != Some(instruction.id)
            {
                return false;
            }
            if definition_block != block {
                return dominance.dominates(definition_block, block);
            }
            function
                .blocks
                .instruction_index_in_block(block, instruction.id)
                .zip(
                    function
                        .blocks
                        .instruction_index_in_block(block, computation),
                )
                .is_some_and(|(definition, use_index)| definition < use_index)
        }
    }
}

/// A stable input read at or after the last regenerated use in a block
/// must already be live at every insertion point in that block. A span is
/// only a search bound, since short blocks can return the entire body.
fn read_at_or_after(
    function: &SelectedFunction,
    block: usize,
    last_use: usize,
    register: VirtualRegisterId,
) -> bool {
    let reads_input = |instruction: &SelectedInstruction| {
        instruction.operands.iter().any(|operand| {
            operand.virtual_register == register && operand.access == RegisterOperandAccess::Use
        })
    };
    let body = &function.blocks[block];
    if reads_input(control(&body.terminator).0) {
        return true;
    }
    let Some((_, end)) = function
        .blocks
        .block_register_instruction_span(block, register)
    else {
        return false;
    };
    end >= last_use
        && body.instructions[last_use..=end]
            .iter()
            .rev()
            .any(reads_input)
}

/// Returns `true` iff `base_reg` is an unpinned SSA single-def pointer register
/// that dominates the load and points into a shared borrow with no recorded writes, and every
/// `memory_accesses` row on `definition` is a `ReadPlace` of an unwritten place.
fn is_provably_readonly_single_def_base(
    function: &SelectedFunction,
    base_register: VirtualRegisterId,
    def_block: usize,
    dominance: &BlockDominance,
    definition: SelectedInstructionId,
    batch_ctx: Option<&BatchAdmitContext>,
) -> bool {
    let Some(base_vreg) = function.virtual_register(base_register) else {
        return false;
    };
    if base_vreg.entry_fixed_view.is_some() {
        return false;
    }
    // Only a `SharedBorrow` structural parameter can root a provably read-only base.
    // Check before scanning memory accesses or computing `single_def_info`.
    if !function.structural.as_ref().is_some_and(|structural| {
        structural.parameters.iter().any(|parameter| {
            parameter.semantic.access == terminal_psi::StructuralAccess::SharedBorrow
        })
    }) {
        return false;
    }

    // Check every `memory_accesses` entry on `definition` is a `ReadPlace` of an
    // unwritten place.
    let place_is_written = |place: PlaceId| -> bool {
        match batch_ctx {
            Some(context) => context.is_place_written(place),
            None => function
                .memory_accesses
                .iter()
                .any(|access| access.place == place && is_write_memory_access_role(access.role)),
        }
    };
    if let Some(context) = batch_ctx {
        for &access_idx in context.accesses_for_instruction(definition) {
            let access = &function.memory_accesses[access_idx as usize];
            if access.role != SelectedMemoryAccessRole::ReadPlace || place_is_written(access.place)
            {
                return false;
            }
        }
    } else {
        for access in function
            .memory_accesses
            .iter()
            .filter(|access| access.instruction == definition)
        {
            if access.role != SelectedMemoryAccessRole::ReadPlace || place_is_written(access.place)
            {
                return false;
            }
        }
    }

    let Some(base_def) = single_def_info(function, base_register) else {
        return false;
    };
    if let Some((base_def_block, _)) = base_def
        && !dominance.dominates(base_def_block, def_block)
    {
        return false;
    }

    let is_shared_borrow_place = |place: PlaceId| -> bool {
        function.structural.as_ref().is_some_and(|structural| {
            structural.parameters.iter().any(|parameter| {
                parameter.semantic.place == place
                    && parameter.semantic.access == terminal_psi::StructuralAccess::SharedBorrow
            })
        }) && !place_is_written(place)
    };

    // Walk up to 2 single-def CopyI64 steps to reach a `SharedBorrow`
    // structural parameter root. Deliberately do NOT walk through per-field
    // `AddI64Immediate` temporaries or per-constant `ByteLiteral`
    // `ImageAddress` roots: rematerializing loads off many distinct address
    // temporaries extends all of those GPRs simultaneously and inflates GPR
    // pressure (whereas a `SharedBorrow` struct parameter shares one base GPR
    // across all `PackedLoad256 { byte_offset }` field reads).
    let mut current = base_register;
    let mut cur_def = base_def;
    for _ in 0..=2 {
        let Some(vreg) = function.virtual_register(current) else {
            return false;
        };
        match vreg.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. }
                if is_shared_borrow_place(place) =>
            {
                return true;
            }
            // Only accept `AbiTransport { place, byte_offset: 0 }` as a
            // read-only base when it directly addresses the frame slot of
            // `place` (`FrameAddress`), never when it loads a pointer value
            // *from* `place` that may point to mutable memory.
            VirtualRegisterOrigin::AbiTransport {
                place,
                byte_offset: 0,
                ..
            } if is_shared_borrow_place(place)
                && matches!(
                    cur_def,
                    Some((_, inst))
                        if matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                ) =>
            {
                return true;
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionResult { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
        let Some((_, inst)) = cur_def else {
            return false;
        };
        if matches!(inst.kind, SelectedInstructionKind::CopyI64)
            && let [src_op, _] = inst.operands.as_slice()
            && src_op.access == RegisterOperandAccess::Use
        {
            current = src_op.virtual_register;
            let Some(next_def) = single_def_info(function, current) else {
                return false;
            };
            cur_def = next_def;
            continue;
        }
        return false;
    }
    false
}
