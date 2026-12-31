// Bits transport conversions, copy-chain tracing, and same-slot elision planning.

use super::*;

pub(crate) fn bits_transport<'source>(
    environment: &'source ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    carrier_class: RegisterClassId,
) -> Result<BitsConversion<'source>, RuntimeSpillError> {
    let keys = environment.selected_keys_ref();
    let (to_key, from_key, to_kind, from_kind) = match victim.scalar_type {
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (
            keys.float32_to_bits,
            keys.bits_to_float32,
            SelectedInstructionKind::Float32ToBits,
            SelectedInstructionKind::BitsToFloat32,
        ),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => (
            keys.float64_to_bits,
            keys.bits_to_float64,
            SelectedInstructionKind::Float64ToBits,
            SelectedInstructionKind::BitsToFloat64,
        ),
        ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::Integer(_)
        | ScalarType::Callable(_) => {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
    };
    let to_bits = environment
        .constraint(to_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    let from_bits = environment
        .constraint(from_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    for (row, classes) in [
        (to_bits, [victim.class, carrier_class]),
        (from_bits, [carrier_class, victim.class]),
    ] {
        if row.operands.len() != 2 || !row.implicit_defs.is_empty() || !row.clobbers.is_empty() {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
        for (ordinal, (operand, class)) in row.operands.iter().zip(classes).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access
                    != if ordinal == 0 {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                || operand.class != class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
        }
    }
    Ok(BitsConversion {
        to_bits,
        from_bits,
        to_kind,
        from_kind,
    })
}

pub(crate) fn entry_definitions(entry: usize, victim: &VirtualRegister) -> Vec<StorageDefinition> {
    vec![StorageDefinition {
        block_index: entry,
        position: StoragePosition::BlockStart,
        register: victim.id,
        anchor: super::super::derivation::NO_DEFINITION_ANCHOR,
    }]
}

pub(crate) fn physical_definition(
    function: &SelectedFunction,
    argument: VirtualRegisterId,
) -> Result<(usize, &SelectedInstruction), RuntimeSpillError> {
    let mut definitions = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(owner, block)| {
            let (start_index, end_index) = function
                .blocks
                .block_register_instruction_span(owner, argument)?;
            Some((owner, &block.instructions[start_index..=end_index]))
        })
        .flat_map(|(owner, instructions)| {
            instructions.iter().flat_map(move |candidate| {
                candidate
                    .operands
                    .iter()
                    .filter(move |operand| {
                        operand.virtual_register == argument
                            && operand.access != RegisterOperandAccess::Use
                    })
                    .map(move |_| (owner, candidate))
            })
        });
    let Some(definition) = definitions.next() else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    if definitions.next().is_some() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(definition)
}

pub(super) fn is_pure_copy_instruction(
    instruction: &SelectedInstruction,
    effect_bits: &[InstEffectWord],
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
    ) || !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || !instruction.provenance.work_slice().is_empty()
        || instruction.provenance.has_any_obligations()
        || !instruction.provenance.edges_slice().is_empty()
        || inst_has_mem_or_call(effect_bits, instruction.id)
    {
        return None;
    }
    let [src_op, dst_op] = instruction.operands.as_slice() else {
        return None;
    };
    if src_op.access != RegisterOperandAccess::Use
        || dst_op.access != RegisterOperandAccess::Def
        || dst_op.virtual_register == src_op.virtual_register
        || src_op.class != dst_op.class
        || src_op.fixed_view.is_some()
        || dst_op.fixed_view.is_some()
        || src_op.tied_to.is_some()
        || dst_op.tied_to.is_some()
        || src_op.early_clobber
        || dst_op.early_clobber
    {
        return None;
    }
    Some((src_op.virtual_register, dst_op.virtual_register))
}

pub(crate) fn is_compiler_spill_store64(
    instruction: &SelectedInstruction,
) -> Option<(VirtualRegisterId, LocalStorageSlotId)> {
    if !instruction.provenance.operations_slice().is_empty()
        || !instruction.provenance.edges_slice().is_empty()
        || !instruction.provenance.work_slice().is_empty()
        || instruction.provenance.has_any_obligations()
        || !instruction.implicit_defs.is_empty()
    {
        return None;
    }
    let (SelectedInstructionKind::Store64 {
        slot: packed_slot,
        byte_offset: 0,
    }
    | SelectedInstructionKind::StoreFloat64Frame {
        slot: packed_slot,
        byte_offset: 0,
    }) = instruction.kind
    else {
        return None;
    };
    let selected_instructions::FrameStorageSlotId::Local(target @ LocalStorageSlotId::Spill { .. }) =
        packed_slot.expand()
    else {
        return None;
    };
    let first = instruction.operands.first()?;
    if first.access != RegisterOperandAccess::Use
        || !instruction.operands[1..].iter().all(|op| {
            op.access == RegisterOperandAccess::Def && op.virtual_register != first.virtual_register
        })
    {
        return None;
    }
    Some((first.virtual_register, target))
}

pub(super) fn is_compiler_spill_load64(
    instruction: &SelectedInstruction,
) -> Option<(VirtualRegisterId, LocalStorageSlotId)> {
    if !instruction.provenance.operations_slice().is_empty()
        || !instruction.provenance.edges_slice().is_empty()
        || !instruction.provenance.work_slice().is_empty()
        || instruction.provenance.has_any_obligations()
        || !instruction.implicit_defs.is_empty()
    {
        return None;
    }
    let (SelectedInstructionKind::Load64Frame {
        slot: packed_slot,
        byte_offset: 0,
    }
    | SelectedInstructionKind::LoadFloat64Frame {
        slot: packed_slot,
        byte_offset: 0,
    }) = instruction.kind
    else {
        return None;
    };
    let selected_instructions::FrameStorageSlotId::Local(source @ LocalStorageSlotId::Spill { .. }) =
        packed_slot.expand()
    else {
        return None;
    };
    let first = instruction.operands.first()?;
    if first.access != RegisterOperandAccess::Def
        || !instruction.operands[1..]
            .iter()
            .all(|op| op.access == RegisterOperandAccess::Def)
    {
        return None;
    }
    Some((first.virtual_register, source))
}

pub(super) fn register_source_value(
    virtual_register: &VirtualRegister,
) -> Option<semantic_vocabulary::ValueId> {
    match virtual_register.origin {
        selected_instructions::VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | selected_instructions::VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | selected_instructions::VirtualRegisterOrigin::InstructionResult {
            source_value, ..
        } => Some(source_value),
        selected_instructions::VirtualRegisterOrigin::ActivationOwner
        | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
        | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
        | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
        | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

pub(super) fn register_is_dead_parameter(
    function: &SelectedFunction,
    parameter: VirtualRegisterId,
) -> bool {
    let Some(param_reg) = function.virtual_register(parameter) else {
        return false;
    };
    if !matches!(
        param_reg.origin,
        selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
    ) {
        return false;
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(block_index, parameter)
        {
            continue;
        }
        for instruction in &block.instructions {
            if instruction.operands.iter().any(|op| {
                op.virtual_register == parameter && op.access != RegisterOperandAccess::Def
            }) {
                return false;
            }
        }
        let (terminal, successors) = super::super::control(&block.terminator);
        if terminal
            .operands
            .iter()
            .any(|op| op.virtual_register == parameter)
        {
            return false;
        }
        for succ in successors.into_iter().flatten() {
            for binding in &succ.bindings {
                if matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == parameter
                ) {
                    return false;
                }
            }
            for binding in &succ.structural_bindings {
                let uses_param = match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } => argument == parameter,
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    } => reg == parameter,
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => false,
                };
                if uses_param {
                    return false;
                }
            }
            if let Some(case) = &succ.structural_case {
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == parameter
                ) {
                    return false;
                }
                for payload in &case.payloads {
                    if matches!(
                        payload.transport,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            ..
                        } if argument == parameter
                    ) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

pub(super) fn terminator_non_binding_references(
    terminator: &selected_instructions::SelectedTerminator,
    virtual_register_id: VirtualRegisterId,
) -> bool {
    let (terminal, successors) = super::super::control(terminator);
    if terminal
        .operands
        .iter()
        .any(|op| op.virtual_register == virtual_register_id)
    {
        return true;
    }
    for succ in successors.into_iter().flatten() {
        for binding in &succ.structural_bindings {
            let uses_reg = match binding.transport {
                selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument, ..
                } => argument == virtual_register_id,
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                } => r == virtual_register_id,
                selected_instructions::SelectedStructuralTransport::Unused
                | selected_instructions::SelectedStructuralTransport::ScalarReference { .. }
                | selected_instructions::SelectedStructuralTransport::Address { .. } => false,
            };
            if uses_reg {
                return true;
            }
        }
        if let Some(case) = &succ.structural_case {
            if matches!(
                case.source,
                selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                    if pointer == virtual_register_id
            ) {
                return true;
            }
            for payload in &case.payloads {
                if matches!(
                    payload.transport,
                    selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } if argument == virtual_register_id || parameter == virtual_register_id
                ) || matches!(
                    payload.transport,
                    selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                        parameter
                    } if parameter == virtual_register_id
                ) {
                    return true;
                }
            }
        }
    }
    false
}

pub(super) fn find_forward_spill_store_chain(
    function: &SelectedFunction,
    block_index: usize,
    use_pos: usize,
    victim: VirtualRegisterId,
    effect_bits: &[InstEffectWord],
) -> Option<ForwardStoreChain> {
    let block = &function.blocks[block_index];
    let first_instruction = block.instructions.get(use_pos)?;
    if let Some((val_reg, target_slot)) = is_compiler_spill_store64(first_instruction)
        && val_reg == victim
        && !inst_has_mem(effect_bits, first_instruction.id)
    {
        return Some(ForwardStoreChain {
            target_slot,
            store_pos: use_pos,
            chain_ids: [
                first_instruction.id,
                SelectedInstructionId(0),
                SelectedInstructionId(0),
            ],
            chain_len: 1,
            dead_regs: [VirtualRegisterId(0); 2],
            dead_len: 0,
            binding_rewrite: None,
        });
    }
    let victim_register = function.virtual_register(victim)?;
    let victim_source_value = register_source_value(victim_register);
    let mut curr_pos = use_pos;
    let mut current_register = victim;
    let mut chain_ids = [SelectedInstructionId(0); 3];
    let mut dead_regs = [VirtualRegisterId(0); 2];
    for step in 0..2u8 {
        let inst = block.instructions.get(curr_pos)?;
        let (source, destination) = is_pure_copy_instruction(inst, effect_bits)?;
        if source != current_register || destination == victim {
            return None;
        }
        chain_ids[step as usize] = inst.id;
        dead_regs[step as usize] = destination;
        let dead_len = step + 1;
        for other_block in 0..function.blocks.len() {
            if other_block != block_index
                && function
                    .blocks
                    .block_references_register(other_block, destination)
            {
                return None;
            }
        }
        if terminator_non_binding_references(&block.terminator, destination) {
            return None;
        }
        let mut binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId)> = None;
        for succ in super::super::control(&block.terminator)
            .1
            .into_iter()
            .flatten()
        {
            for binding in &succ.bindings {
                let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == destination {
                    return None;
                }
                if argument != destination {
                    continue;
                }
                if binding_rewrite.is_some() || !register_is_dead_parameter(function, parameter) {
                    return None;
                }
                let parameter_register = function.virtual_register(parameter)?;
                if victim_source_value != Some(binding.semantic.argument)
                    || victim_register.scalar_type != binding.semantic.scalar_type
                    || victim_register.class != parameter_register.class
                {
                    return None;
                }
                binding_rewrite = Some((destination, parameter));
            }
        }
        let mut next_use: Option<usize> = None;
        for (instruction_index, candidate) in block.instructions.iter().enumerate() {
            if instruction_index == curr_pos {
                continue;
            }
            let mut mentions_dst = false;
            for operand in &candidate.operands {
                if operand.virtual_register == destination {
                    if operand.access != RegisterOperandAccess::Use {
                        return None;
                    }
                    mentions_dst = true;
                }
            }
            if mentions_dst {
                if instruction_index <= curr_pos || next_use.is_some() {
                    return None;
                }
                next_use = Some(instruction_index);
            }
        }
        let next_pos = next_use?;
        let next_instruction = &block.instructions[next_pos];
        if let Some((val_reg, target_slot)) = is_compiler_spill_store64(next_instruction)
            && val_reg == destination
            && !inst_has_mem(effect_bits, next_instruction.id)
        {
            chain_ids[dead_len as usize] = next_instruction.id;
            return Some(ForwardStoreChain {
                target_slot,
                store_pos: next_pos,
                chain_ids,
                chain_len: dead_len + 1,
                dead_regs,
                dead_len,
                binding_rewrite,
            });
        }
        if binding_rewrite.is_some() {
            return None;
        }
        curr_pos = next_pos;
        current_register = destination;
    }
    None
}

pub(super) struct SurvivingBindingReplacementQuery<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) dominance: &'a super::super::BlockDominance,
    pub(super) target_block_index: usize,
    pub(super) semantic_argument: semantic_vocabulary::ValueId,
    pub(super) scalar_type: ScalarType,
    pub(super) class: RegisterClassId,
    pub(super) excluded_regs: &'a [VirtualRegisterId],
    pub(super) excluded_insts: &'a [SelectedInstructionId],
    pub(super) already_elided: &'a [(usize, SelectedInstructionId)],
}

pub(super) fn find_surviving_binding_replacement(
    query: &SurvivingBindingReplacementQuery<'_>,
) -> Option<VirtualRegisterId> {
    let SurvivingBindingReplacementQuery {
        function,
        dominance,
        target_block_index,
        semantic_argument,
        scalar_type,
        class,
        excluded_regs,
        excluded_insts,
        already_elided,
    } = *query;
    for register in &function.virtual_registers {
        if excluded_regs.contains(&register.id)
            || register.scalar_type != scalar_type
            || register.class != class
        {
            continue;
        }
        match register.origin {
            selected_instructions::VirtualRegisterOrigin::EntryParameter {
                source_value, ..
            } if source_value == semantic_argument
                && function
                    .block_index(function.entry_block)
                    .is_some_and(|entry| dominance.dominates(entry, target_block_index)) =>
            {
                return Some(register.id);
            }
            selected_instructions::VirtualRegisterOrigin::BlockParameter {
                block,
                source_value,
                ..
            } if source_value == semantic_argument
                && function.block_index(block).is_some_and(|def_block| {
                    dominance.dominates(def_block, target_block_index)
                }) =>
            {
                return Some(register.id);
            }
            selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } if source_value == semantic_argument
                && !excluded_insts.contains(&instruction)
                && !already_elided.iter().any(|&(_, id)| id == instruction)
                && instruction_block(function, instruction).is_some_and(|def_block| {
                    dominance.dominates(def_block, target_block_index)
                        && (def_block != target_block_index
                            || super::super::control(&function.blocks[def_block].terminator)
                                .0
                                .id
                                != instruction)
                }) =>
            {
                return Some(register.id);
            }
            selected_instructions::VirtualRegisterOrigin::ActivationOwner
            | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
            | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
            | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
    None
}

pub(super) struct BackwardLoadChainInputs<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) block_index: usize,
    pub(super) def_id: SelectedInstructionId,
    pub(super) def_reg: VirtualRegisterId,
    pub(super) victim: VirtualRegisterId,
    pub(super) definitions: &'a [StorageDefinition],
    pub(super) def_idx: usize,
    pub(super) dominance: &'a super::super::BlockDominance,
    pub(super) victim_dead_after_spill: bool,
    pub(super) already_elided: &'a [(usize, SelectedInstructionId)],
    pub(super) protected_registers: &'a [VirtualRegisterId],
    pub(super) effect_bits: &'a [InstEffectWord],
}

pub(super) fn find_backward_spill_load_chain(
    inputs: &BackwardLoadChainInputs<'_>,
) -> Option<BackwardLoadChain> {
    let BackwardLoadChainInputs {
        function,
        block_index,
        def_id,
        def_reg,
        victim,
        definitions,
        def_idx,
        dominance,
        victim_dead_after_spill,
        already_elided,
        protected_registers,
        effect_bits,
    } = *inputs;
    let block = &function.blocks[block_index];
    let def_pos = function
        .blocks
        .instruction_index_in_block(block_index, def_id)?;
    let mut step_insts = [SelectedInstructionId(0); 3];
    let mut step_regs = [VirtualRegisterId(0); 3];
    let mut step_len = 0usize;
    let mut curr_pos = def_pos;
    let mut current_register = def_reg;
    let mut source_slot = None;
    let mut load_pos = 0usize;
    for _step in 0..3 {
        let instruction = block.instructions.get(curr_pos)?;
        if let Some((dst, src)) = is_compiler_spill_load64(instruction)
            && dst == current_register
            && !inst_has_mem(effect_bits, instruction.id)
        {
            step_insts[step_len] = instruction.id;
            step_regs[step_len] = current_register;
            step_len += 1;
            source_slot = Some(src);
            load_pos = curr_pos;
            break;
        }
        if step_len == 2 {
            return None;
        }
        let (previous_register, dst) = is_pure_copy_instruction(instruction, effect_bits)?;
        if dst != current_register {
            return None;
        }
        step_insts[step_len] = instruction.id;
        step_regs[step_len] = current_register;
        step_len += 1;
        let (owner, previous_definition) = physical_definition(function, previous_register).ok()?;
        if owner != block_index {
            return None;
        }
        let prev_pos = function
            .blocks
            .instruction_index_in_block(block_index, previous_definition.id)?;
        if prev_pos >= curr_pos {
            return None;
        }
        curr_pos = prev_pos;
        current_register = previous_register;
    }
    let source_slot = source_slot?;
    let mut dead_ids = [SelectedInstructionId(0); 3];
    let mut dead_regs = [VirtualRegisterId(0); 3];
    let mut dead_len = 0u8;
    let mut binding_rewrite = None;
    let step_regs_slice = &step_regs[..step_len];
    let step_insts_slice = &step_insts[..step_len];
    for step_instruction_index in 0..step_len {
        let inst_id = step_insts[step_instruction_index];
        let register = step_regs[step_instruction_index];
        if register == victim || protected_registers.contains(&register) {
            break;
        }
        let shared_anchor = definitions.iter().enumerate().any(|(other_idx, other)| {
            other_idx != def_idx
                && other.block_index == block_index
                && matches!(
                    other.position,
                    StoragePosition::AfterInstruction(anchor)
                        | StoragePosition::AfterUseDef {
                            instruction: anchor,
                            ..
                        } if anchor == inst_id
                )
        });
        if shared_anchor {
            break;
        }
        let used_elsewhere = (0..function.blocks.len()).any(|other_block| {
            other_block != block_index
                && function
                    .blocks
                    .block_references_register(other_block, register)
        });
        if used_elsewhere || terminator_non_binding_references(&block.terminator, register) {
            break;
        }
        let allowed_consumer =
            (step_instruction_index > 0).then(|| step_insts[step_instruction_index - 1]);
        let extra_inst_use = block.instructions.iter().any(|candidate| {
            candidate.id != inst_id
                && Some(candidate.id) != allowed_consumer
                && candidate
                    .operands
                    .iter()
                    .any(|op| op.virtual_register == register)
        });
        if extra_inst_use {
            break;
        }
        let mut step_binding_ok = true;
        let mut step_rewrite = None;
        for succ in super::super::control(&block.terminator)
            .1
            .into_iter()
            .flatten()
        {
            for binding in &succ.bindings {
                let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register {
                    step_binding_ok = false;
                    break;
                }
                if argument != register {
                    continue;
                }
                if !victim_dead_after_spill
                    || step_instruction_index != 0
                    || parameter != victim
                    || step_rewrite.is_some()
                {
                    step_binding_ok = false;
                    break;
                }
                let Some(param_reg) = function.virtual_register(victim) else {
                    step_binding_ok = false;
                    break;
                };
                let Some(replacement) =
                    find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
                        function,
                        dominance,
                        target_block_index: block_index,
                        semantic_argument: binding.semantic.argument,
                        scalar_type: binding.semantic.scalar_type,
                        class: param_reg.class,
                        excluded_regs: step_regs_slice,
                        excluded_insts: step_insts_slice,
                        already_elided,
                    })
                else {
                    step_binding_ok = false;
                    break;
                };
                step_rewrite = Some((register, replacement, victim));
            }
            if !step_binding_ok {
                break;
            }
        }
        if !step_binding_ok {
            break;
        }
        if let Some(rewrite) = step_rewrite {
            binding_rewrite = Some(rewrite);
        }
        dead_ids[dead_len as usize] = inst_id;
        dead_regs[dead_len as usize] = register;
        dead_len += 1;
    }
    Some(BackwardLoadChain {
        source_slot,
        load_pos,
        def_pos,
        dead_ids,
        dead_regs,
        dead_len,
        binding_rewrite,
    })
}

pub(super) fn is_instruction_private_scratch(
    function: &SelectedFunction,
    block_index: usize,
    instruction: SelectedInstructionId,
    register: VirtualRegisterId,
) -> bool {
    let Some(reg) = function.virtual_register(register) else {
        return false;
    };
    if !matches!(
        reg.origin,
        selected_instructions::VirtualRegisterOrigin::InstructionScratch {
            instruction: origin_inst,
            ..
        } if origin_inst == instruction
    ) {
        return false;
    }
    if (0..function.blocks.len()).any(|other_block| {
        other_block != block_index
            && function
                .blocks
                .block_references_register(other_block, register)
    }) {
        return false;
    }
    let block = &function.blocks[block_index];
    if block.instructions.iter().any(|candidate| {
        candidate.id != instruction
            && candidate
                .operands
                .iter()
                .any(|op| op.virtual_register == register)
    }) {
        return false;
    }
    !terminator_non_binding_references(&block.terminator, register)
        && !super::super::control(&block.terminator)
            .1
            .into_iter()
            .flatten()
            .any(|succ| {
                succ.bindings.iter().any(|binding| {
                    matches!(
                        binding.transport,
                        selected_instructions::SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } if argument == register || parameter == register
                    )
                })
            })
}

pub(super) fn chain_has_protected_origin(
    function: &SelectedFunction,
    block_index: usize,
    origin_index: &selected_instructions::compaction::OriginInstructionIndex,
    instruction_ids: &[SelectedInstructionId],
    dead_regs: &[VirtualRegisterId],
    victim: VirtualRegisterId,
    victim_rebound_at_block_start: bool,
) -> bool {
    instruction_ids.iter().any(|&inst_id| {
        origin_index.has_matching(inst_id, |reg_id| {
            if dead_regs.contains(&reg_id) {
                return false;
            }
            if reg_id == victim && victim_rebound_at_block_start {
                return false;
            }
            !is_instruction_private_scratch(function, block_index, inst_id, reg_id)
        })
    })
}

pub(super) struct SameSlotElisionContext<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) victim: VirtualRegisterId,
    pub(super) definitions: &'a [StorageDefinition],
    pub(super) anchored: &'a SparseBlockTable<(usize, usize)>,
    pub(super) shared_reload: &'a [bool],
    pub(super) span_closes: &'a super::super::derivation::SparseBlockLists<usize>,
    pub(super) window_uses: &'a [WindowUse],
    pub(super) dominance: &'a super::super::BlockDominance,
    pub(super) victim_dead_after_spill: bool,
    pub(super) effect_bits: &'a [InstEffectWord],
    pub(super) blocks: &'a [ReuseBlockSlot],
    pub(super) has_settlements: bool,
    pub(super) origin_index_table:
        Option<selected_instructions::compaction::OriginInstructionIndex>,
}

pub(super) fn plan_same_slot_elisions(
    context: SameSlotElisionContext<'_>,
    classified: &mut RawCandidateSlots,
    assignment: &mut Assignment,
) -> Option<selected_instructions::compaction::OriginInstructionIndex> {
    let SameSlotElisionContext {
        function,
        victim,
        definitions,
        anchored,
        shared_reload,
        span_closes,
        window_uses,
        dominance,
        victim_dead_after_spill,
        effect_bits,
        blocks,
        has_settlements,
        mut origin_index_table,
    } = context;
    let block_has_settlements =
        |block_index: usize| has_settlements && blocks[block_index].has_settlement;
    let mut elided_instruction_slots: Option<Vec<u32>> = None;
    let mut binding_rewrite_slots: Option<Vec<u32>> = None;
    let origin_index = &mut origin_index_table;
    let victim_rebound_at_block_start = function.virtual_register(victim).is_some_and(|reg| {
        matches!(
            reg.origin,
            selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
        )
    }) && definitions
        .iter()
        .any(|def| def.register == victim && matches!(def.position, StoragePosition::BlockStart));

    // Direction A: `victim -> Copy* -> Store64(target)` where `victim` reloads from `target`.
    for usage in window_uses {
        let block_index = usage.block;
        let use_pos = usage.index;
        if block_has_settlements(block_index) {
            continue;
        }
        if shared_reload[block_index] && usage.reload == use_pos {
            let closes = span_closes.block_slice(block_index);
            let next_close = closes[closes.partition_point(|&c| c < use_pos)..]
                .first()
                .copied();
            let load_insts = assignment.block_load_instructions(block_index);
            let next_use = load_insts
                .get(load_insts.partition_point(|&(idx, _)| idx <= use_pos))
                .map(|&(idx, _)| idx);
            let starves_later_shared_use = if let Some(later) = next_use {
                next_close.is_none_or(|c| c >= later)
            } else {
                assignment.has_end_of_block_load(block_index) && next_close.is_none()
            };
            if starves_later_shared_use {
                continue;
            }
        }
        // A shared register can outlive its slot's contents. Removing
        // the store is valid only if the slot still holds the value read
        // by the actual reload, including writes before this use.
        let load_slot = assignment.load_slot(block_index, usage.reload);
        if load_slot == assignment.private {
            continue;
        }
        let Some(slot_idx) = classified.slot_index(load_slot) else {
            continue;
        };
        let Some(accesses) = classified.get(slot_idx) else {
            continue;
        };
        let Some(chain) =
            find_forward_spill_store_chain(function, block_index, use_pos, victim, effect_bits)
        else {
            continue;
        };
        if chain.target_slot != load_slot {
            continue;
        }
        let touches_anchor = anchored.block_slice(block_index).iter().any(|&(a_idx, _)| {
            function.blocks[block_index]
                .instructions
                .get(a_idx)
                .is_some_and(|inst| chain.chain_ids().contains(&inst.id))
        });
        if touches_anchor {
            continue;
        }
        let intervening_existing_store =
            accesses
                .block_accesses(block_index)
                .iter()
                .any(|&(idx, ev)| {
                    matches!(ev, Event::ExistingStore)
                        && idx >= usage.reload
                        && idx < chain.store_pos
                });
        let intervening_new_store =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(idx, def_idx)| {
                    idx >= usage.reload
                        && idx < chain.store_pos
                        && assignment.stores[def_idx] == load_slot
                });
        if intervening_existing_store || intervening_new_store {
            continue;
        }
        let origins = origin_index.get_or_insert_with(|| {
            selected_instructions::compaction::OriginInstructionIndex::from_function(function)
        });
        if chain_has_protected_origin(
            function,
            block_index,
            origins,
            chain.chain_ids(),
            chain.dead_regs(),
            victim,
            victim_rebound_at_block_start,
        ) {
            continue;
        }
        for &id in chain.chain_ids() {
            push_unique_indexed(
                &mut assignment.elided_instructions,
                &mut elided_instruction_slots,
                (block_index, id),
            );
        }
        if let Some((old_arg, param)) = chain.binding_rewrite {
            push_unique_indexed(
                &mut assignment.binding_rewrites,
                &mut binding_rewrite_slots,
                (block_index, old_arg, victim, param),
            );
        }
    }

    // Direction B: `Load64Frame(src) -> Copy* -> def` where `def` stores into `src`.
    let mut protected_replacement_regs: Vec<VirtualRegisterId> = Vec::new();
    for (def_idx, definition) in definitions.iter().enumerate() {
        let StoragePosition::AfterInstruction(def_id) = definition.position else {
            continue;
        };
        let block_index = definition.block_index;
        if block_has_settlements(block_index) {
            continue;
        }
        let store_slot = assignment.stores[def_idx];
        if store_slot == assignment.private {
            continue;
        }
        let Some(slot_idx) = classified.slot_index(store_slot) else {
            continue;
        };
        let Some(accesses) = classified.get(slot_idx) else {
            continue;
        };
        let Some(chain) = find_backward_spill_load_chain(&BackwardLoadChainInputs {
            function,
            block_index,
            def_id,
            def_reg: definition.register,
            victim,
            definitions,
            def_idx,
            dominance,
            victim_dead_after_spill,
            already_elided: &assignment.elided_instructions,
            protected_registers: &protected_replacement_regs,
            effect_bits,
        }) else {
            continue;
        };
        if chain.source_slot != store_slot {
            continue;
        }
        let intervening_existing_store =
            accesses
                .block_accesses(block_index)
                .iter()
                .any(|&(idx, ev)| {
                    matches!(ev, Event::ExistingStore)
                        && idx > chain.load_pos
                        && idx <= chain.def_pos
                });
        let intervening_new_store =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(idx, other_def)| {
                    other_def != def_idx
                        && idx >= chain.load_pos
                        && idx <= chain.def_pos
                        && assignment.stores[other_def] == store_slot
                });
        if intervening_existing_store || intervening_new_store {
            continue;
        }
        assignment.elided_stores.push(def_idx);
        let dead_ids = chain.dead_ids();
        let dead_touches_victim = dead_ids.iter().any(|&id| {
            function
                .blocks
                .instruction_index_in_block(block_index, id)
                .is_some_and(|instruction_index| {
                    function.blocks[block_index].instructions[instruction_index]
                        .operands
                        .iter()
                        .any(|op| op.virtual_register == victim)
                })
        });
        let dead_touches_protected_origin = !dead_ids.is_empty() && {
            let origins = origin_index.get_or_insert_with(|| {
                selected_instructions::compaction::OriginInstructionIndex::from_function(function)
            });
            chain_has_protected_origin(
                function,
                block_index,
                origins,
                dead_ids,
                chain.dead_regs(),
                victim,
                victim_rebound_at_block_start,
            )
        };
        let dead_touches_other_anchor =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(a_idx, other_def)| {
                    other_def != def_idx
                        && function.blocks[block_index]
                            .instructions
                            .get(a_idx)
                            .is_some_and(|inst| dead_ids.contains(&inst.id))
                });
        if !dead_touches_victim && !dead_touches_other_anchor && !dead_touches_protected_origin {
            for &id in dead_ids {
                push_unique_indexed(
                    &mut assignment.elided_instructions,
                    &mut elided_instruction_slots,
                    (block_index, id),
                );
            }
            if let Some((old_arg, new_arg, param)) = chain.binding_rewrite {
                push_unique_indexed(
                    &mut assignment.binding_rewrites,
                    &mut binding_rewrite_slots,
                    (block_index, old_arg, new_arg, param),
                );
                if !protected_replacement_regs.contains(&new_arg) {
                    protected_replacement_regs.push(new_arg);
                }
            }
        }
    }
    origin_index_table
}
