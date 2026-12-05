use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionKind, VirtualRegisterId,
};

use super::AddressFoldError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::carrier_pair;

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    pub block_index: usize,
    pub consumer_index: usize,
    pub input: VirtualRegisterId,
    pub kind: SelectedInstructionKind,
}

pub(crate) fn consumer_shape(
    kind: SelectedInstructionKind,
) -> Option<(u32, RegisterOperandAccess)> {
    use SelectedInstructionKind::*;
    let scale = match kind {
        Load8 { .. } | AddressOffset { .. } => 1,
        Load16 { .. } => 2,
        Load32 { .. } | PackedLoad32ZeroExtend { .. } | PackedStore32 { .. } => 4,
        Load64 { .. } | PackedLoad64ZeroExtend { .. } | PackedStore64 { .. } => 8,
        PackedLoad128 { .. } | PackedStore128 { .. } => 16,
        Store { byte_size, .. } => match byte_size {
            1 | 2 | 4 | 8 => u32::from(byte_size),
            _ => return None,
        },
        _ => return None,
    };
    let second = match kind {
        Load8 { .. }
        | Load16 { .. }
        | Load32 { .. }
        | Load64 { .. }
        | PackedLoad32ZeroExtend { .. }
        | PackedLoad64ZeroExtend { .. }
        | PackedLoad128 { .. }
        | AddressOffset { .. } => RegisterOperandAccess::Def,
        Store { .. } | PackedStore32 { .. } | PackedStore64 { .. } | PackedStore128 { .. } => {
            RegisterOperandAccess::Use
        }
        _ => return None,
    };
    Some((scale, second))
}

pub(crate) fn admitted_offset(
    combined: u32,
    scale: u32,
    architecture: target::Architecture,
) -> bool {
    match architecture {
        target::Architecture::Aarch64 => combined.is_multiple_of(scale) && combined / scale <= 4095,
        target::Architecture::X86_64 => combined <= i32::MAX as u32,
    }
}

pub(crate) fn rewrite_scan_steps(
    plan: &selected_instructions::SelectedInstructionPlan,
    function: &selected_instructions::SelectedFunction,
) -> Result<usize, AddressFoldError> {
    crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .ok_or(AddressFoldError::IdentityOverflow)
}

pub(crate) struct AddressFoldSite {
    block_index: usize,
    consumer_index: usize,
    producer_index: usize,
}

impl AddressFoldSite {
    /// Only the nearest definition in this block can supply the offset.
    pub(crate) fn find(
        function: &SelectedFunction,
        block_index: usize,
        consumer_index: usize,
    ) -> Result<(Option<Self>, u64), AddressFoldError> {
        let block = function
            .blocks
            .get(block_index)
            .ok_or(AddressFoldError::SourceMismatch)?;
        let consumer = block
            .instructions
            .get(consumer_index)
            .ok_or(AddressFoldError::SourceMismatch)?;
        let Some((pointer, _)) = consumer_shape(consumer.kind)
            .and_then(|(_, second_access)| carrier_pair(consumer, second_access))
        else {
            return Ok((None, 1));
        };
        let definition = super::super::operand_probes::last_definition_before(
            &block.instructions,
            consumer_index,
            pointer.virtual_register,
        );
        // Measure instruction visits in the same units as the full rewrite scan:
        // the consumer, and the prefix back to and including the nearest definition.
        let visits = consumer_index - definition.unwrap_or(0);
        let steps = u64::try_from(visits)
            .ok()
            .and_then(|n| n.checked_add(1))
            .ok_or(AddressFoldError::IdentityOverflow)?;
        let site = definition
            .filter(|&index| {
                matches!(
                    block.instructions[index].kind,
                    SelectedInstructionKind::AddressOffset { .. }
                )
            })
            .map(|producer_index| Self {
                block_index,
                consumer_index,
                producer_index,
            });
        Ok((site, steps))
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    site: AddressFoldSite,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, AddressFoldError> {
    let (plan, function) = crate::selected_rewrites::rewrites::plan_function(
        source,
        function_index,
        environment,
        || AddressFoldError::SourceMismatch,
    )?;
    let AddressFoldSite {
        block_index,
        consumer_index,
        producer_index,
    } = site;
    let block = &function.blocks[block_index];
    let consumer = &block.instructions[consumer_index];
    let (scale, second_access) =
        consumer_shape(consumer.kind).ok_or(AddressFoldError::UnsupportedInstruction)?;
    let Some((pointer_operand, second_operand)) = carrier_pair(consumer, second_access) else {
        return Err(AddressFoldError::UnsupportedInstruction);
    };
    let pointer = pointer_operand.virtual_register;
    let find_register = |register| function.virtual_register(register);
    let pointer_register = find_register(pointer).ok_or(AddressFoldError::UnsupportedProducer)?;
    let second_register =
        find_register(second_operand.virtual_register).ok_or(AddressFoldError::UnsupportedUse)?;
    let row = environment
        .constraint(consumer.constraint)
        .ok_or(AddressFoldError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        row,
        RegisterOperandAccess::Use,
        second_access,
    ) || row.operands[0].class != pointer_operand.class
        || pointer_operand.class != pointer_register.class
        || row.operands[1].class != second_operand.class
        || second_operand.class != second_register.class
    {
        return Err(AddressFoldError::ConstraintMismatch);
    }
    let producer = &block.instructions[producer_index];
    let SelectedInstructionKind::AddressOffset {
        byte_offset: producer_offset,
    } = producer.kind
    else {
        return Err(AddressFoldError::UnsupportedProducer);
    };
    let Some((base_operand, result_operand)) = carrier_pair(producer, RegisterOperandAccess::Def)
    else {
        return Err(AddressFoldError::UnsupportedProducer);
    };
    if result_operand.virtual_register != pointer {
        return Err(AddressFoldError::UnsupportedProducer);
    }
    let base = base_operand.virtual_register;
    if base == pointer {
        return Err(AddressFoldError::UnsupportedProducer);
    }
    let base_register = find_register(base).ok_or(AddressFoldError::UnsupportedUse)?;
    if base_register.class != pointer_operand.class {
        return Err(AddressFoldError::UnsupportedUse);
    }
    let producer_row = environment
        .constraint(producer.constraint)
        .ok_or(AddressFoldError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        producer_row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) || producer_row.operands[0].class != base_operand.class
        || base_operand.class != base_register.class
        || producer_row.operands[1].class != result_operand.class
        || result_operand.class != pointer_register.class
    {
        return Err(AddressFoldError::ConstraintMismatch);
    }
    for instruction in &block.instructions[producer_index + 1..consumer_index] {
        if instruction.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use && operand.virtual_register == base
        }) {
            return Err(AddressFoldError::UnsupportedUse);
        }
    }
    let byte_offset = match consumer.kind {
        selected_instructions::load_width_triple_pattern!(byte_offset, ..)
        | SelectedInstructionKind::Load64 { byte_offset }
        | SelectedInstructionKind::Store { byte_offset, .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
        | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
        | SelectedInstructionKind::PackedLoad128 { byte_offset }
        | SelectedInstructionKind::PackedStore32 { byte_offset }
        | SelectedInstructionKind::PackedStore64 { byte_offset }
        | SelectedInstructionKind::PackedStore128 { byte_offset }
        | SelectedInstructionKind::AddressOffset { byte_offset } => byte_offset,
        _ => return Err(AddressFoldError::UnsupportedInstruction),
    };
    let combined = byte_offset
        .checked_add(producer_offset)
        .ok_or(AddressFoldError::UnsupportedOffset)?;
    if !admitted_offset(combined, scale, plan.target.architecture) {
        return Err(AddressFoldError::UnsupportedOffset);
    }
    let kind = match consumer.kind {
        SelectedInstructionKind::Load8 { .. } => SelectedInstructionKind::Load8 {
            byte_offset: combined,
        },
        SelectedInstructionKind::Load16 { .. } => SelectedInstructionKind::Load16 {
            byte_offset: combined,
        },
        SelectedInstructionKind::Load32 { .. } => SelectedInstructionKind::Load32 {
            byte_offset: combined,
        },
        SelectedInstructionKind::Load64 { .. } => SelectedInstructionKind::Load64 {
            byte_offset: combined,
        },
        SelectedInstructionKind::Store { byte_size, .. } => SelectedInstructionKind::Store {
            byte_offset: combined,
            byte_size,
        },
        SelectedInstructionKind::PackedLoad32ZeroExtend { .. } => {
            SelectedInstructionKind::PackedLoad32ZeroExtend {
                byte_offset: combined,
            }
        }
        SelectedInstructionKind::PackedLoad64ZeroExtend { .. } => {
            SelectedInstructionKind::PackedLoad64ZeroExtend {
                byte_offset: combined,
            }
        }
        SelectedInstructionKind::PackedLoad128 { .. } => SelectedInstructionKind::PackedLoad128 {
            byte_offset: combined,
        },
        SelectedInstructionKind::PackedStore32 { .. } => SelectedInstructionKind::PackedStore32 {
            byte_offset: combined,
        },
        SelectedInstructionKind::PackedStore64 { .. } => SelectedInstructionKind::PackedStore64 {
            byte_offset: combined,
        },
        SelectedInstructionKind::PackedStore128 { .. } => SelectedInstructionKind::PackedStore128 {
            byte_offset: combined,
        },
        SelectedInstructionKind::AddressOffset { .. } => SelectedInstructionKind::AddressOffset {
            byte_offset: combined,
        },
        _ => return Err(AddressFoldError::UnsupportedInstruction),
    };
    let steps = rewrite_scan_steps(plan, function)?
        .checked_add(block.instructions.len())
        .and_then(|total| total.checked_add(block.instructions.len()))
        .ok_or(AddressFoldError::IdentityOverflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || AddressFoldError::IdentityOverflow,
        || AddressFoldError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        function,
        block_index,
        consumer_index,
        input: base,
        kind,
    })
}

pub(crate) fn rewritten(admitted: &Admission<'_>) -> SelectedInstruction {
    let mut instruction = admitted.function.blocks[admitted.block_index].instructions
        [admitted.consumer_index]
        .clone();
    instruction.kind = admitted.kind;
    instruction.operands[0].virtual_register = admitted.input;
    instruction
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::call_inlining::tests::caller_and_callee;
    use register_environment::baseline_target_register_environment;
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::SelectedInstructionId;

    #[test]
    fn probes_only_back_to_the_nearest_pointer_definition() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut function = caller_and_callee(&environment).caller;
        let base = VirtualRegisterId(0);
        let pointer = VirtualRegisterId(1);
        let value = VirtualRegisterId(2);
        let offset = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            environment
                .constraint(keys.address_offset.unwrap())
                .unwrap(),
            &[base, pointer],
        );
        let copy = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::CopyI64,
            environment.constraint(keys.copy_i64).unwrap(),
            &[pointer, value],
        );
        let load = instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            environment.constraint(keys.load64.unwrap()).unwrap(),
            &[pointer, value],
        );
        function.blocks[0].instructions = vec![offset, copy, load];
        let find = |function: &SelectedFunction| {
            let (site, steps) = AddressFoldSite::find(function, 0, 2).unwrap();
            (site.map(|site| site.producer_index), steps)
        };
        assert_eq!(find(&function), (Some(0), 3));

        for access in [RegisterOperandAccess::Def, RegisterOperandAccess::UseDef] {
            let operand = &mut function.blocks[0].instructions[1].operands[1];
            operand.virtual_register = pointer;
            operand.access = access;
            assert_eq!(find(&function), (None, 2));
        }

        function.blocks[0].instructions[2].operands[0].virtual_register = VirtualRegisterId(3);
        assert_eq!(find(&function), (None, 3));
        function.blocks[0].instructions[2].operands.clear();
        assert_eq!(find(&function), (None, 1));
    }
}
