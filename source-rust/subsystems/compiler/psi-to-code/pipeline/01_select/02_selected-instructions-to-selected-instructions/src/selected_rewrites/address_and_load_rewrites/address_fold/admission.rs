// Support module for `address_fold`: locates block-local `AddressOffset`
// producer/consumer sites, checks register classes, intervening writes, and
// target displacement limits, and builds the rewritten instruction.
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
    pub function: &'source SelectedFunction, // Unmodified source function owning the folded instruction.
    pub block_index: usize,                  // Block containing both producer and consumer.
    pub consumer_index: usize, // Instruction index of the rewritten consumer within the block.
    pub input: VirtualRegisterId, // Base pointer register forwarded from the `AddressOffset` producer.
    pub kind: SelectedInstructionKind, // Consumer opcode updated with the combined `byte_offset`.
}

pub(crate) const fn consumer_shape(
    kind: SelectedInstructionKind,
) -> Option<(u32, RegisterOperandAccess)> {
    use SelectedInstructionKind::*;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted address-foldable load/store/offset recognizer; unmatched kinds return None.
    match kind {
        Load8 { .. } | AddressOffset { .. } => Some((1, RegisterOperandAccess::Def)),
        Load16 { .. } => Some((2, RegisterOperandAccess::Def)),
        Load32 { .. } | PackedLoad32ZeroExtend { .. } => Some((4, RegisterOperandAccess::Def)),
        Load64 { .. } | PackedLoad64ZeroExtend { .. } => Some((8, RegisterOperandAccess::Def)),
        PackedLoad128 { .. } => Some((16, RegisterOperandAccess::Def)),
        PackedLoad256 { .. } => Some((32, RegisterOperandAccess::Def)),
        PackedStore32 { .. } => Some((4, RegisterOperandAccess::Use)),
        PackedStore64 { .. } => Some((8, RegisterOperandAccess::Use)),
        PackedStore128 { .. } => Some((16, RegisterOperandAccess::Use)),
        PackedStore256 { .. } => Some((32, RegisterOperandAccess::Use)),
        Store { byte_size, .. } => match byte_size {
            1 | 2 | 4 | 8 => Some((byte_size as u32, RegisterOperandAccess::Use)),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) const fn admitted_offset(
    combined: u32,
    scale: u32,
    architecture: target::Architecture,
) -> bool {
    match architecture {
        target::Architecture::Aarch64 => {
            if scale.is_power_of_two() {
                (combined & (scale - 1)) == 0 && combined <= 4095 * scale
            } else {
                scale != 0 && combined.is_multiple_of(scale) && combined / scale <= 4095
            }
        }
        target::Architecture::X86_64 => combined <= i32::MAX as u32,
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => false,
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
    block_index: usize, // Block containing the consumer and its nearest pointer definition.
    consumer_index: usize, // Offset-bearing load, store, or `AddressOffset` instruction.
    producer_index: usize, // Nearest preceding `AddressOffset` defining the consumer's pointer.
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
    if crate::selected_rewrites::rewrites::belongs_to_normalized_foreign_call(function, consumer) {
        return Err(AddressFoldError::UnsupportedInstruction);
    }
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
    let byte_offset = if let Some((_, byte_offset, _)) = consumer.kind.pointer_access() {
        byte_offset
    } else if let SelectedInstructionKind::AddressOffset { byte_offset } = consumer.kind {
        byte_offset
    } else {
        return Err(AddressFoldError::UnsupportedInstruction);
    };
    let combined = byte_offset
        .checked_add(producer_offset)
        .ok_or(AddressFoldError::UnsupportedOffset)?;
    if !admitted_offset(combined, scale, plan.target.architecture) {
        return Err(AddressFoldError::UnsupportedOffset);
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted offset-bearing consumer rewrite; non-foldable kinds return UnsupportedInstruction.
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
        SelectedInstructionKind::PackedLoad256 { .. } => SelectedInstructionKind::PackedLoad256 {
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
        SelectedInstructionKind::PackedStore256 { .. } => SelectedInstructionKind::PackedStore256 {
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
