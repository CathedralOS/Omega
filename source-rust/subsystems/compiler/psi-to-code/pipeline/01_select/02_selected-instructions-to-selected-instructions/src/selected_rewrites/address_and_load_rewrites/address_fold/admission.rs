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

/// Only plain two-operand transfers carry a replaceable byte displacement.
/// Pair, broadcast and indexed forms have distinct operand or addressing contracts.
fn displacement(kind: &mut SelectedInstructionKind) -> Option<&mut u32> {
    use SelectedInstructionKind::*;
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Load8 { byte_offset }
        | Load16 { byte_offset }
        | Load32 { byte_offset }
        | Load64 { byte_offset }
        | Store {
            byte_offset,
            byte_size: 1 | 2 | 4 | 8,
        }
        | PackedLoad32ZeroExtend { byte_offset }
        | PackedStore32 { byte_offset }
        | PackedLoad64ZeroExtend { byte_offset }
        | PackedStore64 { byte_offset }
        | PackedLoad128 { byte_offset }
        | PackedStore128 { byte_offset }
        | PackedStore128Streaming { byte_offset }
        | PackedLoad256 { byte_offset }
        | PackedStore256 { byte_offset }
        | PackedLoad512 { byte_offset }
        | PackedStore512 { byte_offset }
        | AddressOffset { byte_offset } => Some(byte_offset),
        _ => None,
    }
}

fn consumer_shape(mut kind: SelectedInstructionKind) -> Option<(u32, RegisterOperandAccess)> {
    displacement(&mut kind)?;
    if matches!(kind, SelectedInstructionKind::AddressOffset { .. }) {
        return Some((1, RegisterOperandAccess::Def));
    }
    let (store, _, bytes) = kind.pointer_access()?;
    Some((
        u32::try_from(bytes).ok()?,
        if store {
            RegisterOperandAccess::Use
        } else {
            RegisterOperandAccess::Def
        },
    ))
}

pub(crate) fn fold_displacement(
    mut kind: SelectedInstructionKind,
    producer_offset: u32,
    architecture: target::Architecture,
    allow_unscaled: bool,
) -> Result<SelectedInstructionKind, AddressFoldError> {
    let (scale, _) = consumer_shape(kind).ok_or(AddressFoldError::UnsupportedInstruction)?;
    let unscaled_vector = allow_unscaled
        && architecture == target::Architecture::Aarch64
        && scale <= 16
        && kind.vector_metadata().is_some();
    let is_streaming_store = matches!(
        kind,
        SelectedInstructionKind::PackedStore128Streaming { .. }
    );
    let offset = displacement(&mut kind).ok_or(AddressFoldError::UnsupportedInstruction)?;
    let combined = offset
        .checked_add(producer_offset)
        .ok_or(AddressFoldError::UnsupportedOffset)?;
    // AArch64 `stnp d, d` encodes a 7-bit unsigned multiple of 8 bytes (0..=504).
    // x86-64 `PackedStore128Streaming` tests `base & 0xf`, which preserves
    // `(base + disp) & 0xf` iff `disp` is a 16-byte multiple fitting `i32`.
    if is_streaming_store {
        let valid_streaming = match architecture {
            target::Architecture::Aarch64 => combined.is_multiple_of(8) && combined <= 504,
            target::Architecture::X86_64 => {
                combined.is_multiple_of(16) && combined <= i32::MAX as u32
            }
            target::Architecture::Alpha
            | target::Architecture::Riscv64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => false,
        };
        if !valid_streaming {
            return Err(AddressFoldError::UnsupportedOffset);
        }
    } else if !(admitted_offset(combined, scale, architecture)
        || (unscaled_vector && combined <= 255))
    {
        // EVEX compresses multiples of 64 that fit disp8*64. Keep the byte
        // displacement intact so the encoder can use disp32 for every other value.
        return Err(AddressFoldError::UnsupportedOffset);
    }
    *offset = combined;
    Ok(kind)
}

pub(crate) const fn admitted_offset(
    combined: u32,
    scale: u32,
    architecture: target::Architecture,
) -> bool {
    match architecture {
        target::Architecture::Aarch64 => {
            if scale > 16 {
                return false;
            }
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
            .and_then(|visit_count| visit_count.checked_add(1))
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
    let (_, second_access) =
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
    let kind = fold_displacement(
        consumer.kind,
        producer_offset,
        plan.target.architecture,
        false,
    )?;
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

#[test]
fn wide_transfers_preserve_byte_displacements() {
    use SelectedInstructionKind::*;
    use target::Architecture::{Aarch64, X86_64};
    for (kind, width, access) in [
        (
            PackedLoad256 { byte_offset: 1 },
            32,
            RegisterOperandAccess::Def,
        ),
        (
            PackedStore256 { byte_offset: 1 },
            32,
            RegisterOperandAccess::Use,
        ),
        (
            PackedLoad512 { byte_offset: 1 },
            64,
            RegisterOperandAccess::Def,
        ),
        (
            PackedStore512 { byte_offset: 1 },
            64,
            RegisterOperandAccess::Use,
        ),
    ] {
        assert_eq!(consumer_shape(kind), Some((width, access)));
        for combined in [63, 64, 127 * 64, 128 * 64, i32::MAX as u32] {
            let result = fold_displacement(kind, combined - 1, X86_64, false).unwrap();
            assert_eq!(
                result.pointer_access(),
                Some((
                    access == RegisterOperandAccess::Use,
                    combined,
                    width as usize
                ))
            );
            assert_eq!(result.vector_metadata(), kind.vector_metadata());
        }
        for extra in [i32::MAX as u32, u32::MAX] {
            assert_eq!(
                fold_displacement(kind, extra, X86_64, true),
                Err(AddressFoldError::UnsupportedOffset)
            );
        }
        assert_eq!(
            fold_displacement(kind, width - 1, Aarch64, true),
            Err(AddressFoldError::UnsupportedOffset)
        );
    }
}
