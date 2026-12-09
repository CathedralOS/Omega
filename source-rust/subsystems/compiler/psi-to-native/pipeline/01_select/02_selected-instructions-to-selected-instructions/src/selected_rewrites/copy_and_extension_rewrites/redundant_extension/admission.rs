use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::IntegerValue;

use super::RedundantExtensionError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;

pub(crate) struct Admission<'source> {
    pub block_index: usize,
    pub extension_index: usize,
    pub extension_id: SelectedInstructionId,
    pub provenance: SelectedInstructionProvenance,
    pub value: VirtualRegisterId,
    pub output: VirtualRegisterId,
    pub copy: &'source RegisterInstructionConstraint,
}

use crate::selected_rewrites::rewrites::block_edges::member_position;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Extension {
    Zero { width: u8 },
    Sign { width: u8 },
}

fn extension(kind: SelectedInstructionKind) -> Option<Extension> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted integer-extension recognizer; non-extend kinds return None.
    Some(match kind {
        SelectedInstructionKind::ZeroExtendU8 => Extension::Zero { width: 8 },
        SelectedInstructionKind::ZeroExtendU16 => Extension::Zero { width: 16 },
        SelectedInstructionKind::ZeroExtendU32 => Extension::Zero { width: 32 },
        SelectedInstructionKind::SignExtendI8 => Extension::Sign { width: 8 },
        SelectedInstructionKind::SignExtendI16 => Extension::Sign { width: 16 },
        SelectedInstructionKind::SignExtendI32 => Extension::Sign { width: 32 },
        _ => return None,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Normalization {
    ZeroExtended { width: u8 },
    SignExtended { width: u8 },
    MeaningfulLow { width: u8 },
    Pattern(u64),
}

fn producer_normalization(
    kind: SelectedInstructionKind,
    defined_operand: u16,
) -> Option<Normalization> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted width-normalizing producer recognizer; other producers return None conservatively.
    Some(match kind {
        SelectedInstructionKind::Load8 { .. } | SelectedInstructionKind::Load8Indexed => {
            Normalization::ZeroExtended { width: 8 }
        }
        SelectedInstructionKind::Load16 { .. } => Normalization::ZeroExtended { width: 16 },
        SelectedInstructionKind::Load32 { .. } => Normalization::ZeroExtended { width: 32 },
        SelectedInstructionKind::LoadPacked { width, .. } if defined_operand == 1 => {
            Normalization::MeaningfulLow {
                width: width.byte_size() * 8,
            }
        }
        SelectedInstructionKind::ZeroExtendU8 => Normalization::ZeroExtended { width: 8 },
        SelectedInstructionKind::ZeroExtendU16 => Normalization::ZeroExtended { width: 16 },
        SelectedInstructionKind::ZeroExtendU32 => Normalization::MeaningfulLow { width: 32 },
        SelectedInstructionKind::SignExtendI8 => Normalization::SignExtended { width: 8 },
        SelectedInstructionKind::SignExtendI16 => Normalization::SignExtended { width: 16 },
        SelectedInstructionKind::SignExtendI32 => Normalization::SignExtended { width: 32 },
        SelectedInstructionKind::Float32ToBits => Normalization::MeaningfulLow { width: 32 },
        SelectedInstructionKind::MaterializeBooleanEqual
        | SelectedInstructionKind::MaterializeBooleanU64LessThan
        | SelectedInstructionKind::MaterializeBooleanI64LessThan
        | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
            Normalization::ZeroExtended { width: 1 }
        }
        SelectedInstructionKind::MaterializeI64 { value } => {
            let pattern = match value {
                IntegerValue::Signed(value) => value as i64 as u64,
                IntegerValue::Unsigned(value) => value as u64,
            };
            Normalization::Pattern(pattern)
        }
        _ => return None,
    })
}

fn identity(extension: Extension, normalization: Normalization) -> bool {
    match (extension, normalization) {
        (Extension::Zero { width }, Normalization::ZeroExtended { width: n }) => n <= width,
        (Extension::Zero { width: 32 }, Normalization::MeaningfulLow { width: n }) => n <= 32,
        (Extension::Zero { .. }, Normalization::MeaningfulLow { .. }) => false,
        (Extension::Zero { width }, Normalization::Pattern(pattern)) => pattern < (1u64 << width),
        (Extension::Zero { .. }, Normalization::SignExtended { .. }) => false,
        (Extension::Sign { width }, Normalization::SignExtended { width: n }) => n <= width,
        (Extension::Sign { width }, Normalization::ZeroExtended { width: n }) => n < width,
        (Extension::Sign { width }, Normalization::Pattern(pattern)) => {
            let shift = 64 - u32::from(width);
            (((pattern << shift) as i64) >> shift) as u64 == pattern
        }
        (Extension::Sign { .. }, Normalization::MeaningfulLow { .. }) => false,
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    extension_id: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, RedundantExtensionError> {
    let (plan, function) = crate::selected_rewrites::rewrites::plan_function(
        source,
        function_index,
        environment,
        || RedundantExtensionError::SourceMismatch,
    )?;
    let (block_index, extension_index) =
        member_position(function, extension_id).ok_or(RedundantExtensionError::SourceMismatch)?;
    let extension_instruction = &function.blocks[block_index].instructions[extension_index];
    if crate::selected_rewrites::rewrites::belongs_to_normalized_foreign_call(
        function,
        extension_instruction,
    ) {
        return Err(RedundantExtensionError::UnsupportedInstruction);
    }
    let form = extension(extension_instruction.kind)
        .ok_or(RedundantExtensionError::UnsupportedInstruction)?;
    let Some((use_operand, def_operand)) = crate::selected_rewrites::rewrites::carrier_pair(
        extension_instruction,
        RegisterOperandAccess::Def,
    ) else {
        return Err(RedundantExtensionError::UnsupportedInstruction);
    };
    let value = use_operand.virtual_register;
    let output = def_operand.virtual_register;
    if value == output {
        return Err(RedundantExtensionError::UnsupportedUse);
    }
    let find_register = |register| function.virtual_register(register);
    let value_register =
        find_register(value).ok_or(RedundantExtensionError::UnsupportedProducer)?;
    let output_register = find_register(output).ok_or(RedundantExtensionError::UnsupportedUse)?;
    let defines_here = |instruction: SelectedInstructionId, operand: u16| {
        matches!(
            output_register.origin,
            VirtualRegisterOrigin::InstructionResult {
                instruction: origin,
                ..
            } if origin == instruction
        ) || matches!(
            output_register.origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: origin,
                operand: origin_operand,
            } if origin == instruction && origin_operand == operand
        )
    };
    if !defines_here(extension_id, def_operand.operand)
        || output_register.entry_fixed_view.is_some()
    {
        return Err(RedundantExtensionError::UnsupportedUse);
    }
    let row = environment
        .constraint(extension_instruction.constraint)
        .ok_or(RedundantExtensionError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) || row.operands[0].class != value_register.class
        || row.operands[1].class != output_register.class
    {
        return Err(RedundantExtensionError::ConstraintMismatch);
    }
    let mut producers = function.blocks.iter().flat_map(|block| {
        block.instructions.iter().filter(|instruction| {
            instruction.operands.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Use && operand.virtual_register == value
            })
        })
    });
    let producer = producers
        .next()
        .ok_or(RedundantExtensionError::UnsupportedProducer)?;
    if producers.next().is_some() {
        return Err(RedundantExtensionError::UnsupportedProducer);
    }
    let mut defined = producer.operands.iter().filter(|operand| {
        operand.access != RegisterOperandAccess::Use && operand.virtual_register == value
    });
    let Some(defined_operand) = defined.next() else {
        return Err(RedundantExtensionError::UnsupportedProducer);
    };
    if defined.next().is_some() {
        return Err(RedundantExtensionError::UnsupportedProducer);
    }
    let normalization = producer_normalization(producer.kind, defined_operand.operand)
        .ok_or(RedundantExtensionError::UnsupportedProducer)?;
    if !identity(form, normalization) {
        return Err(RedundantExtensionError::UnsupportedProducer);
    }
    let copy = crate::selected_rewrites::rewrites::integer_copy_row(
        environment,
        value_register.class,
        output_register.class,
        || RedundantExtensionError::ConstraintMismatch,
    )?;
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            function.blocks.iter().try_fold(total, |total, block| {
                total.checked_add(block.instructions.len())
            })
        })
        .ok_or(RedundantExtensionError::IdentityOverflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || RedundantExtensionError::IdentityOverflow,
        || RedundantExtensionError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        block_index,
        extension_index,
        extension_id,
        provenance: extension_instruction.provenance.clone(),
        value,
        output,
        copy,
    })
}

pub(crate) fn rewritten(admitted: &Admission<'_>) -> SelectedInstruction {
    crate::selected_rewrites::rewrites::selected_operands::copy_shaped(
        admitted.extension_id,
        SelectedInstructionKind::CopyI64,
        admitted.copy,
        admitted.value,
        admitted.output,
        admitted.provenance.clone(),
    )
}
