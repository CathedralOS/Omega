// Support module for `redundant_extension`: validates that an integer zero- or
// sign-extension is an identity over a unique width-normalizing producer and
// builds the replacement `CopyI64` instruction.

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
    pub block_index: usize, // Block containing the redundant extension instruction.
    pub extension_index: usize, // Instruction index of the extension within `block_index`.
    pub extension_id: SelectedInstructionId,
    pub provenance: SelectedInstructionProvenance,
    pub value: VirtualRegisterId, // Normalized input register from the unique producer.
    pub output: VirtualRegisterId, // Destination register of the extension, preserved by the replacement copy.
    pub copy: &'source RegisterInstructionConstraint, // Validated `CopyI64` constraint row matching both register classes.
}

use crate::selected_rewrites::rewrites::block_edges::member_position;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Extension {
    Zero { width: u8 },
    Sign { width: u8 },
}

const fn extension(kind: SelectedInstructionKind) -> Option<Extension> {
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
        | SelectedInstructionKind::MaterializeBooleanNotEqual
        | SelectedInstructionKind::MaterializeBooleanU64LessThan
        | SelectedInstructionKind::MaterializeBooleanI64LessThan
        | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
            Normalization::ZeroExtended { width: 1 }
        }
        SelectedInstructionKind::MaterializeI64 { value } => {
            let pattern = match value {
                IntegerValue::Signed(value) => i64::try_from(value).ok()? as u64,
                IntegerValue::Unsigned(value) => u64::try_from(value).ok()?,
            };
            Normalization::Pattern(pattern)
        }
        _ => return None,
    })
}

const fn identity(extension: Extension, normalization: Normalization) -> bool {
    match (extension, normalization) {
        (Extension::Zero { width }, Normalization::ZeroExtended { width: known_width }) => {
            known_width <= width
        }
        (Extension::Zero { width: 32 }, Normalization::MeaningfulLow { width: known_width }) => {
            known_width <= 32
        }
        (Extension::Zero { .. }, Normalization::MeaningfulLow { .. }) => false,
        (Extension::Zero { width }, Normalization::Pattern(pattern)) => pattern < (1u64 << width),
        (Extension::Zero { .. }, Normalization::SignExtended { .. }) => false,
        (Extension::Sign { width }, Normalization::SignExtended { width: known_width }) => {
            known_width <= width
        }
        (Extension::Sign { width }, Normalization::ZeroExtended { width: known_width }) => {
            known_width < width
        }
        (Extension::Sign { width }, Normalization::Pattern(pattern)) => {
            let shift = 64 - width as u32;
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
    if value_register.origin.is_entry_defined()
        || value_register.entry_fixed_view.is_some()
        || matches!(
            value_register.origin,
            VirtualRegisterOrigin::BlockParameter { .. }
        )
    {
        return Err(RedundantExtensionError::UnsupportedProducer);
    }
    let mut unique_producer: Option<(&SelectedInstruction, u16)> = None;
    for block in &function.blocks {
        for instruction in &block.instructions {
            for operand in &instruction.operands {
                if operand.access != RegisterOperandAccess::Use && operand.virtual_register == value
                {
                    if unique_producer.is_some() {
                        return Err(RedundantExtensionError::UnsupportedProducer);
                    }
                    unique_producer = Some((instruction, operand.operand));
                }
            }
        }
        let terminator = selected_instructions::terminator_instruction(&block.terminator);
        if terminator.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use && operand.virtual_register == value
        }) {
            return Err(RedundantExtensionError::UnsupportedProducer);
        }
        for successor in
            crate::selected_rewrites::successors::terminator_successors(&block.terminator)
        {
            if successor.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { parameter, .. }
                        if parameter == value
                )
            }) {
                return Err(RedundantExtensionError::UnsupportedProducer);
            }
            if let Some(case) = &successor.structural_case
                && case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            parameter,
                            ..
                        } | selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } if parameter == value
                    )
                })
            {
                return Err(RedundantExtensionError::UnsupportedProducer);
            }
        }
    }
    let Some((producer, defined_operand)) = unique_producer else {
        return Err(RedundantExtensionError::UnsupportedProducer);
    };
    let normalization = producer_normalization(producer.kind, defined_operand)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::SelectedProgramRef;
    use crate::selected_rewrites::test_support::caller_and_callee;
    use register_environment::baseline_target_register_environment;
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{
        SelectedBlockId, SelectedProgram, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{EdgeId, ValueId};
    use std::sync::Arc;

    fn run_admit(
        function: &selected_instructions::SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
        extension_id: SelectedInstructionId,
    ) -> Result<(), RedundantExtensionError> {
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = environment.target();
        plan.entry = function.machine;
        plan.functions = vec![function.clone()].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
        };
        let budget = OptimizationWorkBudget::new(1, 1, 1000, 1, 1).unwrap();
        admit(
            &SelectedProgramRef::new(&program),
            0,
            extension_id,
            environment,
            budget,
        )
        .map(|_| ())
    }

    #[test]
    fn rejects_entry_defined_and_edge_defined_value_alongside_normalizing_producer() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut base_fn = caller_and_callee(&environment).caller;
        let address = VirtualRegisterId(0);
        let value = VirtualRegisterId(1);
        let output = VirtualRegisterId(2);
        let mut out_vreg = base_fn.virtual_register(address).unwrap().clone();
        out_vreg.id = output;
        out_vreg.origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(1),
            source_value: ValueId::new(9).unwrap(),
        };
        out_vreg.entry_fixed_view = None;
        base_fn.virtual_registers.push(out_vreg);
        base_fn.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(0),
            source_value: ValueId::new(8).unwrap(),
        };
        base_fn.virtual_registers[1].entry_fixed_view = None;

        let load8 = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::Load8 { byte_offset: 0 },
            environment.constraint(keys.load8.unwrap()).unwrap(),
            &[address, value],
        );
        let zext8 = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::ZeroExtendU8,
            environment.constraint(keys.copy_i64).unwrap(),
            &[value, output],
        );
        base_fn.blocks[0].instructions = vec![load8, zext8];

        // Positive twin: `value` is uniquely defined by `Load8`.
        assert_eq!(
            run_admit(&base_fn, &environment, SelectedInstructionId(1)),
            Ok(())
        );

        // Negative twin 1: `value` is also an `EntryParameter` (2 defs: entry + Load8).
        let mut entry_fn = base_fn.clone();
        entry_fn.virtual_registers[1].origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(8).unwrap(),
            parameter_index: 1,
        };
        assert_eq!(
            run_admit(&entry_fn, &environment, SelectedInstructionId(1)),
            Err(RedundantExtensionError::UnsupportedProducer)
        );

        // Negative twin 2: `value` is also defined on a CFG edge binding.
        let mut edge_fn = base_fn.clone();
        let jump_instruction = instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::Jump,
            environment.constraint(keys.jump).unwrap(),
            &[],
        );
        edge_fn.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: jump_instruction,
            successor: SelectedSuccessor {
                block: SelectedBlockId(0),
                psi_edge: Some(EdgeId::new(1).unwrap()),
                source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: vec![SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(1).unwrap(),
                        parameter: ValueId::new(8).unwrap(),
                        scalar_type: base_fn.virtual_registers[1].scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: address,
                        parameter: value,
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        assert_eq!(
            run_admit(&edge_fn, &environment, SelectedInstructionId(1)),
            Err(RedundantExtensionError::UnsupportedProducer)
        );

        // Negative twin 3: `value` carries a BlockParameter origin.
        let mut block_param_fn = base_fn.clone();
        block_param_fn.virtual_registers[1].origin = VirtualRegisterOrigin::BlockParameter {
            block: SelectedBlockId(0),
            source_value: ValueId::new(8).unwrap(),
            parameter_index: 0,
        };
        assert_eq!(
            run_admit(&block_param_fn, &environment, SelectedInstructionId(1)),
            Err(RedundantExtensionError::UnsupportedProducer)
        );
    }

    #[test]
    fn producer_normalization_rejects_out_of_range_128_bit_materialize_i64() {
        assert_eq!(
            producer_normalization(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(u64::MAX) + 1),
                },
                0,
            ),
            None
        );
        assert_eq!(
            producer_normalization(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(i128::from(i64::MAX) + 1),
                },
                0,
            ),
            None
        );
        assert_eq!(
            producer_normalization(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(255),
                },
                0,
            ),
            Some(Normalization::Pattern(255))
        );
    }
}
