// Implements MSVCRT `_setmode` over an invocation-private 3-slot translation
// mode table for standard descriptors 0..=2.

use calling_conventions::{CallSignature, ValueShape};
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryParameterKind};

use super::super::TerminalRuntimeError;

const O_TEXT: i128 = 0x4000;
const O_BINARY: i128 = 0x8000;
const O_WTEXT: i128 = 0x10000;
const O_U16TEXT: i128 = 0x20000;
const O_U8TEXT: i128 = 0x40000;

pub(in crate::execution::host_imports) struct DescriptorModeImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    result_type: IntegerType,
    modes: [i128; 3], // Per-descriptor modes for fds 0, 1, 2; initialized to `_O_TEXT` (0x4000).
}

impl DescriptorModeImport {
    pub(in crate::execution::host_imports) fn admit(
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        if !runtime_abi::descriptor_mode_import(locator) {
            return Ok(None);
        }
        let invalid = super::super::unprovisioned(
            "descriptor-mode adapter differs from its exact admitted declaration/ABI",
        );
        let word = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        if declaration.scalar_parameters != [ScalarType::Integer(word), ScalarType::Integer(word)]
            || !declaration.structural_parameters.is_empty()
            || declaration.result
                != terminal_psi::BoundaryMachineResult::Scalar(ScalarType::Integer(word).into())
            || declaration.parameter_order
                != [BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar]
        {
            return Err(invalid());
        }
        let signature = TerminalImportSignature::from(declaration);
        let native_signature = CallSignature {
            parameters: vec![ValueShape::integer(4, 4), ValueShape::integer(4, 4)],
            result: Some(ValueShape::integer(4, 4)),
        };
        super::super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &native_signature,
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            result_type: word,
            modes: [O_TEXT; 3],
        }))
    }

    fn result(&self, value: i128) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if !self.result_type.admits(IntegerValue::Signed(value)) {
            return Err(TerminalEffectRejection::new(
                "descriptor-mode result differs from the installed contract",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.result_type,
            value: IntegerValue::Signed(value),
        }))
    }
}

impl TerminalImportAdapter for DescriptorModeImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    // Safe Rust over copied values and invocation-private state.
    fn serves_contained_execution(&self) -> bool {
        true
    }
}

impl TerminalEffectHandler for DescriptorModeImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        let invalid =
            super::super::refusal("descriptor-mode operands differ from the installed contract");
        let call = super::super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
            || !byte_buffers.is_empty()
            || !storage_buffers.is_empty()
        {
            return Err(invalid());
        }
        let [
            TerminalScalarValue::Integer {
                scalar_type: descriptor_type,
                value: IntegerValue::Signed(descriptor),
            },
            TerminalScalarValue::Integer {
                scalar_type: mode_type,
                value: IntegerValue::Signed(mode),
            },
        ] = call.arguments
        else {
            return Err(invalid());
        };
        if *descriptor_type != self.result_type
            || *mode_type != self.result_type
            || !self.result_type.admits(IntegerValue::Signed(*descriptor))
            || !self.result_type.admits(IntegerValue::Signed(*mode))
        {
            return Err(invalid());
        }
        let previous = set_mode(&mut self.modes, *descriptor, *mode);
        self.result(previous)
    }
}

fn set_mode(modes: &mut [i128; 3], descriptor: i128, mode: i128) -> i128 {
    if !matches!(descriptor, 0..=2)
        || !matches!(mode, O_BINARY | O_TEXT | O_WTEXT | O_U16TEXT | O_U8TEXT)
    {
        return -1;
    }
    let slot = &mut modes[descriptor as usize];
    let previous = *slot;
    *slot = mode;
    match previous {
        // MSVCRT reports a previous Unicode translation mode as wide text.
        O_U16TEXT | O_U8TEXT => O_WTEXT,
        previous => previous,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejected_modes_leave_the_previous_descriptor_mode_intact() {
        let mut modes = [O_TEXT; 3];
        assert_eq!(set_mode(&mut modes, 1, 0x8000), O_TEXT);
        for invalid in [0, 0x1234, -1, 0x4001] {
            assert_eq!(set_mode(&mut modes, 1, invalid), -1);
        }
        assert_eq!(set_mode(&mut modes, 2, O_TEXT), O_TEXT);
        assert_eq!(set_mode(&mut modes, 1, O_TEXT), 0x8000);
        assert_eq!(set_mode(&mut modes, 3, 0x8000), -1);
    }

    #[test]
    fn all_unicode_translation_modes_report_wide_text_as_the_previous_mode() {
        let mut modes = [O_TEXT; 3];
        for unicode in [0x10000, 0x20000, 0x40000] {
            assert_eq!(set_mode(&mut modes, 1, unicode), O_TEXT);
            assert_eq!(set_mode(&mut modes, 1, O_TEXT), 0x10000);
        }
    }

    #[test]
    fn descriptor_mode_rejects_mismatched_boundary_and_overflowing_descriptor() {
        use semantic_vocabulary::{BlockId, MachineId, OperationId};
        use terminal_interpreter::TerminalEffectWait;
        use terminal_psi::{
            BoundaryCompletion, BoundaryMachineResult, SemanticFingerprint, TerminalModule,
            TerminalPsiIdentity,
        };

        let word = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let other_boundary = BoundaryMachineId::new(2).unwrap();
        let result = BoundaryMachineResult::Scalar(ScalarType::Integer(word).into());
        let mut adapter = DescriptorModeImport {
            signature: TerminalImportSignature {
                scalar_parameters: vec![ScalarType::Integer(word), ScalarType::Integer(word)],
                structural_parameters: Vec::new(),
                result: result.clone(),
                completion: BoundaryCompletion::NormalReturn,
                normal_qualifications: Vec::new(),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
            },
            boundary,
            result_type: word,
            modes: [O_TEXT; 3],
        };
        let make_effect =
            |target_boundary: BoundaryMachineId, descriptor: i128| TerminalEffect::BoundaryCall {
                float_evaluation:
                    terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
                site: TerminalEffectWait {
                    program: terminal_codec::TerminalExecutionIdentity::portable(
                        TerminalPsiIdentity {
                            vocabulary_marker: TerminalModule::for_entry(
                                MachineId::new(1).unwrap(),
                            )
                            .vocabulary_marker,
                            program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                        },
                    ),
                    machine: MachineId::new(1).unwrap(),
                    block: BlockId::new(1).unwrap(),
                    operation: OperationId::new(1).unwrap(),
                    boundary: target_boundary,
                },
                arguments: vec![
                    TerminalScalarValue::Integer {
                        scalar_type: word,
                        value: IntegerValue::Signed(descriptor),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: word,
                        value: IntegerValue::Signed(O_BINARY),
                    },
                ],
                structural_arguments: Vec::new(),
                byte_sequence_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                result: result.clone(),
            };
        let wrong_boundary_effect = make_effect(other_boundary, 1);
        assert!(
            adapter
                .handle_effect(
                    &wrong_boundary_effect,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        assert_eq!(adapter.modes, [O_TEXT; 3]);

        let overflowing_descriptor_effect = make_effect(boundary, i128::from(i32::MAX) + 1);
        assert!(
            adapter
                .handle_effect(
                    &overflowing_descriptor_effect,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        assert_eq!(adapter.modes, [O_TEXT; 3]);
    }
}
