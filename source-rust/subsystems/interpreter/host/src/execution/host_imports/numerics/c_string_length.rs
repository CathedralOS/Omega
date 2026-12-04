// Interpret exact C `strlen` bindings (`CStringLengthImport`) over the captured
// storage of their one borrowed byte argument. The length is the number of
// bytes before the first NUL; a string whose captured bytes hold no NUL, or
// whose prefix crosses uninitialized or unmodeled bytes, is refused rather
// than read past its storage.

use super::super::TerminalRuntimeError;
use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
    StructuralMultiplicity, StructuralTypeShape,
};

pub(in crate::execution::host_imports) struct CStringLengthImport {
    signature: TerminalImportSignature,
    input_layout: Option<NativeBorrowedStorageLayout>,
    result_type: IntegerType,
}

impl CStringLengthImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        if !matches_locator(binding)? {
            return Ok(None);
        }
        let invalid = TerminalRuntimeError::InvalidProvision;
        let result_type = IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| invalid("strlen result requires a 64-bit size_t"))?;
        let signature = TerminalImportSignature::from(declaration);
        let [input] = signature.structural_parameters.as_slice() else {
            return Err(invalid("strlen requires one borrowed text argument"));
        };
        if !signature.scalar_parameters.is_empty()
            || signature.result
                != BoundaryMachineResult::Scalar(ScalarType::Integer(result_type).into())
            || declaration.parameter_order != [BoundaryParameterKind::Structural]
            || !matches!(
                input.access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
            || input.multiplicity != StructuralMultiplicity::Unrestricted
            || !input.qualifications.is_empty()
            || !input.projected_qualifications.is_empty()
            || !declaration.reference_outputs.is_empty()
        {
            return Err(invalid(
                "strlen declaration differs from its exact borrowed-pointer and size_t ABI",
            ));
        }
        // A byte reference is captured as one scalar; a byte array needs the
        // exact native layout that places each of its bytes.
        let input_layout = match program
            .structural_type(input.structural_type)
            .map(|row| &row.shape)
        {
            Some(StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(word)))
                if word.bits() == Some(8) && !word.is_address() =>
            {
                None
            }
            Some(StructuralTypeShape::PrimitiveScalar(_)) => {
                return Err(invalid("strlen text argument is not a byte"));
            }
            _ => {
                let mut matching = layouts
                    .iter()
                    .filter(|layout| layout.structural_type == input.structural_type);
                let layout = matching
                    .next()
                    .ok_or(invalid("strlen text has no admitted native storage layout"))?
                    .clone();
                if matching.next().is_some() {
                    return Err(invalid("strlen text has ambiguous native storage layouts"));
                }
                Some(layout)
            }
        };
        super::super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: vec![ValueShape::integer(8, 8)],
                result: Some(ValueShape::integer(8, 8)),
            },
        )?;
        Ok(Some(Self {
            signature,
            input_layout,
            result_type,
        }))
    }
}

// Safe Rust over captured storage: nothing it touches outlives the call or
// reaches the host.
import_signature_via_clone!(CStringLengthImport, contained: |_adapter| true);

impl TerminalEffectHandler for CStringLengthImport {
    fn storage_requirements(
        &self,
        _: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: &[0],
        }
    }

    handle_effect_requires_dispatch!("strlen needs captured storage and typed completion");

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::super::refusal(
            "strlen invocation differs from its admitted storage/ABI contract",
        );
        let call = super::super::call_operands(effect, invalid)?;
        if !call.arguments.is_empty()
            || *call.result != self.signature.result
            || call.structural_arguments.len() != 1
            || !byte_buffers.is_empty()
        {
            return Err(invalid());
        }
        let captured = CapturedStorage::capture(
            0,
            buffers,
            self.signature.structural_parameters[0].access,
            self.input_layout.as_ref(),
            0,
            StorageTransfer::Observe,
        )?;
        // The prefix includes its NUL terminator, which `strlen` does not count.
        let length = captured.terminated_prefix()?.len() - 1;
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.result_type,
            value: IntegerValue::Unsigned(length as u128),
        }))
    }
}

fn matches_locator(binding: &NormalizedForeignCallBinding) -> Result<bool, TerminalRuntimeError> {
    super::super::matches_c_library_symbol(
        binding,
        b"strlen",
        &[b"/usr/lib/libSystem.B.dylib", b"libSystem.B.dylib"],
        Some(b"msvcrt.dll"),
    )
}
