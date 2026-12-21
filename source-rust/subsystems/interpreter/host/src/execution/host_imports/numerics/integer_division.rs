// We admit and execute libc `lldiv` bindings over the shared two-word C record
// admission, returning typed quotient and remainder fields.

use super::super::super::super::TerminalRuntimeError;
use calling_conventions::BoundaryCallingApplication;
use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature, TerminalProgram,
    TerminalScalarValue,
};
use terminal_psi::BoundaryMachineDeclaration;

pub(in crate::execution::host_imports) type IntegerDivisionImport =
    super::super::scalar_record::ScalarRecordAdmission<2>;

impl IntegerDivisionImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        application: Option<&BoundaryCallingApplication>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        if !super::super::matches_platform_c_symbol(
            binding,
            b"lldiv",
            &[b"/usr/lib/libSystem.B.dylib".as_slice()],
            Some(b"api-ms-win-crt-utility-l1-1-0.dll".as_slice()),
        )? {
            return Ok(None);
        }
        let integer = IntegerType::new(IntegerSign::Signed, 64)
            .map_err(|_| TerminalRuntimeError::InvalidProvision("lldiv requires i64"))?;
        let scalar = ScalarType::Integer(integer);
        let admitted = super::super::scalar_record::admit_c_word_record(
            program,
            declaration,
            binding,
            application,
            &[scalar, scalar],
            [scalar, scalar],
        )?;
        Ok(Some(admitted))
    }
}

// Safe Rust over copied scalars and captured storage: nothing it touches
// outlives the call or reaches the host.
import_signature_via_clone!(IntegerDivisionImport, contained: |_adapter| true);

impl TerminalEffectHandler for IntegerDivisionImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        memory.require_empty()?;
        let invalid = super::super::refusal(
            "lldiv arguments or return type do not match the expected signature",
        );
        let call = super::super::call_operands(effect, invalid)?;
        let integer = IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
        let [
            TerminalScalarValue::Integer {
                scalar_type: left_type,
                value: IntegerValue::Signed(left),
            },
            TerminalScalarValue::Integer {
                scalar_type: right_type,
                value: IntegerValue::Signed(right),
            },
        ] = call.arguments
        else {
            return Err(invalid());
        };
        if *call.boundary != self.boundary
            || *left_type != integer
            || *right_type != integer
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
            || *call.result != self.signature.result
        {
            return Err(invalid());
        }
        let numerator = i64::try_from(*left).map_err(|_| invalid())?;
        let denominator = i64::try_from(*right).map_err(|_| invalid())?;
        let actual =
            runtime_abi::host_integer_division(numerator, denominator).ok_or_else(|| {
                TerminalEffectRejection::new("lldiv host unavailable or C quotient undefined")
            })?;
        Ok(TerminalEffectResult::Aggregate(
            TerminalAggregateValue::from_scalars(
                self.structural_type,
                None,
                vec![
                    (
                        vec![Path::Field(self.fields[0])],
                        TerminalScalarValue::Integer {
                            scalar_type: integer,
                            value: IntegerValue::Signed(actual.quotient.into()),
                        },
                    ),
                    (
                        vec![Path::Field(self.fields[1])],
                        TerminalScalarValue::Integer {
                            scalar_type: integer,
                            value: IntegerValue::Signed(actual.remainder.into()),
                        },
                    ),
                ],
            ),
        ))
    }
}
