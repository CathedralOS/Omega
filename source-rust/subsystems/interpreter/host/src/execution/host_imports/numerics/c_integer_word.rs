// We interpret exact `int f(int)` C library bindings (`abs`, `toupper`) over a
// signed 32-bit integer or single-scalar owned record envelope, allowing `Unit`
// results to discard the C return register.

use calling_conventions::{
    BoundaryCallingApplication, BoundaryValueGraph, CallSignature, ValueShape,
};
use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue,
    ScalarType,
};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue, TerminalStorageContents,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
};

use super::super::TerminalRuntimeError;
use super::super::native_word::native_word_envelope;

/// A C library function that takes and returns one `int`. Each computes its
/// result exactly as the C library does in the default "C" locale.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CIntegerWordFunction {
    Abs,
    ToUpper,
}

impl CIntegerWordFunction {
    const ALL: [Self; 2] = [Self::Abs, Self::ToUpper];

    fn symbol(self) -> &'static [u8] {
        match self {
            Self::Abs => b"abs",
            Self::ToUpper => b"toupper",
        }
    }

    fn evaluate(self, value: i128, word: IntegerType) -> Result<i128, TerminalEffectRejection> {
        match self {
            Self::Abs => value
                .checked_abs()
                .filter(|value| word.admits(IntegerValue::Signed(*value)))
                .ok_or_else(|| {
                    TerminalEffectRejection::new(
                        "abs argument has no representable C signed integer result",
                    )
                }),
            // C defines `toupper` only for EOF (-1) and values representable
            // as `unsigned char`; any other argument is undefined behavior.
            Self::ToUpper => match value {
                -1..=255 => Ok(match u8::try_from(value) {
                    Ok(byte) => i128::from(byte.to_ascii_uppercase()),
                    Err(_) => value,
                }),
                _ => Err(TerminalEffectRejection::new(
                    "toupper argument is neither EOF nor an unsigned char value",
                )),
            },
        }
    }
}

pub(in crate::execution::host_imports) struct CIntegerWordImport {
    boundary: BoundaryMachineId,
    function: CIntegerWordFunction,
    signature: TerminalImportSignature,
    word: IntegerType,
    payload: Option<Vec<CanonicalStructuralPathSegment>>, // Inner i32 path for single-field record arguments; None for bare scalars.
}

impl CIntegerWordImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        application: Option<&BoundaryCallingApplication>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(function) = matches_locator(binding)? else {
            return Ok(None);
        };
        let invalid = TerminalRuntimeError::InvalidProvision;
        let word = IntegerType::new(IntegerSign::Signed, 32)
            .map_err(|_| invalid("a C int function requires a signed 32-bit integer carrier"))?;
        let scalar = ScalarType::Integer(word);
        let signature = TerminalImportSignature::from(declaration);
        let result = if signature.result.is_unit() {
            None
        } else if signature.result == BoundaryMachineResult::Scalar(scalar.into()) {
            Some(ValueShape::integer(4, 4))
        } else {
            return Err(invalid(
                "a C int function result must be i32 or an explicitly discarded Unit",
            ));
        };
        let payload = if signature.scalar_parameters == [scalar]
            && signature.structural_parameters.is_empty()
            && declaration.parameter_order == [BoundaryParameterKind::Scalar]
        {
            None
        } else {
            let [parameter] = signature.structural_parameters.as_slice() else {
                return Err(invalid(
                    "a C int function requires exactly one signed integer-word argument",
                ));
            };
            if !signature.scalar_parameters.is_empty()
                || declaration.parameter_order != [BoundaryParameterKind::Structural]
                || parameter.access != StructuralAccess::Owned
            {
                return Err(invalid(
                    "a C int function cannot receive borrowed or multiple argument lanes",
                ));
            }
            Some(super::super::native_word::scalar_payload_path(
                program,
                parameter.structural_type,
                scalar,
            )?)
        };
        let application = application.ok_or(invalid(
            "a C int function requires its complete admitted calling application",
        ))?;
        if application.plan.plan() != &binding.boundary_entry_plan
            || application.commitment == [0; 32]
            || !application.opaque_applications.is_empty()
            || application.signature.parameters.len() != 1
            || application.signature.result.is_some() != result.is_some()
        {
            return Err(invalid(
                "a C int function calling application differs from its admitted signature",
            ));
        }
        let parameter = application.signature.parameters[0];
        let envelope = native_word_envelope(&application.signature, parameter).map_err(invalid)?;
        if envelope.byte_size != 4 || envelope.alignment != 4 {
            return Err(invalid(
                "a C int function native argument must occupy one aligned 32-bit integer word",
            ));
        }
        if let Some(root) = application.signature.result {
            let envelope = native_word_envelope(&application.signature, root).map_err(invalid)?;
            if envelope.byte_size != 4 || envelope.alignment != 4 || envelope.contains_record {
                return Err(invalid(
                    "a C int function native result must be one signed integer scalar",
                ));
            }
        }
        // A one-field record carries an integer but its calling convention can
        // assign it an aggregate placement. Check the published parameter shape.
        let parameter_shape = BoundaryValueGraph {
            shapes: &application.signature.shapes,
            fields: &application.signature.fields,
        }
        .classify(parameter, binding.boundary_entry_plan.call.policy)
        .map_err(|diagnostic| {
            TerminalRuntimeError::missing("runtime-host-foreign-call-abi", diagnostic)
        })?;
        super::super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: vec![parameter_shape],
                result,
            },
        )?;
        Ok(Some(Self {
            boundary: declaration.id,
            function,
            signature,
            word,
            payload,
        }))
    }
}

// Safe Rust over copied scalars and captured storage: nothing it touches
// outlives the call or reaches the host.
import_signature_via_clone!(CIntegerWordImport, contained: |_adapter| true);

impl TerminalEffectHandler for CIntegerWordImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary && self.payload.is_some() {
                &[0]
            } else {
                &[]
            },
        }
    }

    handle_effect_requires_dispatch!("a C int function requires exact typed result dispatch");

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::super::refusal(
            "C int function arguments do not match the expected integer signature",
        );
        let call = super::super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !byte_buffers.is_empty()
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
            || call.byte_sequence_arguments.iter().any(Option::is_some)
        {
            return Err(invalid());
        }
        let value = if let Some(path) = &self.payload {
            let [TerminalBoundaryStorageBuffer::Structural(buffer)] = storage else {
                return Err(invalid());
            };
            let [argument] = call.structural_arguments else {
                return Err(invalid());
            };
            let [cell] = buffer.values() else {
                return Err(invalid());
            };
            if !call.arguments.is_empty()
                || buffer.argument_index() != 0
                || buffer.access() != StructuralAccess::Owned
                || buffer.structural_type()
                    != self.signature.structural_parameters[0].structural_type
                || buffer.structural_type() != argument.structural_type
                || cell.path != *path
            {
                return Err(invalid());
            }
            let TerminalStorageContents::Scalar {
                value,
                stored_scalar,
            } = &cell.contents
            else {
                return Err(invalid());
            };
            if *stored_scalar != ScalarType::Integer(self.word) {
                return Err(invalid());
            }
            value
        } else {
            let [value] = call.arguments else {
                return Err(invalid());
            };
            if !call.structural_arguments.is_empty() || !storage.is_empty() {
                return Err(invalid());
            }
            value
        };
        let TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Signed(value),
        } = *value
        else {
            return Err(invalid());
        };
        if scalar_type != self.word || !self.word.admits(IntegerValue::Signed(value)) {
            return Err(invalid());
        }
        let computed = self.function.evaluate(value, self.word)?;
        if self.signature.result.is_unit() {
            Ok(TerminalEffectResult::Unit)
        } else {
            Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: self.word,
                value: IntegerValue::Signed(computed),
            }))
        }
    }
}

/// The C library function whose exact platform locator the binding names.
fn matches_locator(
    binding: &NormalizedForeignCallBinding,
) -> Result<Option<CIntegerWordFunction>, TerminalRuntimeError> {
    for function in CIntegerWordFunction::ALL {
        if super::super::matches_c_library_symbol(
            binding,
            function.symbol(),
            &[b"/usr/lib/libSystem.B.dylib", b"libSystem.B.dylib"],
            Some(b"msvcrt.dll"),
        )? {
            return Ok(Some(function));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::TargetProfile;

    fn pe_binding(
        profile: TargetProfile,
        library: &[u8],
        export: &[u8],
    ) -> NormalizedForeignCallBinding {
        let locator = target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::PeByName {
                library: library.to_vec(),
                export: export.to_vec(),
            },
            profile,
        )
        .unwrap();
        let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
            calling_conventions::CallingPolicy::native_for_target(profile.native_target()),
            &CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            },
        )
        .unwrap()
        .plan()
        .clone();
        NormalizedForeignCallBinding {
            mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator,
                receipt: [1; 32],
                requirement_identity: "Math::abs".into(),
            },
            boundary_entry_plan: plan,
        }
    }

    #[test]
    fn windows_x64_and_arm64_match_msvcrt_int_functions_and_reject_other_exports() {
        for profile in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            let matched = |library: &[u8], export: &[u8]| {
                matches_locator(&pe_binding(profile, library, export)).unwrap()
            };
            assert_eq!(
                matched(b"msvcrt.dll", b"abs"),
                Some(CIntegerWordFunction::Abs)
            );
            assert_eq!(
                matched(b"msvcrt.dll", b"toupper"),
                Some(CIntegerWordFunction::ToUpper)
            );
            assert_eq!(matched(b"kernel32.dll", b"abs"), None);
            assert_eq!(matched(b"msvcrt.dll", b"labs"), None);
            assert_eq!(matched(b"msvcrt.dll", b"tolower"), None);
        }
    }

    #[test]
    fn toupper_maps_only_ascii_lowercase_and_refuses_values_c_leaves_undefined() {
        let word = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let upper = |value| CIntegerWordFunction::ToUpper.evaluate(value, word);
        assert_eq!(upper(i128::from(b'f')).unwrap(), i128::from(b'F'));
        assert_eq!(upper(i128::from(b'z')).unwrap(), i128::from(b'Z'));
        for unchanged in [-1, 0, i128::from(b'4'), i128::from(b'F'), 0xe9, 255] {
            assert_eq!(upper(unchanged).unwrap(), unchanged);
        }
        assert!(upper(-2).is_err());
        assert!(upper(256).is_err());
        let absolute = |value| CIntegerWordFunction::Abs.evaluate(value, word);
        assert_eq!(absolute(-7).unwrap(), 7);
        assert!(absolute(i128::from(i32::MIN)).is_err());
    }
}
