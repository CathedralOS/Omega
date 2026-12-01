// Interpret exact C `abs` bindings (`AbsoluteValueImport`) over their admitted
// signed 32-bit integer word. A public one-scalar record acts as a by-value ABI
// envelope whose captured payload is read through the normal boundary storage
// interface, and a `Unit` result explicitly discards the C return register.

use calling_conventions::{
    BoundaryCallingApplication, BoundaryValueGraph, CallSignature, ValueShape,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue, ScalarType,
};
use target::TargetProfile;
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

pub(in crate::execution::host_imports) struct AbsoluteValueImport {
    signature: TerminalImportSignature,
    word: IntegerType,
    payload: Option<Vec<CanonicalStructuralPathSegment>>,
}

impl AbsoluteValueImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        application: Option<&BoundaryCallingApplication>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        if !matches_locator(binding)? {
            return Ok(None);
        }
        let invalid = TerminalRuntimeError::InvalidProvision;
        let word = IntegerType::new(IntegerSign::Signed, 32)
            .map_err(|_| invalid("abs requires a signed 32-bit integer carrier"))?;
        let scalar = ScalarType::Integer(word);
        let signature = TerminalImportSignature::from(declaration);
        let result = if signature.result.is_unit() {
            None
        } else if signature.result == BoundaryMachineResult::Scalar(scalar.into()) {
            Some(ValueShape::integer(4, 4))
        } else {
            return Err(invalid(
                "abs result must be i32 or an explicitly discarded Unit",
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
                    "abs requires exactly one signed integer-word argument",
                ));
            };
            if !signature.scalar_parameters.is_empty()
                || declaration.parameter_order != [BoundaryParameterKind::Structural]
                || parameter.access != StructuralAccess::Owned
            {
                return Err(invalid(
                    "abs cannot receive borrowed or multiple argument lanes",
                ));
            }
            Some(super::super::native_word::scalar_payload_path(
                program,
                parameter.structural_type,
                scalar,
            )?)
        };
        let application = application.ok_or(invalid(
            "abs requires its complete admitted calling application",
        ))?;
        if application.plan.plan() != &binding.boundary_entry_plan
            || application.commitment == [0; 32]
            || !application.opaque_applications.is_empty()
            || application.signature.parameters.len() != 1
            || application.signature.result.is_some() != result.is_some()
        {
            return Err(invalid(
                "abs calling application differs from its admitted signature",
            ));
        }
        let parameter = application.signature.parameters[0];
        let envelope = native_word_envelope(&application.signature, parameter).map_err(invalid)?;
        if envelope.byte_size != 4 || envelope.alignment != 4 {
            return Err(invalid(
                "abs native argument must occupy one aligned 32-bit integer word",
            ));
        }
        if let Some(root) = application.signature.result {
            let envelope = native_word_envelope(&application.signature, root).map_err(invalid)?;
            if envelope.byte_size != 4 || envelope.alignment != 4 || envelope.contains_record {
                return Err(invalid(
                    "abs native result must be one signed integer scalar",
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
            signature,
            word,
            payload,
        }))
    }
}

// Safe Rust over copied scalars and captured storage: nothing it touches
// outlives the call or reaches the host.
import_signature_via_clone!(AbsoluteValueImport, contained: |_adapter| true);

impl TerminalEffectHandler for AbsoluteValueImport {
    fn storage_requirements(
        &self,
        _: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if self.payload.is_some() { &[0] } else { &[] },
        }
    }

    handle_effect_requires_dispatch!("abs requires exact typed result dispatch");

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::super::refusal("abs operands differ from the admitted integer-word contract");
        let call = super::super::call_operands(effect, invalid)?;
        if *call.result != self.signature.result || !byte_buffers.is_empty() {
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
        let absolute = value
            .checked_abs()
            .filter(|value| self.word.admits(IntegerValue::Signed(*value)))
            .ok_or_else(|| {
                TerminalEffectRejection::new(
                    "abs argument has no representable C signed integer result",
                )
            })?;
        if self.signature.result.is_unit() {
            Ok(TerminalEffectResult::Unit)
        } else {
            Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: self.word,
                value: IntegerValue::Signed(absolute),
            }))
        }
    }
}

fn matches_locator(binding: &NormalizedForeignCallBinding) -> Result<bool, TerminalRuntimeError> {
    let Some(locator) = binding.foreign_import_locator() else {
        return Ok(false);
    };
    let target = locator.target();
    let candidates = match target {
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
            vec![target::ForeignLocatorCandidate::PeByName {
                library: b"msvcrt.dll".to_vec(),
                export: b"abs".to_vec(),
            }]
        }
        TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
            vec![target::ForeignLocatorCandidate::ElfVersioned {
                object: b"libc.so.6".to_vec(),
                symbol: b"abs".to_vec(),
                version: if target == TargetProfile::LinuxX64 {
                    b"GLIBC_2.2.5".to_vec()
                } else {
                    b"GLIBC_2.17".to_vec()
                },
            }]
        }
        TargetProfile::MacosArm64 | TargetProfile::MacosX64 => [
            b"/usr/lib/libSystem.B.dylib".as_slice(),
            b"libSystem.B.dylib".as_slice(),
        ]
        .into_iter()
        .map(
            |library| target::ForeignLocatorCandidate::MachODylibSymbol {
                install_name: library.to_vec(),
                symbol: b"_abs".to_vec(),
            },
        )
        .collect(),
        _ => return Ok(false),
    };
    for candidate in candidates {
        let offered = target::normalize_foreign_locator(candidate, target).map_err(|_| {
            TerminalRuntimeError::InvalidProvision(
                "abs implementation has an invalid native locator",
            )
        })?;
        if offered == *locator {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn windows_x64_and_arm64_match_msvcrt_abs_and_reject_other_exports() {
        for profile in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            assert!(matches_locator(&pe_binding(profile, b"msvcrt.dll", b"abs")).unwrap());
            assert!(!matches_locator(&pe_binding(profile, b"kernel32.dll", b"abs")).unwrap());
            assert!(!matches_locator(&pe_binding(profile, b"msvcrt.dll", b"labs")).unwrap());
        }
    }
}
