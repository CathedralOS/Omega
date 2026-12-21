// We admit and execute exact Unix C `strtol` bindings over captured typed
// storage, authenticating the returned `endptr` byte offset before publishing
// the reference output.

use super::super::TerminalRuntimeError;
use super::super::borrowed_storage::{CapturedStorage, PointerOutputPlan, StorageTransfer};
use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind,
    BoundaryReferenceDestination, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape,
};

pub(in crate::execution::host_imports) struct IntegerParsingImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    input_layout: Option<NativeBorrowedStorageLayout>, // None for a single-byte primitive loan; Some for an array/record layout.
    output_path: Vec<StructuralPathSegment>,
    output_access: StructuralAccess,
    output_plan: PointerOutputPlan, // Verifies writing endptr does not overlap other active output fields.
    base_type: IntegerType,
    result_type: IntegerType,
}

impl IntegerParsingImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        if !matches_locator(binding) {
            return Ok(None);
        }
        let invalid = TerminalRuntimeError::InvalidProvision;
        let base_type = IntegerType::new(IntegerSign::Signed, 32)
            .map_err(|_| invalid("strtol base requires i32"))?;
        let result_type = IntegerType::new(IntegerSign::Signed, 64)
            .map_err(|_| invalid("strtol result requires Unix C long"))?;
        let [input, output] = declaration.structural_parameters.as_slice() else {
            return Err(invalid(
                "strtol requires input and output storage arguments",
            ));
        };
        if declaration.scalar_parameters != [ScalarType::Integer(base_type)]
            || declaration.result
                != BoundaryMachineResult::Scalar(ScalarType::Integer(result_type).into())
            || declaration.parameter_order
                != [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Scalar,
                ]
            || !matches!(
                input.access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
            || output.access != StructuralAccess::MutableBorrow
            || [input, output].iter().any(|parameter| {
                parameter.multiplicity != StructuralMultiplicity::Unrestricted
                    || !parameter.qualifications.is_empty()
                    || !parameter.projected_qualifications.is_empty()
            })
        {
            return Err(invalid(
                "strtol declaration differs from its exact borrowed-pointer, pointer-output and base ABI",
            ));
        }
        let [reference_output] = declaration.reference_outputs.as_slice() else {
            return Err(invalid(
                "strtol needs one authenticated normal-completion reference output",
            ));
        };
        let sorted_types =
            super::super::SortedStructuralTypes(&program.module().types.structural_types);
        let endpoint = terminal_semantics::runtime_structural_path_tip(
            sorted_types,
            output.structural_type,
            &reference_output.path,
        )
        .ok_or(invalid("strtol output has no exact typed storage endpoint"))?;
        let StructuralTypeShape::Reference { referent, access } = endpoint.shape else {
            return Err(invalid(
                "strtol output storage endpoint is not a reference descriptor",
            ));
        };
        if reference_output.destination != BoundaryReferenceDestination::Parameter(1)
            || access != reference_output.access
            || !matches!(
                access,
                StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            )
            || (access != StructuralAccess::SharedBorrow
                && input.access != StructuralAccess::MutableBorrow)
            || reference_output.dependencies.is_empty()
            || !matches!(program.structural_type(referent).map(|row| &row.shape),
                Some(StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(word)))
                    if word.bits() == Some(8) && !word.is_address())
        {
            return Err(invalid(
                "strtol must publish a byte reference under its declared lifetime anchors",
            ));
        }
        let input_layout = if matches!(
            program
                .structural_type(input.structural_type)
                .map(|row| &row.shape),
            Some(StructuralTypeShape::PrimitiveScalar(_))
        ) {
            None
        } else {
            let mut matching = layouts
                .iter()
                .filter(|layout| layout.structural_type == input.structural_type);
            let layout = matching
                .next()
                .ok_or(invalid(
                    "strtol input has no admitted native storage layout",
                ))?
                .clone();
            if matching.next().is_some() {
                return Err(invalid("strtol input has ambiguous native storage layouts"));
            }
            Some(layout)
        };
        let mut output_layouts = layouts
            .iter()
            .filter(|layout| layout.structural_type == output.structural_type);
        let output_layout = output_layouts.next().ok_or(invalid(
            "strtol output has no admitted native storage layout",
        ))?;
        if output_layouts.next().is_some() {
            return Err(invalid(
                "strtol output has ambiguous native storage layouts",
            ));
        }
        let output_plan = PointerOutputPlan::prepare(
            program,
            output_layout,
            &reference_output.path,
            8,
        )
        .map_err(|reason| {
            TerminalRuntimeError::missing(
                "runtime-host-reference-output-layout",
                format!(
                    "strtol reference output differs from its native root pointer write: {reason:?}"
                ),
            )
        })?;
        let signature = TerminalImportSignature::from(declaration);
        super::super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: vec![
                    ValueShape::integer(8, 8),
                    ValueShape::integer(8, 8),
                    ValueShape::integer(4, 4),
                ],
                result: Some(ValueShape::integer(8, 8)),
            },
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            input_layout,
            output_path: reference_output.path.clone(),
            output_access: reference_output.access,
            output_plan,
            base_type,
            result_type,
        }))
    }
}

// Safe Rust over copied scalars and captured storage: nothing it touches
// outlives the call or reaches the host.
import_signature_via_clone!(IntegerParsingImport, contained: |_adapter| true);

impl TerminalEffectHandler for IntegerParsingImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary {
                &[0, 1]
            } else {
                &[]
            },
        }
    }

    handle_effect_requires_dispatch!("strtol needs captured storage and typed completion");

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::super::refusal("strtol call does not match the expected ABI signature");
        let call = super::super::call_operands(effect, invalid)?;
        let [
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Signed(base),
            },
        ] = call.arguments
        else {
            return Err(invalid());
        };
        if *call.boundary != self.boundary
            || *scalar_type != self.base_type
            || !self.base_type.admits(IntegerValue::Signed(*base))
            || *call.result != self.signature.result
            || call.structural_arguments.len() != 2
            || call.structural_arguments[0].structural_type
                != self.signature.structural_parameters[0].structural_type
            || call.structural_arguments[1].structural_type
                != self.signature.structural_parameters[1].structural_type
            || !matches!(call.byte_sequence_arguments, [None, None])
            || !byte_buffers.is_empty()
            || buffers.len() != 2
        {
            return Err(invalid());
        }
        let TerminalBoundaryStorageBuffer::Structural(output) = &buffers[1] else {
            return Err(invalid());
        };
        if output.argument_index() != 1
            || output.structural_type() != self.signature.structural_parameters[1].structural_type
        {
            return Err(invalid());
        }
        self.output_plan.validate(output)?;
        let base = i32::try_from(*base).map_err(|_| invalid())?;
        let captured = CapturedStorage::capture(
            0,
            &buffers[..1],
            self.signature.structural_parameters[0].access,
            self.input_layout.as_ref(),
            0,
            StorageTransfer::Observe,
        )?;
        let (value, offset) = runtime_abi::parse_host_long(captured.terminated_prefix()?, base)
            .ok_or_else(|| {
                TerminalEffectRejection::new("strtol native result has no captured input endpoint")
            })?;
        let path = captured.byte_path_at(offset)?;
        let selection = buffers[0].select_reference(&path, self.output_access)?;
        let TerminalBoundaryStorageBuffer::Structural(output) = &mut buffers[1] else {
            return Err(invalid());
        };
        if output.argument_index() != 1
            || output.structural_type() != self.signature.structural_parameters[1].structural_type
        {
            return Err(invalid());
        }
        output.replace_reference_address(&self.output_path, selection)?;
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.result_type,
            value: IntegerValue::Signed(i128::from(value)),
        }))
    }
}

fn matches_locator(binding: &NormalizedForeignCallBinding) -> bool {
    let Some(locator) = binding.foreign_import_locator() else {
        return false;
    };
    let target = locator.target();
    if TargetProfile::host_if_supported() != Some(target) {
        return false;
    }
    match target {
        TargetProfile::MacosArm64 | TargetProfile::MacosX64 => matches!(
            locator.locator(),
            target::ForeignLocatorCandidate::MachODylibSymbol {
                install_name,
                symbol,
            } if install_name.as_slice() == b"/usr/lib/libSystem.B.dylib"
                && symbol.as_slice() == b"_strtol"
        ),
        TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
            let expected_version: &[u8] = if target == TargetProfile::LinuxX64 {
                b"GLIBC_2.2.5"
            } else {
                b"GLIBC_2.17"
            };
            matches!(
                locator.locator(),
                target::ForeignLocatorCandidate::ElfVersioned {
                    object,
                    symbol,
                    version,
                } if object.as_slice() == b"libc.so.6"
                    && symbol.as_slice() == b"strtol"
                    && version.as_slice() == expected_version
            )
        }
        TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => false,
    }
}
