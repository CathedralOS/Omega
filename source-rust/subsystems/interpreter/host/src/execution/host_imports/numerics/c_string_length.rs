// We interpret exact C `strlen` bindings (`CStringLengthImport`) over captured
// byte arrays or single-byte loans into an original allocation, refusing strings
// without an in-bounds NUL terminator.

use super::super::TerminalRuntimeError;
use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue,
    ScalarType,
};
use std::rc::Rc;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalInvocationScalar, TerminalOriginalScalarBackings,
    TerminalOriginalStorageRequest, TerminalProgram, TerminalScalarBacking, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
    StructuralMultiplicity, StructuralTypeShape,
};

pub(in crate::execution::host_imports) struct CStringLengthImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    input_layout: Option<NativeBorrowedStorageLayout>, // None for a single-byte loan (measured via original_length); Some for a byte array.
    result_type: IntegerType,
    original_length: Option<u128>, // Measured over a byte loan's original allocation and consumed by that call.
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
            boundary: declaration.id,
            input_layout,
            result_type,
            original_length: None,
        }))
    }
}

// Safe Rust over captured storage: nothing it touches outlives the call or
// reaches the host.
import_signature_via_clone!(CStringLengthImport, contained: |_adapter| true);

impl TerminalEffectHandler for CStringLengthImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        if boundary != self.boundary {
            return terminal_interpreter::TerminalCallStorageRequirements {
                original: false,
                arguments: &[],
            };
        }
        terminal_interpreter::TerminalCallStorageRequirements {
            original: self.input_layout.is_none(),
            arguments: &[0],
        }
    }

    fn prepare_original_storage(
        &mut self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        requests: &[TerminalOriginalStorageRequest],
    ) -> Result<TerminalOriginalScalarBackings, TerminalEffectRejection> {
        if boundary != self.boundary {
            return Err(TerminalEffectRejection::new(
                "strlen original storage differs from its admitted boundary",
            ));
        }
        let [request] = requests else {
            return Err(TerminalEffectRejection::new(
                "strlen original storage needs exactly its one byte loan",
            ));
        };
        let [loaned] = request.values() else {
            return Err(TerminalEffectRejection::new(
                "strlen original storage lends more than one byte",
            ));
        };
        if self.input_layout.is_some()
            || request.argument_index() != 0
            || self.original_length.is_some()
        {
            return Err(TerminalEffectRejection::new(
                "strlen original storage differs from its admitted byte loan",
            ));
        }
        self.original_length = Some(terminated_length(
            loaned.path(),
            std::iter::once(loaned).chain(request.allocation_contents()),
        )?);
        // `strlen` only reads, so the loaned byte keeps its value in a host cell.
        let backing: Rc<dyn TerminalScalarBacking> =
            Rc::new(TerminalInvocationScalar::new(loaned.value())?);
        Ok(vec![vec![backing]])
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
        if *call.boundary != self.boundary
            || !call.arguments.is_empty()
            || *call.result != self.signature.result
            || call.structural_arguments.len() != 1
            || call.structural_arguments[0].structural_type
                != self.signature.structural_parameters[0].structural_type
            || !matches!(call.byte_sequence_arguments, [None])
            || !byte_buffers.is_empty()
        {
            return Err(invalid());
        }
        if self.input_layout.is_none() {
            let length = self.original_length.take().ok_or_else(|| {
                TerminalEffectRejection::new("strlen byte loan has no original allocation")
            })?;
            return self.length_result(length);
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
        self.length_result(length as u128)
    }
}

impl CStringLengthImport {
    fn length_result(&self, length: u128) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let value = IntegerValue::Unsigned(length);
        if !self.result_type.admits(value) {
            return Err(TerminalEffectRejection::new(
                "strlen length exceeds its unsigned 64-bit carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.result_type,
            value,
        }))
    }
}

/// Count the bytes from `start` along its array's following indices until a
/// NUL. Every byte read must be an unsigned 8-bit value present in `cells`;
/// reaching the end of the array first means the string has no terminator.
fn terminated_length<'cell>(
    start: &[CanonicalStructuralPathSegment],
    cells: impl Iterator<Item = &'cell terminal_interpreter::TerminalOriginalScalarValue> + Clone,
) -> Result<u128, TerminalEffectRejection> {
    let Some((CanonicalStructuralPathSegment::FixedIndex(first), array)) = start.split_last()
    else {
        return Err(TerminalEffectRejection::new(
            "strlen byte loan is not an element of a byte array",
        ));
    };
    // Zero-allocation fast path: scan directly when matching array indices arrive
    // strictly ascending and contiguous starting at `first`.
    let mut previous_index: Option<u64> = None;
    let mut contiguous_offset: u64 = 0;
    let mut nul_offset: Option<u64> = None;
    let mut strictly_ordered_and_contiguous = true;
    for cell in cells.clone() {
        let Some((CanonicalStructuralPathSegment::FixedIndex(index), prefix)) =
            cell.path().split_last()
        else {
            continue;
        };
        if prefix != array || index < first {
            continue;
        }
        if previous_index.is_some_and(|previous| *index <= previous) {
            strictly_ordered_and_contiguous = false;
            break;
        }
        previous_index = Some(*index);
        if nul_offset.is_some() {
            continue;
        }
        if first.checked_add(contiguous_offset) != Some(*index) {
            strictly_ordered_and_contiguous = false;
            break;
        }
        let TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(byte),
        } = cell.value()
        else {
            return Err(TerminalEffectRejection::new(
                "strlen text crosses a byte the interpreter cannot read",
            ));
        };
        if scalar_type.bits() != Some(8)
            || scalar_type.sign() != IntegerSign::Unsigned
            || !scalar_type.admits(int_value)
        {
            return Err(TerminalEffectRejection::new(
                "strlen text crosses a byte the interpreter cannot read",
            ));
        }
        if byte == 0 {
            nul_offset = Some(contiguous_offset);
        } else {
            contiguous_offset += 1;
        }
    }
    if strictly_ordered_and_contiguous {
        return nul_offset.map(u128::from).ok_or_else(|| {
            TerminalEffectRejection::new(
                "native text input has no NUL terminator inside its allocation",
            )
        });
    }
    let mut bytes: Vec<(u64, &terminal_interpreter::TerminalOriginalScalarValue)> = cells
        .filter_map(|cell| match cell.path().split_last() {
            Some((CanonicalStructuralPathSegment::FixedIndex(index), prefix))
                if prefix == array && index >= first =>
            {
                Some((*index, cell))
            }
            _ => None,
        })
        .collect();
    if !bytes.is_sorted_by_key(|(index, _)| *index) {
        bytes.sort_unstable_by_key(|(index, _)| *index);
    }
    for (offset, (index, cell)) in bytes.into_iter().enumerate() {
        let TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(byte),
        } = cell.value()
        else {
            return Err(TerminalEffectRejection::new(
                "strlen text crosses a byte the interpreter cannot read",
            ));
        };
        if first.checked_add(offset as u64) != Some(index)
            || scalar_type.bits() != Some(8)
            || scalar_type.sign() != IntegerSign::Unsigned
            || !scalar_type.admits(int_value)
        {
            return Err(TerminalEffectRejection::new(
                "strlen text crosses a byte the interpreter cannot read",
            ));
        }
        if byte == 0 {
            return Ok(offset as u128);
        }
    }
    Err(TerminalEffectRejection::new(
        "native text input has no NUL terminator inside its allocation",
    ))
}

fn matches_locator(binding: &NormalizedForeignCallBinding) -> Result<bool, TerminalRuntimeError> {
    super::super::matches_c_library_symbol(
        binding,
        b"strlen",
        &[b"/usr/lib/libSystem.B.dylib", b"libSystem.B.dylib"],
        Some(b"msvcrt.dll"),
    )
}
