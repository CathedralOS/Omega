// Verifies immutable 8-byte GPR ABI parameter fragment copies (`CopyI64` -> `AbiTransport`) so exact arithmetic operands resolve fail-closed.
#[cfg(test)]
use legalized_operations::LegalizedScalarInstruction;

use calling_conventions::{MachineRegister, ValueLocation};
use legalized_operations::native_geometry::NativeGeometry;
use legalized_operations::structural_inputs::structural_reference_input::{
    field_read, primitive_read_geometry,
};
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarInstructionKind, LegalizedScalarTerminator,
    LegalizedStructuralContract,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstructionKind, SelectedInstructionPlan,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{
    ClosedScalarType, PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_psi::{StructuralAccess, TerminalModule};

/// Verify that `entry.instructions[at]` is a unique `CopyI64` copying an
/// 8-byte GPR ABI fragment of an owned by-value structural parameter into an
/// `AbiTransport` virtual register at `byte_offset`.
///
/// Any changed place, offset, register class, width, or redefinition fails
/// closed and returns `None`.
pub(super) fn verified_parameter_fragment_copy(
    function: &SelectedFunction,
    entry: &SelectedBlock,
    at: usize,
    contract: &LegalizedStructuralContract,
) -> Option<(PlaceId, usize, u32, VirtualRegisterId)> {
    let copy = &entry.instructions[at];
    if !matches!(copy.kind, SelectedInstructionKind::CopyI64) {
        return None;
    }
    let mut inputs = copy.vreg_uses();
    let input = inputs.next()?;
    if inputs.next().is_some() {
        return None;
    }
    let mut outputs = copy.vreg_defs();
    let output = outputs.next()?;
    if outputs.next().is_some() || input == output {
        return None;
    }
    if copy
        .operands
        .get(1)
        .is_none_or(|operand| operand.access != RegisterOperandAccess::Def)
    {
        return None;
    }
    let VirtualRegisterOrigin::StructuralParameter {
        place,
        parameter_index,
    } = function.virtual_register(input)?.origin
    else {
        return None;
    };
    let output_register = function.virtual_register(output)?;
    let VirtualRegisterOrigin::AbiTransport {
        instruction,
        place: output_place,
        byte_offset,
    } = output_register.origin
    else {
        return None;
    };
    if instruction != copy.id || output_place != place {
        return None;
    }
    let ScalarType::Integer(word) = output_register.scalar_type else {
        return None;
    };
    if word.bits() != Some(64) || word.is_address() {
        return None;
    }
    let parameter = contract.parameters.get(parameter_index)?;
    let declaration = contract.structural_place(place)?;
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return None;
    };
    if parameter.semantic.place != place
        || parameter.semantic.position != position
        || parameter.semantic.access != StructuralAccess::Owned
        || parameter.target.place != place
        || parameter.target.structural_type != parameter.semantic.structural_type
    {
        return None;
    }
    // Restrict to unique 8-byte GPR register fragments; vector/XMM registers and
    // sub-word packed fragments require extraction and never map 1:1 to a 64-bit field.
    let mut matching_locations = parameter
        .target
        .placement
        .locations
        .iter()
        .filter(|location| {
            matches!(
                location,
                ValueLocation::Register {
                    register,
                    value_byte_offset,
                    byte_size: 8,
                } if *value_byte_offset == byte_offset
                    && !matches!(
                        register,
                        MachineRegister::Aarch64V(_) | MachineRegister::X86Xmm(_)
                    )
            )
        });
    if matching_locations.next().is_none() || matching_locations.next().is_some() {
        return None;
    }
    if entry.instructions[..at]
        .iter()
        .any(|row| row.vreg_uses().any(|id| id == output))
    {
        return None;
    }
    for candidate_block in &function.blocks {
        for row in
            candidate_block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(
                    &candidate_block.terminator,
                )))
        {
            if !std::ptr::eq(row, copy) && row.vreg_defs().any(|id| id == input || id == output) {
                return None;
            }
        }
    }
    Some((place, parameter_index, byte_offset, output))
}

/// Fail-closed immutability check: returns `true` only when every instruction
/// and terminator in `function` leaves `place` untouched (no stores, no
/// mutable borrows, no re-establishments, no ownership transfers, and no
/// unverified structural operations on `place`).
fn place_is_immutable(
    function: &legalized_operations::native_geometry::NativeBody<'_>,
    place: PlaceId,
) -> bool {
    for instruction in function.instructions() {
        if !instruction_preserves_place(instruction, place) {
            return false;
        }
    }
    for block in &function.blocks {
        if !terminator_preserves_place(&block.terminator, place) {
            return false;
        }
    }
    true
}

fn call_preserves_place(
    call: &legalized_operations::LegalizedScalarCall,
    ownership: &[operation_evidence::provenance::OwnershipEvent],
    place: PlaceId,
) -> bool {
    call.structural_result
        .as_ref()
        .is_none_or(|result| result.place != place)
        && call.arguments.iter().all(|arg| match arg {
            LegalizedScalarArgument::Structural {
                semantic, target, ..
            } => {
                (semantic.place != place && target.place != place)
                    || (semantic.access == StructuralAccess::SharedBorrow
                        && target.access == StructuralAccess::SharedBorrow
                        && ownership.is_empty())
            }
            LegalizedScalarArgument::Scalar { .. } => true,
        })
}

fn instruction_preserves_place(
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
    place: PlaceId,
) -> bool {
    use LegalizedScalarInstructionKind as Kind;
    match instruction.kind().as_ref() {
        // Pure scalar operations cannot mutate any structural place.
        Kind::Constant(_)
        | Kind::WideIntegerConstant { .. }
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::ScalarSelect { .. }
        | Kind::ScalarClassify { .. }
        | Kind::ScalarDeclassify { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::SelectMachine { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::AtomicFence { .. } => true,
        // Pure reads of `place` are allowed only with empty ownership events.
        Kind::StructuralScalarFieldRead { source, .. } => {
            source.place != place || (source.path.is_empty() && instruction.ownership.is_empty())
        }
        Kind::PrimitiveScalarRead {
            source, indices, ..
        } => *source != place || (indices.is_empty() && instruction.ownership.is_empty()),
        Kind::StructuralCaseMembership { source, .. } => {
            *source != place || instruction.ownership.is_empty()
        }
        Kind::ByteSequenceLength { source, .. }
        | Kind::ElementViewLength { source, .. }
        | Kind::ByteSequenceRead { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. } => {
            source.place != place || instruction.ownership.is_empty()
        }
        Kind::ByteSequencePredicate { .. } | Kind::ByteSequenceEqual { .. } => {
            instruction.ownership.is_empty()
        }
        // Stores / writes to another place cannot alter `place` (which is an owned
        // parameter that never had its address taken).
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. } => destination.place() != place,
        Kind::StoreStructuralField {
            destination, value, ..
        } => destination.place() != place && (*value != place || instruction.ownership.is_empty()),
        Kind::StructuralByteSequenceFieldStore { destination, .. }
        | Kind::StructuralByteViewFieldStore { destination, .. }
        | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
        | Kind::ByteSequenceWrite { destination, .. }
        | Kind::ElementViewWrite { destination, .. } => destination.place != place,
        Kind::ByteSequenceStore { destination, .. }
        | Kind::PrimitiveLocalStore { destination, .. } => *destination != place,
        // Establishments of other places cannot alter `place` unless they consume
        // or borrow `place` mutably.
        Kind::EstablishPrimitiveLocal { result, .. }
        | Kind::EstablishZeroedStructural { result, .. }
        | Kind::EstablishStructuralLocal { result, .. }
        | Kind::EstablishScalarArray { result, .. } => result.place != place,
        Kind::EstablishTrivialAffineLocal {
            place: target_place,
            ..
        } => target_place.id != place,
        Kind::EstablishByteSequenceLiteral { destination, .. } => destination.id != place,
        Kind::EstablishRecord { result, fields, .. } => {
            result.place != place
                && fields.iter().all(|field| match &field.value {
                    terminal_psi::RecordFieldValue::Structural(arg) => {
                        arg.place != place
                            || (arg.access == StructuralAccess::SharedBorrow
                                && instruction.ownership.is_empty())
                    }
                    terminal_psi::RecordFieldValue::Scalar { .. }
                    | terminal_psi::RecordFieldValue::PendingScalar { .. }
                    | terminal_psi::RecordFieldValue::Uninitialized => true,
                })
        }
        Kind::EstablishStructuralArray {
            result, elements, ..
        } => {
            result.place != place
                && elements.iter().all(|arg| {
                    arg.place != place
                        || (arg.access == StructuralAccess::SharedBorrow
                            && instruction.ownership.is_empty())
                })
        }
        Kind::Call(call) => call_preserves_place(call, instruction.ownership, place),
        // Fail closed on any reference formation, address observation, atomic
        // access, decomposition, or other structural operation.
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::BorrowAt { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::ReleaseReference { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::EstablishElementView { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_) => false,
    }
}

fn terminator_preserves_place(terminator: &LegalizedScalarTerminator, place: PlaceId) -> bool {
    let bindings_preserve =
        |bindings: &[legalized_operations::LegalizedStructuralBinding],
         ownership: &[operation_evidence::provenance::OwnershipEvent]| {
            bindings.iter().all(|binding| {
                binding.semantic.parameter != place
                    && (binding.semantic.argument.place != place
                        || (binding.semantic.argument.access == StructuralAccess::SharedBorrow
                            && ownership.is_empty()))
            })
        };
    let cleanups_preserve =
        |calls: &[(
            target_operations::CallSiteOwner,
            legalized_operations::LegalizedScalarCall,
        )],
         ownership: &[operation_evidence::provenance::OwnershipEvent]| {
            calls
                .iter()
                .all(|(_, call)| call_preserves_place(call, ownership, place))
        };
    match terminator {
        LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => true,
        LegalizedScalarTerminator::ReturnCleanup { calls, .. } => cleanups_preserve(calls, &[]),
        LegalizedScalarTerminator::EliminateEmpty {
            source, ownership, ..
        } => *source != place || ownership.is_empty(),
        LegalizedScalarTerminator::ExternalCompletion {
            structural_arguments,
            ownership,
            ..
        } => structural_arguments.iter().all(|arg| {
            arg.place != place
                || (arg.access == StructuralAccess::SharedBorrow && ownership.is_empty())
        }),
        LegalizedScalarTerminator::Jump {
            successor,
            ownership,
            ..
        } => {
            bindings_preserve(&successor.structural_bindings, ownership)
                && cleanups_preserve(&successor.cleanup_calls, ownership)
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ownership,
            ..
        } => [when_true, when_false].into_iter().all(|successor| {
            bindings_preserve(&successor.structural_bindings, ownership)
                && cleanups_preserve(&successor.cleanup_calls, ownership)
        }),
        LegalizedScalarTerminator::StructuralCase {
            source,
            cases,
            ownership,
            ..
        } => {
            (source.place() != place || ownership.is_empty())
                && cases.iter().all(|case| {
                    bindings_preserve(&case.structural_bindings, ownership)
                        && cleanups_preserve(&case.cleanup_calls, ownership)
                })
        }
        LegalizedScalarTerminator::InvokeNoNormal { .. } => false,
    }
}

fn matching_full_word_field_read(
    geometry: &NativeGeometry<'_>,
    place: PlaceId,
    parameter_type: StructuralTypeId,
    byte_offset: u32,
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<ValueId> {
    if !instruction.ownership.is_empty() {
        return None;
    }
    let result = instruction.result?;
    let ClosedScalarType::Integer(integer) = result.scalar_type else {
        return None;
    };
    if integer.bits() != 64 || integer.is_address() {
        return None;
    }
    let scalar = result.scalar_type.as_checking();
    match instruction.kind().as_ref() {
        LegalizedScalarInstructionKind::StructuralScalarFieldRead {
            source,
            case: None,
            field,
        } => {
            if source.place != place || !source.path.is_empty() {
                return None;
            }
            let (field_offset, field_bytes) =
                field_read(parameter_type, &[], *field, scalar, geometry)?;
            (field_offset == byte_offset && field_bytes == 8).then_some(result.value)
        }
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { case: Some(_), .. } => None,
        LegalizedScalarInstructionKind::PrimitiveScalarRead {
            storage_scalar,
            source,
            path,
            indices,
        } => {
            if *source != place
                || !indices.is_empty()
                || path.is_empty()
                || *storage_scalar != scalar
            {
                return None;
            }
            let access = primitive_read_geometry(parameter_type, path, *storage_scalar, geometry)?;
            (access.elements.is_empty()
                && access.pointer_slots.is_empty()
                && access.byte_offset == byte_offset
                && access.byte_size == 8)
                .then_some(result.value)
        }
        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
        | LegalizedScalarInstructionKind::MachineAddress { .. }
        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
        | LegalizedScalarInstructionKind::FxState { .. }
        | LegalizedScalarInstructionKind::RegisterAccess { .. }
        | LegalizedScalarInstructionKind::PortWrite { .. }
        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
        | LegalizedScalarInstructionKind::AtomicFence { .. }
        | LegalizedScalarInstructionKind::SelectMachine { .. }
        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
        | LegalizedScalarInstructionKind::AtomicAccess { .. }
        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
        | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
        | LegalizedScalarInstructionKind::EstablishRecord { .. }
        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
        | LegalizedScalarInstructionKind::EstablishCase { .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
        | LegalizedScalarInstructionKind::BorrowAt { .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
        | LegalizedScalarInstructionKind::EstablishReference { .. }
        | LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
        | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
        | LegalizedScalarInstructionKind::StoreStructuralField { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
        | LegalizedScalarInstructionKind::EstablishElementView { .. }
        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
        | LegalizedScalarInstructionKind::ElementViewRead { .. }
        | LegalizedScalarInstructionKind::ElementViewLength { .. }
        | LegalizedScalarInstructionKind::Constant(_)
        | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::IntegerWiden { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
        | LegalizedScalarInstructionKind::ScalarSelect { .. }
        | LegalizedScalarInstructionKind::ScalarClassify { .. }
        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { .. }
        | LegalizedScalarInstructionKind::Call(_)
        | LegalizedScalarInstructionKind::BoundarySettlement(_)
        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        | LegalizedScalarInstructionKind::SaturatingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingConvert { .. }
        | LegalizedScalarInstructionKind::WrappingRemainder { .. }
        | LegalizedScalarInstructionKind::WrappingDivide { .. }
        | LegalizedScalarInstructionKind::WrappingAdd { .. }
        | LegalizedScalarInstructionKind::WrappingSubtract { .. }
        | LegalizedScalarInstructionKind::WrappingMultiply { .. }
        | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactBinary { .. }
        | LegalizedScalarInstructionKind::BitwiseAnd { .. }
        | LegalizedScalarInstructionKind::BitwiseOr { .. }
        | LegalizedScalarInstructionKind::BitwiseXor { .. }
        | LegalizedScalarInstructionKind::BitwiseNot { .. }
        | LegalizedScalarInstructionKind::BitOp { .. }
        | LegalizedScalarInstructionKind::Compare { .. } => None,
    }
}

pub(super) fn collect_register_fields(
    module: &TerminalModule,
    function: &legalized_operations::native_geometry::NativeBody<'_>,
    plan: &SelectedInstructionPlan,
    definitions: &mut super::OperandDefinitions,
) {
    let Some(contract) = &function.structural else {
        return;
    };
    let Some(selected) = plan.function(function.machine) else {
        return;
    };
    let Some(entry) = selected.block(selected.entry_block) else {
        return;
    };
    if entry.source_block() != function.entry_block {
        return;
    }
    let Ok(geometry) = NativeGeometry::new(contract.structural_types.as_slice(), plan.target)
    else {
        return;
    };
    for at in 0..entry.instructions.len() {
        let Some((place, parameter_index, byte_offset, register)) =
            verified_parameter_fragment_copy(selected, entry, at, contract)
        else {
            continue;
        };
        let Some(parameter) = contract.parameters.get(parameter_index) else {
            continue;
        };
        let parameter_type = parameter.semantic.structural_type;
        if module.structural_type(parameter_type) != contract.structural_type(parameter_type) {
            continue;
        }
        if !place_is_immutable(function, place) {
            continue;
        }
        let mut names = function.instructions().filter_map(|row| {
            matching_full_word_field_read(&geometry, place, parameter_type, byte_offset, row)
        });
        let Some(first) = names.next() else {
            continue;
        };
        definitions
            .hoisted
            .push((function.machine, register, first));
        definitions
            .forwarded
            .extend(names.map(|value| (function.machine, value, first)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{CallSignature, CallingPolicy, ValuePlacement, ValueShape};
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedExactIntegerOperator, LegalizedOperationPlan,
        LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_evidence::value_ranges::ProvedValueRanges;
    use optimization_core::AcceptedObligationFactIdentity;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand,
        SelectedProgramContracts, SelectedTerminator, VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId,
        OperationId, StructuralFieldId,
    };
    use target_operations::{AbstractResult, TargetStructuralParameter, TerminalPsiProvenance};
    use terminal_psi::{
        BindingRelevance, StructuralArgument, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    fn pair_record_declaration(
        type_id: StructuralTypeId,
        field_scalar: ScalarType,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: type_id,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: Vec::new(),
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(1),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(field_scalar),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(2),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(field_scalar),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        }
    }

    fn build_fixture(
        declaration: StructuralTypeDeclaration,
        is_u64_pair: bool,
        mutate_place: bool,
        exact_lhs_vreg: VirtualRegisterId,
        frag0_origin_offset: u32,
    ) -> (
        TerminalModule,
        LegalizedOperationPlan,
        SelectedInstructionPlan,
    ) {
        let placeholder = selected_instructions::test_support::placeholder_plan(1);
        let target = placeholder.target;
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let machine = MachineId::new(1).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let type_id = declaration.id;
        let effect = EffectLink {
            input: 0,
            output: 0,
        };

        let field_int = if is_u64_pair {
            ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap()
        } else {
            ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap()
        };
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v_first = ValueId::new(1).unwrap();
        let v_second = ValueId::new(2).unwrap();
        let v_sum = ValueId::new(3).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([0x42; 32]);

        let def = |value, op: u32| LegalizedValueDefinition {
            value,
            scalar_type: ClosedScalarType::Integer(field_int),
            definition_site: ValueDefinitionSite::Node {
                block: block_id,
                node: op,
            },
        };
        let argument = StructuralArgument {
            place,
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        };

        let semantic_parameter = StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: type_id,
            access: StructuralAccess::Owned,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };

        let mut legalized_instructions = vec![
            LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(def(v_first, 1)),
                kind: LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: argument.clone(),
                    case: None,
                    field: StructuralFieldId::new(1).unwrap(),
                },
                effect,
                ownership: Vec::new().into(),
                work: Vec::new().into(),
            },
            LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                result: Some(def(v_second, 2)),
                kind: LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: argument.clone(),
                    case: None,
                    field: StructuralFieldId::new(2).unwrap(),
                },
                effect,
                ownership: Vec::new().into(),
                work: Vec::new().into(),
            },
        ];
        if mutate_place {
            legalized_instructions.push(LegalizedScalarInstruction {
                operation: OperationId::new(4).unwrap(),
                result: None,
                kind: LegalizedScalarInstructionKind::PrimitiveLocalStore {
                    destination: place,
                    value: AbstractResult {
                        value: v_second,
                        scalar_type: ScalarType::Integer(field_int.as_checking()),
                    },
                },
                effect,
                ownership: Vec::new().into(),
                work: Vec::new().into(),
            });
        }
        legalized_instructions.push(LegalizedScalarInstruction {
            operation: OperationId::new(3).unwrap(),
            result: Some(def(v_sum, 3)),
            kind: LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Add,
                left: v_first,
                right: v_second,
                obligation,
                accepted_fact,
            },
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        });

        let locations = if is_u64_pair {
            vec![
                ValueLocation::Register {
                    register: MachineRegister::X86Rdi,
                    value_byte_offset: 0,
                    byte_size: 8,
                },
                ValueLocation::Register {
                    register: MachineRegister::X86Rsi,
                    value_byte_offset: 8,
                    byte_size: 8,
                },
            ]
        } else {
            vec![ValueLocation::Register {
                register: MachineRegister::X86Rdi,
                value_byte_offset: 0,
                byte_size: 8,
            }]
        };
        let parameter_shape = if is_u64_pair {
            ValueShape::integer(16, 8)
        } else {
            ValueShape::integer(8, 4)
        };
        let contract = LegalizedStructuralContract {
            result: None,
            structural_types: vec![declaration.clone()].into(),
            parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                semantic: semantic_parameter,
                target: TargetStructuralParameter {
                    place,
                    structural_type: type_id,
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    projected_qualifications: Vec::new().into(),
                    shape: parameter_shape,
                    placement: ValuePlacement {
                        shape: parameter_shape,
                        locations,
                    },
                },
            }]),
            structural_places: std::sync::Arc::from([StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        };

        let call_plan = calling_conventions::evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![parameter_shape],
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();

        let legalized_fn = crate::fact_transport::fixtures::FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            structural: Some(contract),
            entry_block: block_id,
            parameters: Vec::new(),
            blocks: vec![crate::fact_transport::fixtures::BlockFixture {
                id: block_id,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: legalized_instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect,
                    value: LegalizedScalarReturnValue::Value {
                        value: v_sum,
                        scalar_type: ClosedScalarType::Integer(field_int),
                    },
                    ownership: Vec::new().into(),
                    work: Vec::new().into(),
                }),
            }],
        };

        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(declaration);

        let legalized_plan = LegalizedOperationPlan {
            psi: placeholder.psi,
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
                b"register_fields_test",
            ),
            work_schedule: placeholder.work_schedule,
            target,
            profile: None,
            entry: machine,
            invariant_scalar_parameters: Default::default(),
            installation_operations: Vec::new(),
            scalar_slabs: vec![crate::fact_transport::fixture_slab(legalized_fn)],
            function_abis: std::sync::Arc::from([]),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            execution: None,
            proved_value_ranges: ProvedValueRanges::empty(),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };

        let op = |operand, virtual_register, access| SelectedOperand {
            operand,
            virtual_register,
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let vreg = |id, origin| VirtualRegister {
            id,
            scalar_type: u64_ty,
            class: gpr,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let sel_inst = |id, kind, constraint, operands: Vec<SelectedOperand>| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let (v_param0, v_frag0, v_param1, v_frag1, v_sum_reg) = (
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(3),
            VirtualRegisterId(4),
        );
        let (use_a, def_a) = (RegisterOperandAccess::Use, RegisterOperandAccess::Def);
        let mut payloads = selected_instructions::SelectedPayloads::default();
        let handle = payloads.exact_facts.push(accepted_fact);
        let selected_fn = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                payloads,
                machine,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: vec![
                    vreg(
                        v_param0,
                        VirtualRegisterOrigin::StructuralParameter {
                            place,
                            parameter_index: 0,
                        },
                    ),
                    vreg(
                        v_frag0,
                        VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(1),
                            place,
                            byte_offset: frag0_origin_offset,
                        },
                    ),
                    vreg(
                        v_param1,
                        VirtualRegisterOrigin::StructuralParameter {
                            place,
                            parameter_index: 0,
                        },
                    ),
                    vreg(
                        v_frag1,
                        VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(2),
                            place,
                            byte_offset: 8,
                        },
                    ),
                    vreg(
                        v_sum_reg,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: v_sum,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                instructions: vec![
                    sel_inst(
                        1,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        vec![op(0, v_param0, use_a), op(1, v_frag0, def_a)],
                    ),
                    sel_inst(
                        2,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        vec![op(0, v_param1, use_a), op(1, v_frag1, def_a)],
                    ),
                    sel_inst(
                        3,
                        SelectedInstructionKind::ExactAddI64 {
                            obligation,
                            accepted_fact: handle,
                        },
                        keys.add_i64,
                        vec![
                            op(0, exact_lhs_vreg, use_a),
                            op(1, v_frag1, use_a),
                            op(2, v_sum_reg, def_a),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: sel_inst(
                        4,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        vec![op(0, v_sum_reg, use_a)],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let selected_plan = SelectedInstructionPlan {
            contracts: std::sync::Arc::new(SelectedProgramContracts::default()),
            psi: legalized_plan.psi,
            work_schedule: legalized_plan.work_schedule,
            target,
            entry: machine,
            functions: vec![selected_fn].into(),
        };

        (module, legalized_plan, selected_plan)
    }

    #[test]
    fn register_backed_u64_parameter_fields_verify_and_reject_wrong_field_or_mutation() {
        let type_id = StructuralTypeId::new(1).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let v_frag0 = VirtualRegisterId(1);
        let v_frag1 = VirtualRegisterId(3);
        let collect = |field_ty, is_u64, mutated, lhs, off| {
            let (module, legalized, selected) = build_fixture(
                pair_record_declaration(type_id, field_ty),
                is_u64,
                mutated,
                lhs,
                off,
            );
            let mut defs = super::super::OperandDefinitions::default();
            collect_register_fields(
                &module,
                &legalized_operations::native_geometry::NativeBody::from_slab(
                    &legalized.scalar_slabs[0],
                ),
                &selected,
                &mut defs,
            );
            defs.hoisted.sort_unstable();
            defs.forwarded.sort_unstable();
            (module, legalized, selected, defs)
        };

        // Positive twin: immutable Pair64 { first: u64, second: u64 } passes frag0 and frag1
        // directly to ExactAddI64 and resolves both operands to their Stage 04 field reads.
        let (module, legalized, selected, defs) = collect(u64_ty, true, false, v_frag0, 0);
        let mut report = super::super::FactTransportAuditReport::default();
        let tokens = super::super::collect_selected_exact_tokens(
            &module,
            &legalized,
            &selected,
            &defs,
            &[],
            &mut report,
        );
        assert!(report.violations.is_empty());
        assert_eq!(tokens.len(), 1);
        assert_eq!(tokens[0].record.left_value, Some(ValueId::new(1).unwrap()));
        assert_eq!(tokens[0].record.right_value, Some(ValueId::new(2).unwrap()));

        // Negative twin 1: substituting a different field (frag1 instead of frag0)
        // resolves to ValueId(2) twice, which fails operand checking against (ValueId(1), ValueId(2)).
        let (module_swapped, legalized_swapped, selected_swapped, defs_swapped) =
            collect(u64_ty, true, false, v_frag1, 0);
        let mut report_swapped = super::super::FactTransportAuditReport::default();
        let tokens_swapped = super::super::collect_selected_exact_tokens(
            &module_swapped,
            &legalized_swapped,
            &selected_swapped,
            &defs_swapped,
            &[],
            &mut report_swapped,
        );
        assert_eq!(
            tokens_swapped[0].record.left_value,
            Some(ValueId::new(2).unwrap())
        );
        assert_ne!(
            tokens_swapped[0].record.left_value,
            Some(ValueId::new(1).unwrap()),
            "different field fragment must never resolve to the first field's ValueId"
        );

        // Negative twin 2: mutating the parameter place prevents hoisting entry fragment registers.
        assert!(
            collect(u64_ty, true, true, v_frag0, 0).3.hoisted.is_empty(),
            "mutated parameter place must never justify entry fragment registers"
        );
        // Negative twin 3: packed sub-word Pair32 must NOT map raw frag0 without extraction.
        assert!(
            collect(u32_ty, false, false, v_frag0, 0)
                .3
                .hoisted
                .is_empty(),
            "packed sub-word fields must not resolve raw 64-bit ABI fragment registers"
        );
        // Negative twin 4: forged AbiTransport byte_offset (16 instead of 0) fails closed.
        assert!(
            !collect(u64_ty, true, false, v_frag0, 16)
                .3
                .hoisted
                .iter()
                .any(|&(_, reg, _)| reg == v_frag0),
            "forged AbiTransport byte_offset must be rejected"
        );
    }

    #[test]
    fn terminator_cleanup_calls_consuming_parameter_place_reject_immutability() {
        let place = PlaceId::new(1).unwrap();
        let other_place = PlaceId::new(2).unwrap();
        let type_id = StructuralTypeId::new(1).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let (_, mut legalized, _) = build_fixture(
            pair_record_declaration(type_id, u64_ty),
            true,
            false,
            VirtualRegisterId(2),
            0,
        );
        let placement = ValuePlacement {
            shape: ValueShape::integer(16, 8),
            locations: Vec::new(),
        };
        let make_cleanup_call = |target_place: PlaceId, access: StructuralAccess| {
            legalized_operations::LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::from([]),
                source: legalized_operations::NativeCallOrigin::Authored,
                target: target_operations::AbstractCallTarget::Machine(MachineId::new(9).unwrap()),
                call_plan: calling_conventions::evaluate_call_plan(
                    CallingPolicy::MicrosoftX64,
                    &CallSignature {
                        parameters: Vec::new(),
                        result: None,
                    },
                )
                .unwrap(),
                arguments: vec![LegalizedScalarArgument::Structural {
                    semantic: StructuralArgument {
                        place: target_place,
                        path: Vec::new().into(),
                        access,
                    },
                    target: target_operations::TargetStructuralArgument {
                        derivation: target_operations::StructuralArgumentDerivation::whole(access),
                        opened_referent: None,
                        place: target_place,
                        access,
                        path: Vec::new().into(),
                        root_structural_type: type_id,
                        structural_type: type_id,
                        shape: placement.shape,
                        source_byte_offset: 0,
                        fixed_array_length: None,
                        element_stride: None,
                        indices: Vec::new().into(),
                        source: target_operations::TargetStructuralArgumentSource::Placement(
                            placement.clone(),
                        ),
                        destination: placement.clone(),
                    },
                    indices: std::sync::Arc::from([]),
                }]
                .into(),
                result_placement: None,
                structural_result: None,
                claim_transfers: std::sync::Arc::from([]),
                requirement_obligations: std::sync::Arc::from([]),
                crash_continuations: std::sync::Arc::from([]),
            }
        };
        let cleanup_owner = target_operations::CallSiteOwner::CleanupAction {
            edge: EdgeId::new(1).unwrap(),
            action_ordinal: 0,
        };
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let jump_cleanup = |target_place, access| LegalizedScalarTerminator::Jump {
            successor: legalized_operations::LegalizedScalarSuccessor {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                work: Vec::new().into(),
                cleanup_calls: vec![(cleanup_owner, make_cleanup_call(target_place, access))]
                    .into(),
            },
            effect,
            ownership: Vec::new().into(),
        };

        // Positive: Jump cleanup call touching another place preserves `place`.
        legalized.scalar_slabs[0].header_mut().blocks[0].terminator =
            jump_cleanup(other_place, StructuralAccess::Owned);
        assert!(place_is_immutable(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &legalized.scalar_slabs[0]
            ),
            place
        ));
        // Negative: Jump cleanup call taking `place` as Owned rejects immutability.
        legalized.scalar_slabs[0].header_mut().blocks[0].terminator =
            jump_cleanup(place, StructuralAccess::Owned);
        assert!(!place_is_immutable(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &legalized.scalar_slabs[0]
            ),
            place
        ));
        // Negative: ReturnCleanup call mutably borrowing `place` rejects immutability.
        legalized.scalar_slabs[0].header_mut().blocks[0].terminator =
            LegalizedScalarTerminator::ReturnCleanup {
                returned: LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect,
                    ownership: Vec::new().into(),
                },
                calls: vec![(
                    cleanup_owner,
                    make_cleanup_call(place, StructuralAccess::MutableBorrow),
                )]
                .into(),
            };
        assert!(!place_is_immutable(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &legalized.scalar_slabs[0]
            ),
            place
        ));
    }
}
