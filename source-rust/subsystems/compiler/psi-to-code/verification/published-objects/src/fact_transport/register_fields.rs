// Verifies immutable 8-byte GPR ABI parameter fragment copies (`CopyI64` -> `AbiTransport`) so exact arithmetic operands resolve fail-closed.

use calling_conventions::{MachineRegister, ValueLocation};
use legalized_operations::native_geometry::NativeGeometry;
use legalized_operations::structural_inputs::structural_reference_input::{
    field_read, primitive_read_geometry,
};
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind, LegalizedScalarTerminator, LegalizedStructuralContract,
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
fn place_is_immutable(function: &LegalizedScalarFunction, place: PlaceId) -> bool {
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

fn instruction_preserves_place(instruction: &LegalizedScalarInstruction, place: PlaceId) -> bool {
    use LegalizedScalarInstructionKind as Kind;
    match &instruction.kind {
        // Pure scalar operations cannot mutate any structural place.
        Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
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
        Kind::Call(call) => call_preserves_place(call, &instruction.ownership, place),
        // Fail closed on any reference formation, address observation, atomic
        // access, decomposition, or other structural operation.
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::SplitRun { .. }
        | Kind::MergeRun { .. }
        | Kind::InitializeByteRun { .. }
        | Kind::EstablishRunSlice { .. }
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
    instruction: &LegalizedScalarInstruction,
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
    match &instruction.kind {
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
        | LegalizedScalarInstructionKind::SplitRun { .. }
        | LegalizedScalarInstructionKind::MergeRun { .. }
        | LegalizedScalarInstructionKind::InitializeByteRun { .. }
        | LegalizedScalarInstructionKind::EstablishRunSlice { .. }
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
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::IntegerWiden { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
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

/// Independently verify entry-block register-fragment copies of immutable
/// by-value structural parameters and map each 8-byte single-field fragment
/// register to its canonical Stage 04 field read `ValueId`.
/// Independently verify that `place` is an immutable owned by-value parameter
/// of `function` whose verified 8-byte full-word primitive field read at
/// `byte_offset` produces a canonical `ValueId`. Fails closed on any mutable,
/// borrowed, mismatched-type, or unverified field read.
pub(super) fn verified_owned_parameter_field_value(
    module: &TerminalModule,
    plan: &SelectedInstructionPlan,
    function: &LegalizedScalarFunction,
    place: PlaceId,
    byte_offset: u32,
) -> Option<ValueId> {
    let contract = function.structural.as_ref()?;
    let declaration = contract.structural_place(place)?;
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return None;
    };
    let mut matching_params = contract
        .parameters
        .iter()
        .filter(|row| row.semantic.place == place);
    let (Some(parameter), None) = (matching_params.next(), matching_params.next()) else {
        return None;
    };
    if parameter.semantic.position != position
        || parameter.semantic.access != StructuralAccess::Owned
        || parameter.target.place != place
        || parameter.target.structural_type != parameter.semantic.structural_type
    {
        return None;
    }
    let parameter_type = parameter.semantic.structural_type;
    if module.structural_type(parameter_type) != contract.structural_type(parameter_type) {
        return None;
    }
    if !place_is_immutable(function, place) {
        return None;
    }
    let geometry = NativeGeometry::new(contract.structural_types.as_slice(), plan.target).ok()?;
    function.instructions().find_map(|row| {
        matching_full_word_field_read(&geometry, place, parameter_type, byte_offset, row)
    })
}

pub(super) fn collect_register_fields(
    module: &TerminalModule,
    function: &LegalizedScalarFunction,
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
        LegalizedScalarBlock, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedValueDefinition,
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
        let arg = StructuralArgument {
            place,
            path: Vec::new(),
            access: StructuralAccess::Owned,
        };

        let semantic_param = StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: type_id,
            access: StructuralAccess::Owned,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };

        let mut legalized_instructions = vec![
            LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(def(v_first, 1)),
                kind: LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: arg.clone(),
                    case: None,
                    field: StructuralFieldId::new(1).unwrap(),
                },
                effect,
                ownership: Vec::new(),
                work: Vec::new(),
            },
            LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                result: Some(def(v_second, 2)),
                kind: LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: arg.clone(),
                    case: None,
                    field: StructuralFieldId::new(2).unwrap(),
                },
                effect,
                ownership: Vec::new(),
                work: Vec::new(),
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
                ownership: Vec::new(),
                work: Vec::new(),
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
            ownership: Vec::new(),
            work: Vec::new(),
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
        let param_shape = if is_u64_pair {
            ValueShape::integer(16, 8)
        } else {
            ValueShape::integer(8, 4)
        };
        let contract = LegalizedStructuralContract {
            result: None,
            structural_types: vec![declaration.clone()].into(),
            parameters: vec![LegalizedCallUnitParameter {
                semantic: semantic_param,
                target: TargetStructuralParameter {
                    place,
                    structural_type: type_id,
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    projected_qualifications: Vec::new(),
                    shape: param_shape,
                    placement: ValuePlacement {
                        shape: param_shape,
                        locations,
                    },
                },
            }],
            structural_places: vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        };

        let call_plan = calling_conventions::evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![param_shape],
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();

        let legalized_fn = LegalizedScalarFunction {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            structural: Some(contract),
            entry_block: block_id,
            parameters: Vec::new(),
            blocks: vec![LegalizedScalarBlock {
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
                    ownership: Vec::new(),
                    work: Vec::new(),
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
            scalar_functions: vec![legalized_fn],
            function_abis: std::sync::Arc::from([]),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            execution: None,
            proved_value_ranges: ProvedValueRanges::empty(),
        };

        let use_op = |operand, virtual_register| SelectedOperand {
            operand,
            virtual_register,
            access: RegisterOperandAccess::Use,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let def_op = |operand, virtual_register| SelectedOperand {
            operand,
            virtual_register,
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };

        let v_param0 = VirtualRegisterId(0);
        let v_frag0 = VirtualRegisterId(1);
        let v_param1 = VirtualRegisterId(2);
        let v_frag1 = VirtualRegisterId(3);
        let v_sum_reg = VirtualRegisterId(4);

        let selected_fn = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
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
                    VirtualRegister {
                        id: v_param0,
                        scalar_type: u64_ty,
                        class: gpr,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place,
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_frag0,
                        scalar_type: u64_ty,
                        class: gpr,
                        origin: VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(1),
                            place,
                            byte_offset: frag0_origin_offset,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_param1,
                        scalar_type: u64_ty,
                        class: gpr,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place,
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_frag1,
                        scalar_type: u64_ty,
                        class: gpr,
                        origin: VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(2),
                            place,
                            byte_offset: 8,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_sum_reg,
                        scalar_type: u64_ty,
                        class: gpr,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: v_sum,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![use_op(0, v_param0), def_op(1, v_frag0)],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![use_op(0, v_param1), def_op(1, v_frag1)],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ExactAddI64 {
                            obligation,
                            accepted_fact,
                        },
                        constraint: keys.add_i64,
                        operands: vec![
                            use_op(0, exact_lhs_vreg),
                            use_op(1, v_frag1),
                            def_op(2, v_sum_reg),
                        ],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: vec![use_op(0, v_sum_reg)],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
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

        // Positive twin: immutable Pair64 { first: u64, second: u64 } passes frag0 and frag1
        // directly to ExactAddI64 and resolves both operands to their Stage 04 field reads.
        let (module, legalized, selected) = build_fixture(
            pair_record_declaration(type_id, u64_ty),
            true,
            false,
            v_frag0,
            0,
        );
        let mut defs = super::super::OperandDefinitions::default();
        collect_register_fields(
            &module,
            &legalized.scalar_functions[0],
            &selected,
            &mut defs,
        );
        defs.hoisted.sort_unstable();
        defs.forwarded.sort_unstable();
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
        let (module_swapped, legalized_swapped, selected_swapped) = build_fixture(
            pair_record_declaration(type_id, u64_ty),
            true,
            false,
            v_frag1,
            0,
        );
        let mut defs_swapped = super::super::OperandDefinitions::default();
        collect_register_fields(
            &module_swapped,
            &legalized_swapped.scalar_functions[0],
            &selected_swapped,
            &mut defs_swapped,
        );
        defs_swapped.hoisted.sort_unstable();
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

        // Negative twin 2: mutating the parameter place (different storage version)
        // prevents hoisting the entry fragment register, leaving operands unresolved (None).
        let (module_mut, legalized_mut, selected_mut) = build_fixture(
            pair_record_declaration(type_id, u64_ty),
            true,
            true,
            v_frag0,
            0,
        );
        let mut defs_mut = super::super::OperandDefinitions::default();
        collect_register_fields(
            &module_mut,
            &legalized_mut.scalar_functions[0],
            &selected_mut,
            &mut defs_mut,
        );
        assert!(
            defs_mut.hoisted.is_empty(),
            "mutated parameter place must never justify entry fragment registers"
        );

        // Negative twin 3: sub-word Pair32 { first: u32, second: u32 } packed in one
        // 64-bit register must NOT map raw frag0 to first or second without extraction.
        let (module_u32, legalized_u32, selected_u32) = build_fixture(
            pair_record_declaration(type_id, u32_ty),
            false,
            false,
            v_frag0,
            0,
        );
        let mut defs_u32 = super::super::OperandDefinitions::default();
        collect_register_fields(
            &module_u32,
            &legalized_u32.scalar_functions[0],
            &selected_u32,
            &mut defs_u32,
        );
        assert!(
            defs_u32.hoisted.is_empty(),
            "packed sub-word fields must not resolve raw 64-bit ABI fragment registers"
        );

        // Negative twin 4: forged AbiTransport byte_offset (16 instead of 0) fails closed.
        let (module_forged, legalized_forged, selected_forged) = build_fixture(
            pair_record_declaration(type_id, u64_ty),
            true,
            false,
            v_frag0,
            16,
        );
        let mut defs_forged = super::super::OperandDefinitions::default();
        collect_register_fields(
            &module_forged,
            &legalized_forged.scalar_functions[0],
            &selected_forged,
            &mut defs_forged,
        );
        assert!(
            !defs_forged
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
                descriptor_origins: Vec::new(),
                access_bindings: Vec::new(),
                source: legalized_operations::NativeCallOrigin::Authored,
                target: target_operations::NativeCallTarget::Machine(MachineId::new(9).unwrap()),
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
                        path: Vec::new(),
                        access,
                    },
                    target: target_operations::TargetStructuralArgument {
                        opened_referent: None,
                        place: target_place,
                        access,
                        path: Vec::new(),
                        root_structural_type: type_id,
                        structural_type: type_id,
                        shape: placement.shape,
                        source_byte_offset: 0,
                        fixed_array_length: None,
                        element_stride: None,
                        indices: Vec::new(),
                        source: target_operations::TargetStructuralArgumentSource::Placement(
                            placement.clone(),
                        ),
                        destination: placement.clone(),
                    },
                    indices: Vec::new(),
                }],
                result_placement: None,
                structural_result: None,
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            }
        };
        let cleanup_owner = target_operations::CallSiteOwner::CleanupAction {
            edge: EdgeId::new(1).unwrap(),
            action_ordinal: 0,
        };

        // Positive: Jump cleanup call touching another place preserves `place`.
        legalized.scalar_functions[0].blocks[0].terminator = LegalizedScalarTerminator::Jump {
            successor: legalized_operations::LegalizedScalarSuccessor {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                work: Vec::new(),
                cleanup_calls: vec![(
                    cleanup_owner,
                    make_cleanup_call(other_place, StructuralAccess::Owned),
                )],
            },
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: Vec::new(),
        };
        assert!(place_is_immutable(&legalized.scalar_functions[0], place));

        // Negative: Jump cleanup call taking `place` as Owned rejects immutability.
        legalized.scalar_functions[0].blocks[0].terminator = LegalizedScalarTerminator::Jump {
            successor: legalized_operations::LegalizedScalarSuccessor {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                work: Vec::new(),
                cleanup_calls: vec![(
                    cleanup_owner,
                    make_cleanup_call(place, StructuralAccess::Owned),
                )],
            },
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: Vec::new(),
        };
        assert!(!place_is_immutable(&legalized.scalar_functions[0], place));

        // Negative: ReturnCleanup call mutably borrowing `place` rejects immutability.
        legalized.scalar_functions[0].blocks[0].terminator =
            LegalizedScalarTerminator::ReturnCleanup {
                returned: LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new(),
                },
                calls: vec![(
                    cleanup_owner,
                    make_cleanup_call(place, StructuralAccess::MutableBorrow),
                )],
            };
        assert!(!place_is_immutable(&legalized.scalar_functions[0], place));
    }
}
