//! Conservative immutable aggregate place aliasing for Stage 05 instruction selection.
//!
//! Straight-line wrapper records (`Lanes { values: v }`), whole-place leaf copies
//! of immutable aggregates, and single-overwrite structural locals (`mutable v;
//! asm { op v, ... }; return Lanes { values: v }`) frequently copy identical bytes
//! across multiple consecutive stack slots. When neither the source nor destination
//! place can be mutated after the copy, Stage 05 aliases the destination place's
//! pointer directly to the source pointer instead of allocating a new stack slot
//! and copying bytes.

use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind as Kind, LegalizedScalarTerminator,
};
use semantic_vocabulary::{OperationId, PlaceId, StructuralTypeId};
use terminal_psi::{
    RecordFieldValue, StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DeferredLocalAlias {
    dest: PlaceId,
    establish_op: OperationId,
    store_op: OperationId,
    source: PlaceId,
}

#[derive(Debug, Default)]
pub(crate) struct PlaceAliasingFacts {
    /// Places that may be mutated, mutably borrowed, carry claims/qualifications,
    /// or participate in block-parameter/foreign-call/opaque-storage operations.
    mutated: Vec<PlaceId>,
    /// Places that have at least one use requiring a memory address (borrowed call,
    /// `EstablishReference`, `StructuralCase`, indirect return, sub-field path read,
    /// or `deferred_locals` source/destination) and therefore cannot live solely in
    /// `Transport.fragments`.
    needs_memory_home: Vec<PlaceId>,
    /// Structural locals established in a block whose sole write across the entire
    /// function is a full-extent `StoreStructuralField` from an immutable
    /// pointer-backed source in the same block, with no intervening mentions.
    deferred_locals: Vec<DeferredLocalAlias>,
    /// `(establish_op, dest)` pairs for `EstablishStructuralLocal` /
    /// `EstablishZeroedStructural` whose entire byte range is unconditionally
    /// overwritten by a full-extent `StoreStructuralField` before any mention of
    /// `dest` along straight-line single-predecessor blocks, so pre-store zero-fill
    /// is dead.
    overwritten_before_read: Vec<(OperationId, PlaceId)>,
    /// `(establish_op, result_place)` pairs for `EstablishRecord` whose value flows
    /// exclusively (optionally through deferred-local stores) into an indirect
    /// `Return`, so it can construct directly into `result_pointer` without a local
    /// stack copy.
    direct_indirect_return_records: Vec<(OperationId, PlaceId)>,
    /// `(copy_op, result_place)` pairs for `StructuralLeafCopy` whose unmutated
    /// result never escapes its defining block and has no memory-mutating
    /// instruction or call strictly between the copy and its last use in that
    /// block, so it can alias the source projection address directly.
    same_block_unmutated_leaf_copies: Vec<(OperationId, PlaceId)>,
}

impl PlaceAliasingFacts {
    pub(crate) fn analyze(source: &NativeFunction<'_>) -> Self {
        let mut mutated: Vec<PlaceId> = Vec::new();
        let mut needs_memory_home: Vec<PlaceId> = Vec::new();
        let mut pointer_backed: Vec<(PlaceId, StructuralTypeId)> = Vec::new();
        let mut store_counts: Vec<(PlaceId, u32)> = Vec::new();
        let mut other_mutated: Vec<PlaceId> = Vec::new();

        let mark = |list: &mut Vec<PlaceId>, place: PlaceId| {
            list.push(place);
        };

        // 1. Function structural parameters: `SharedBorrow` parameters are always
        //    immutable, and unrestricted/affine non-descriptor `Owned` parameters
        //    are immutable unless mutated or mutably borrowed in the body.
        if let Some(structural) = source.structural.as_ref() {
            for parameter in &structural.parameters {
                match parameter.semantic.access {
                    StructuralAccess::SharedBorrow => {
                        pointer_backed
                            .push((parameter.semantic.place, parameter.semantic.structural_type));
                    }
                    StructuralAccess::Owned
                        if matches!(
                            parameter.semantic.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        ) && !is_view_descriptor(source, parameter.semantic.structural_type) => {}
                    _ => {
                        mark(&mut mutated, parameter.semantic.place);
                        mark(&mut other_mutated, parameter.semantic.place);
                    }
                }
            }
        }

        // 2. Block structural parameters may be overwritten by loop backedges.
        for block in &source.blocks {
            for parameter in block.structural_parameters.iter() {
                mark(&mut mutated, parameter.place);
                mark(&mut other_mutated, parameter.place);
            }
        }

        let mark_result_if_restricted =
            |result: &StructuralOperationResult,
             mutated: &mut Vec<PlaceId>,
             other_mutated: &mut Vec<PlaceId>| {
                if !result.claims.is_empty()
                    || !result.qualification_establishments.is_empty()
                    || !matches!(
                        result.multiplicity,
                        StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                    )
                {
                    mutated.push(result.place);
                    other_mutated.push(result.place);
                }
            };

        let mark_call = |call: &LegalizedScalarCall,
                         allow_owned_readonly: bool,
                         mutated: &mut Vec<PlaceId>,
                         other_mutated: &mut Vec<PlaceId>,
                         needs_memory_home: &mut Vec<PlaceId>| {
            for arg in &call.arguments {
                if let LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } = arg
                {
                    let readonly = semantic.access == StructuralAccess::SharedBorrow
                        || (allow_owned_readonly && semantic.access == StructuralAccess::Owned);
                    if !readonly {
                        mutated.push(semantic.place);
                        other_mutated.push(semantic.place);
                    }
                    if !allow_owned_readonly
                        || semantic.access != StructuralAccess::Owned
                        || !semantic.path.is_empty()
                        || !indices.is_empty()
                        || target.source_byte_offset != 0
                        || !fragment_compatible_call_argument(target)
                    {
                        needs_memory_home.push(semantic.place);
                    }
                }
            }
            for binding in &call.access_bindings {
                if let Some(LegalizedScalarArgument::Structural { semantic, .. }) =
                    call.arguments.get(binding.argument_index as usize)
                {
                    mutated.push(semantic.place);
                    other_mutated.push(semantic.place);
                    needs_memory_home.push(semantic.place);
                }
            }
            if let Some(result) = &call.structural_result {
                mark_result_if_restricted(result, mutated, other_mutated);
            }
        };

        let is_shared_reference_type = |ty: StructuralTypeId| -> bool {
            source.structural.as_ref().is_some_and(|_| {
                source.geometry().declaration(ty).is_ok_and(|decl| {
                    matches!(
                        decl.shape,
                        terminal_psi::StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                })
            })
        };

        // 3. Scan every instruction and terminator exhaustively.
        for block in &source.blocks {
            for row in &block.instructions {
                match &row.kind {
                    Kind::PackedIntegerUnary {
                        source: src,
                        result,
                        ..
                    }
                    | Kind::PackedFloatUnary {
                        source: src,
                        result,
                        ..
                    } => {
                        needs_memory_home.push(src.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::PackedIntegerBinary {
                        left,
                        right,
                        result,
                        ..
                    }
                    | Kind::PackedFloatBinary {
                        left,
                        right,
                        result,
                        ..
                    } => {
                        needs_memory_home.push(left.place);
                        needs_memory_home.push(right.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::PackedFloatTernary {
                        a, b, c, result, ..
                    } => {
                        needs_memory_home.push(a.place);
                        needs_memory_home.push(b.place);
                        needs_memory_home.push(c.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishRecord { result, fields, .. } => {
                        for field in fields {
                            if let RecordFieldValue::Structural(arg) = &field.value
                                && (arg.access != StructuralAccess::Owned || !arg.path.is_empty())
                            {
                                needs_memory_home.push(arg.place);
                            }
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishStructuralArray {
                        result, elements, ..
                    } => {
                        for arg in elements {
                            needs_memory_home.push(arg.place);
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::StructuralLeafCopy {
                        result,
                        source: src,
                        byte_offset,
                        indices,
                        path,
                        ..
                    } => {
                        let whole = matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                                if p.is_empty()
                        );
                        if !whole || *byte_offset != 0 || !indices.is_empty() {
                            needs_memory_home.push(*src);
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishScalarArray { result, .. }
                    | Kind::EstablishZeroedStructural { result, .. }
                    | Kind::EstablishStructuralLocal { result, .. } => {
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishCase { result, fields, .. } => {
                        for field in fields {
                            if let RecordFieldValue::Structural(arg) = &field.value
                                && (arg.access != StructuralAccess::Owned || !arg.path.is_empty())
                            {
                                needs_memory_home.push(arg.place);
                            }
                        }
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::StoreStructuralField { destination, .. } => {
                        let dest = destination.place();
                        mutated.push(dest);
                        needs_memory_home.push(dest);
                        if let Some((_, count)) = store_counts.iter_mut().find(|(p, _)| *p == dest)
                        {
                            *count = count.saturating_add(1);
                        } else {
                            store_counts.push((dest, 1));
                        }
                    }
                    Kind::StructuralScalarFieldStore { destination, .. }
                    | Kind::WriteOnlyPrimitiveStore { destination, .. } => {
                        mutated.push(destination.place());
                        other_mutated.push(destination.place());
                    }
                    Kind::PrimitiveLocalStore { destination, .. } => {
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                    }
                    Kind::ByteSequenceStore {
                        destination,
                        source: src,
                        ..
                    } => {
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                        needs_memory_home.push(*src);
                    }
                    Kind::EstablishPrimitiveLocal { result, .. } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                    }
                    Kind::StructuralByteSequenceFieldStore {
                        destination,
                        source: src,
                        ..
                    } => {
                        mutated.push(destination.place);
                        other_mutated.push(destination.place);
                        needs_memory_home.push(*src);
                    }
                    Kind::StructuralByteViewFieldStore { destination, .. }
                    | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
                    | Kind::ByteSequenceWrite { destination, .. }
                    | Kind::ElementViewWrite { destination, .. } => {
                        mutated.push(destination.place);
                        other_mutated.push(destination.place);
                    }
                    Kind::EstablishReference {
                        result,
                        source: src,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        needs_memory_home.push(src.place);
                        if !is_shared_reference_type(result.structural_type) {
                            mutated.push(src.place);
                            other_mutated.push(src.place);
                        }
                    }
                    Kind::EstablishAccessReference {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::ElementViewFixedArray {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::UpgradeMutability {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::ByteSequenceSubslice {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::ElementViewSubslice {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::SplitActivationClaim {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::SplitRun {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::InitializeByteRun {
                        result,
                        source: src,
                        ..
                    }
                    | Kind::EstablishRunSlice {
                        result,
                        source: src,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        mutated.push(src.place);
                        other_mutated.push(src.place);
                    }
                    Kind::EstablishElementView {
                        result,
                        destination,
                        source: src,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                        mutated.push(src.place);
                        other_mutated.push(src.place);
                    }
                    Kind::BorrowAt { result, .. }
                    | Kind::EstablishActivationClaim { result, .. }
                    | Kind::EstablishNativeCodeLayout { result, .. }
                    | Kind::HostedReadByte { result, .. }
                    | Kind::IeeeFloatClassify { result, .. } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                    }
                    Kind::EstablishByteSequenceConcatenation {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        needs_memory_home.push(left.source());
                        needs_memory_home.push(right.source());
                    }
                    Kind::MergeActivationClaim {
                        result,
                        lower,
                        upper,
                        ..
                    } => {
                        for place in [result.place, lower.place, upper.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::MergeRun {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        for place in [result.place, left.place, right.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::ReleaseActivationClaim { source: src, .. } => {
                        mutated.push(src.place);
                        other_mutated.push(src.place);
                    }
                    Kind::ReleaseReference { source: src, .. }
                    | Kind::ObserveStorageLocation { source: src, .. }
                    | Kind::GlobalDescriptorTable { source: src, .. }
                    | Kind::FxState { source: src, .. } => {
                        mutated.push(*src);
                        other_mutated.push(*src);
                    }
                    Kind::DecomposeStructuralValue { subject } => {
                        mutated.push(subject.place);
                        other_mutated.push(subject.place);
                    }
                    Kind::EstablishTrivialAffineLocal { place, .. }
                    | Kind::EstablishByteSequenceLiteral {
                        destination: place, ..
                    } => {
                        mutated.push(place.id);
                        other_mutated.push(place.id);
                    }
                    Kind::InstallStaticInterrupt {
                        arguments, calls, ..
                    } => {
                        for arg in arguments {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                        for call in calls {
                            mark_call(
                                call,
                                false,
                                &mut mutated,
                                &mut other_mutated,
                                &mut needs_memory_home,
                            );
                        }
                    }
                    Kind::StaticInterrupt { token, result, .. } => {
                        mutated.push(token.place);
                        other_mutated.push(token.place);
                        if let Some(res) = result {
                            mutated.push(res.place);
                            other_mutated.push(res.place);
                        }
                    }
                    Kind::AccessLifecycle {
                        operands, result, ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        use operation_operands::access_lifecycles::AccessLifecycleOperands;
                        match operands {
                            AccessLifecycleOperands::Relocate {
                                source,
                                destination,
                                source_profile,
                                destination_profile,
                            } => {
                                for place in [
                                    source.place,
                                    destination.place,
                                    source_profile.place,
                                    destination_profile.place,
                                ] {
                                    mutated.push(place);
                                    other_mutated.push(place);
                                }
                            }
                            AccessLifecycleOperands::Initialize {
                                storage,
                                value,
                                profile,
                            } => {
                                for place in [storage.place, value.place, profile.place] {
                                    mutated.push(place);
                                    other_mutated.push(place);
                                }
                            }
                            AccessLifecycleOperands::MoveOut { storage, profile }
                            | AccessLifecycleOperands::View { storage, profile } => {
                                for place in [storage.place, profile.place] {
                                    mutated.push(place);
                                    other_mutated.push(place);
                                }
                            }
                        }
                    }
                    Kind::ActivateTaskRegister {
                        gdt,
                        task_state,
                        scratch,
                        ..
                    } => {
                        for place in [gdt.place, task_state.place, scratch.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                        for place in [gdt.place, scratch.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::AccessorScalarAccess {
                        location, transfer, ..
                    } => {
                        mutated.push(location.place);
                        other_mutated.push(location.place);
                        if let target_vocabulary::storage::AccessorTransfer::Structural {
                            replacement: Some((arg, _)),
                            ..
                        } = transfer
                        {
                            needs_memory_home.push(arg.place);
                        }
                    }
                    Kind::AtomicAccess {
                        location, outcome, ..
                    } => {
                        mutated.push(location.place);
                        other_mutated.push(location.place);
                        if let Some((res, _)) = outcome {
                            mutated.push(res.place);
                            other_mutated.push(res.place);
                        }
                    }
                    Kind::Call(call) => {
                        mark_call(
                            call,
                            true,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                    Kind::NormalizedForeignCall(call) => {
                        for arg in &call.structural_arguments {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                    }
                    Kind::StructuralScalarFieldRead { source: arg, .. } => {
                        let fragment_ok = direct_fragment_scalar_read_geometry(source, row)
                            .is_some_and(|(place, offset, size)| {
                                place == arg.place
                                    && size > 0
                                    && offset / 8 == (offset + size - 1) / 8
                            });
                        if !fragment_ok {
                            needs_memory_home.push(arg.place);
                        }
                    }
                    Kind::PrimitiveScalarRead { source: src, .. } => {
                        let fragment_ok = direct_fragment_scalar_read_geometry(source, row)
                            .is_some_and(|(place, offset, size)| {
                                place == *src && size > 0 && offset / 8 == (offset + size - 1) / 8
                            });
                        if !fragment_ok {
                            needs_memory_home.push(*src);
                        }
                    }
                    Kind::StructuralCaseMembership { source: src, .. } => {
                        needs_memory_home.push(*src);
                    }
                    Kind::StructuralByteSequenceFieldRead { source: arg, .. }
                    | Kind::StructuralByteSequenceFieldLength { source: arg, .. }
                    | Kind::ByteSequenceRead { source: arg, .. }
                    | Kind::ByteSequenceLength { source: arg, .. }
                    | Kind::ElementViewRead { source: arg, .. }
                    | Kind::ElementViewLength { source: arg, .. } => {
                        needs_memory_home.push(arg.place);
                    }
                    Kind::ByteSequenceEqual { left, right } => {
                        needs_memory_home.push(left.source());
                        needs_memory_home.push(right.source());
                    }
                    Kind::ByteSequencePredicate { operand, .. } => {
                        needs_memory_home.push(operand.source());
                    }
                    // Scalar-only instructions never touch structural places.
                    Kind::ProgramImageAddress { .. }
                    | Kind::MachineAddress { .. }
                    | Kind::ReadSegmentSelector { .. }
                    | Kind::ReadTaskRegister { .. }
                    | Kind::RegisterAccess { .. }
                    | Kind::PortWrite { .. }
                    | Kind::AtomicFence { .. }
                    | Kind::SelectMachine { .. }
                    | Kind::FloatResultPolicy { .. }
                    | Kind::IeeeFloatCompare { .. }
                    | Kind::NearestIeeeFloatArithmetic { .. }
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::BoundarySettlement(_)
                    | Kind::Constant(_)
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
                    | Kind::Compare { .. } => {}
                }
            }

            let mark_bindings =
                |bindings: &[legalized_operations::LegalizedStructuralBinding],
                 mutated: &mut Vec<PlaceId>,
                 other_mutated: &mut Vec<PlaceId>| {
                    for binding in bindings {
                        mutated.push(binding.semantic.argument.place);
                        other_mutated.push(binding.semantic.argument.place);
                        mutated.push(binding.semantic.parameter);
                        other_mutated.push(binding.semantic.parameter);
                    }
                };

            let mark_return = |returned: &legalized_operations::LegalizedScalarReturn,
                               needs_memory_home: &mut Vec<PlaceId>| {
                match &returned.value {
                    legalized_operations::LegalizedScalarReturnValue::Structural {
                        source:
                            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                result,
                                ..
                            },
                    } => {
                        if !return_placement_fragment_compatible(source.call_plan.result.as_ref()) {
                            needs_memory_home.push(result.place);
                        }
                    }
                    legalized_operations::LegalizedScalarReturnValue::SharedDescriptor {
                        place,
                    }
                    | legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                        place,
                    } => {
                        needs_memory_home.push(*place);
                    }
                    _ => {}
                }
            };

            match &block.terminator {
                LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                    mark_call(
                        call,
                        false,
                        &mut mutated,
                        &mut other_mutated,
                        &mut needs_memory_home,
                    );
                }
                LegalizedScalarTerminator::ReturnCleanup {
                    returned, calls, ..
                } => {
                    mark_return(returned, &mut needs_memory_home);
                    for (_, call) in calls {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        needs_memory_home.push(arg.place);
                        if arg.access != StructuralAccess::SharedBorrow {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                    }
                }
                LegalizedScalarTerminator::Jump { successor, .. } => {
                    mark_bindings(
                        &successor.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    for (_, call) in &successor.cleanup_calls {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    mark_bindings(
                        &when_true.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    mark_bindings(
                        &when_false.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    for (_, call) in when_true
                        .cleanup_calls
                        .iter()
                        .chain(&when_false.cleanup_calls)
                    {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::StructuralCase {
                    source: subject,
                    cases,
                    ..
                } => {
                    match subject {
                        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                            result,
                            ..
                        } => needs_memory_home.push(result.place),
                        legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                            declaration,
                            ..
                        }
                        | legalized_operations::LegalizedStructuralCaseSource::Parameter {
                            declaration,
                        }
                        | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                            declaration,
                        } => needs_memory_home.push(declaration.place),
                    }
                    for case in cases {
                        mark_bindings(&case.structural_bindings, &mut mutated, &mut other_mutated);
                        for (_, call) in &case.cleanup_calls {
                            mark_call(
                                call,
                                false,
                                &mut mutated,
                                &mut other_mutated,
                                &mut needs_memory_home,
                            );
                        }
                    }
                }
                LegalizedScalarTerminator::PrivilegeExit {
                    restored_registers: Some(regs),
                    ..
                } => {
                    needs_memory_home.push(regs.source);
                }
                LegalizedScalarTerminator::Return(returned) => {
                    mark_return(returned, &mut needs_memory_home);
                }
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }

        mutated.sort_unstable();
        mutated.dedup();
        other_mutated.sort_unstable();
        other_mutated.dedup();
        pointer_backed.sort_unstable_by_key(|(place, _)| *place);
        pointer_backed.dedup_by_key(|(place, _)| *place);

        // 4. Count incoming CFG edges so deferred-local scans can follow
        //    single-predecessor unconditional jumps (`EstablishZeroedStructural`
        //    followed by a straight-line jump into the sole `StoreStructuralField`).
        let block_count = source.blocks.len();
        let block_pos = |id: semantic_vocabulary::BlockId| -> Option<usize> {
            source.blocks.iter().position(|block| block.id == id)
        };
        let mut pred_counts = vec![0u32; block_count];
        for block in &source.blocks {
            let mut bump = |target: semantic_vocabulary::BlockId| {
                if let Some(pos) = block_pos(target) {
                    pred_counts[pos] = pred_counts[pos].saturating_add(1);
                }
            };
            match &block.terminator {
                LegalizedScalarTerminator::Jump { successor, .. } => bump(successor.target),
                LegalizedScalarTerminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    bump(when_true.target);
                    bump(when_false.target);
                }
                LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                    for case in cases {
                        bump(case.target);
                    }
                }
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::InvokeNoNormal { .. }
                | LegalizedScalarTerminator::ExternalCompletion { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit { .. }
                | LegalizedScalarTerminator::Return(_)
                | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
            }
        }

        // 5. Identify single-overwrite structural locals eligible for deferred aliasing
        //    and locals whose initial zero-fill is unconditionally overwritten before
        //    any mention by a full-extent `StoreStructuralField`.
        let mut deferred_locals = Vec::new();
        let mut overwritten_before_read = Vec::new();
        for (start_block, block) in source.blocks.iter().enumerate() {
            for (i, row) in block.instructions.iter().enumerate() {
                let (result, dest_shape) = match &row.kind {
                    Kind::EstablishStructuralLocal { result, shape }
                    | Kind::EstablishZeroedStructural { result, shape } => (result, *shape),
                    _ => continue,
                };
                let dest = result.place;
                if dest_shape.byte_size == 0 {
                    continue;
                }
                let deferred_eligible = result.claims.is_empty()
                    && result.qualification_establishments.is_empty()
                    && matches!(
                        result.multiplicity,
                        StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                    )
                    && !is_view_descriptor(source, result.structural_type)
                    && other_mutated.binary_search(&dest).is_err()
                    && store_counts
                        .iter()
                        .any(|&(p, count)| p == dest && count == 1);
                // Walk straight-line single-predecessor blocks after `(start_block, i)`
                // until the first full-extent `StoreStructuralField` of `dest` or an
                // intervening mention of `dest`.
                let mut found_deferred = None;
                let mut found_full_overwrite = false;
                let mut cur_block = start_block;
                let mut start_idx = i + 1;
                let mut visited = vec![false; block_count];
                visited[start_block] = true;
                'walk: loop {
                    for later in &source.blocks[cur_block].instructions[start_idx..] {
                        if let Kind::StoreStructuralField {
                            destination,
                            path,
                            field,
                            value,
                            byte_offset,
                            shape: store_shape,
                            indices,
                        } = &later.kind
                            && destination.place() == dest
                        {
                            let is_full_overwrite = matches!(
                                destination,
                                operation_operands::structural_stores::StructuralWindowRoot::OwnedResult { .. }
                            ) && path.is_empty()
                                && field.is_none()
                                && indices.is_empty()
                                && *byte_offset == 0
                                && store_shape.byte_size == dest_shape.byte_size
                                && *value != dest;
                            if is_full_overwrite {
                                found_full_overwrite = true;
                                if deferred_eligible
                                    && store_shape.alignment >= dest_shape.alignment
                                    && mutated.binary_search(value).is_err()
                                {
                                    let src_shape_ok = source.structural.is_some()
                                        && source
                                            .geometry()
                                            .declaration(destination.structural_type())
                                            .is_ok()
                                        && pointer_backed
                                            .binary_search_by_key(value, |(place, _)| *place)
                                            .ok()
                                            .map(|idx| pointer_backed[idx].1)
                                            .and_then(|src_ty| source.geometry().shape(src_ty).ok())
                                            .is_some_and(|src_shape| {
                                                src_shape.byte_size >= dest_shape.byte_size
                                                    && src_shape.alignment >= dest_shape.alignment
                                            });
                                    if src_shape_ok {
                                        found_deferred = Some((later.operation, *value));
                                    }
                                }
                            }
                            break 'walk;
                        }
                        if instruction_mentions_place(later, dest) {
                            break 'walk;
                        }
                    }
                    let LegalizedScalarTerminator::Jump { successor, .. } =
                        &source.blocks[cur_block].terminator
                    else {
                        break 'walk;
                    };
                    if !successor.structural_bindings.is_empty()
                        || !successor.cleanup_calls.is_empty()
                    {
                        break 'walk;
                    }
                    let Some(next_block) = block_pos(successor.target) else {
                        break 'walk;
                    };
                    if pred_counts[next_block] != 1
                        || visited[next_block]
                        || source.blocks[next_block].id == source.entry_block
                        || !source.blocks[next_block].structural_parameters.is_empty()
                    {
                        break 'walk;
                    }
                    visited[next_block] = true;
                    cur_block = next_block;
                    start_idx = 0;
                }
                if let Some((store_op, src)) = found_deferred {
                    deferred_locals.push(DeferredLocalAlias {
                        dest,
                        establish_op: row.operation,
                        store_op,
                        source: src,
                    });
                } else if found_full_overwrite {
                    overwritten_before_read.push((row.operation, dest));
                }
            }
        }
        deferred_locals.sort_unstable_by_key(|entry| entry.dest);
        overwritten_before_read.sort_unstable();
        for entry in &deferred_locals {
            needs_memory_home.push(entry.source);
            needs_memory_home.push(entry.dest);
        }
        needs_memory_home.sort_unstable();
        needs_memory_home.dedup();

        // 6. Identify `EstablishRecord` operations that flow exclusively
        //    (optionally through deferred-local stores) into an indirect `Return`,
        //    allowing direct construction into the caller-supplied return buffer.
        let mut direct_indirect_return_records = Vec::new();
        if let Some(result_placement) = source.call_plan.result.as_ref()
            && crate::instruction_selection::selection::aggregate_result_input::indirect_result(
                result_placement,
            )
            .is_some()
            && source
                .structural
                .as_ref()
                .and_then(|signature| signature.result.as_ref())
                .is_some()
            && result_placement.shape.byte_size > 0
        {
            for block in &source.blocks {
                let LegalizedScalarTerminator::Return(returned) = &block.terminator else {
                    continue;
                };
                let legalized_operations::LegalizedScalarReturnValue::Structural {
                    source:
                        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                            operation: return_producer,
                            result: return_result,
                        },
                } = &returned.value
                else {
                    continue;
                };
                for row in &block.instructions {
                    let Kind::EstablishRecord { result, shape, .. } = &row.kind else {
                        continue;
                    };
                    if *shape != result_placement.shape
                        || !result.claims.is_empty()
                        || !result.qualification_establishments.is_empty()
                        || !matches!(
                            result.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        )
                        || is_view_descriptor(source, result.structural_type)
                        || mutated.binary_search(&result.place).is_ok()
                    {
                        continue;
                    }
                    let mut current_producer = row.operation;
                    let mut current_store_op = row.operation;
                    let mut current_place = result.place;
                    let mut reaches_return = false;
                    for _ in 0..5 {
                        let mut next_hop: Option<(OperationId, OperationId, PlaceId)> = None;
                        let mut sole_use_ok = true;
                        for check_block in &source.blocks {
                            for check_row in &check_block.instructions {
                                if check_row.operation == current_producer
                                    || check_row.operation == current_store_op
                                {
                                    continue;
                                }
                                if !instruction_mentions_place(check_row, current_place) {
                                    continue;
                                }
                                if check_block.id != block.id || next_hop.is_some() {
                                    sole_use_ok = false;
                                    break;
                                }
                                if let Kind::StoreStructuralField {
                                    destination, value, ..
                                } = &check_row.kind
                                    && *value == current_place
                                    && let Ok(idx) = deferred_locals
                                        .binary_search_by_key(&destination.place(), |e| e.dest)
                                    && deferred_locals[idx].store_op == check_row.operation
                                    && deferred_locals[idx].source == current_place
                                {
                                    next_hop = Some((
                                        deferred_locals[idx].establish_op,
                                        deferred_locals[idx].store_op,
                                        destination.place(),
                                    ));
                                } else {
                                    sole_use_ok = false;
                                    break;
                                }
                            }
                            if !sole_use_ok {
                                break;
                            }
                            if check_block.id != block.id
                                && terminator_mentions_place(&check_block.terminator, current_place)
                            {
                                sole_use_ok = false;
                                break;
                            }
                        }
                        if !sole_use_ok {
                            break;
                        }
                        if let Some((hop_producer, hop_store, hop_place)) = next_hop {
                            if terminator_mentions_place(&block.terminator, current_place) {
                                break;
                            }
                            current_producer = hop_producer;
                            current_store_op = hop_store;
                            current_place = hop_place;
                            continue;
                        }
                        if current_producer == *return_producer
                            && current_place == return_result.place
                        {
                            reaches_return = true;
                        }
                        break;
                    }
                    if reaches_return {
                        direct_indirect_return_records.push((row.operation, result.place));
                    }
                }
            }
        }
        direct_indirect_return_records.sort_unstable();
        direct_indirect_return_records.dedup();

        // 7. Identify same-block `StructuralLeafCopy` operations whose unmutated
        //    result never escapes its defining block and has no memory-mutating
        //    instruction or call strictly before its last use in that block.
        let mut same_block_unmutated_leaf_copies = Vec::new();
        for (def_block_idx, block) in source.blocks.iter().enumerate() {
            for (def_inst_idx, row) in block.instructions.iter().enumerate() {
                let Kind::StructuralLeafCopy {
                    result,
                    source: copy_src,
                    shape,
                    path,
                    ..
                } = &row.kind
                else {
                    continue;
                };
                if shape.byte_size == 0
                    || result.place == *copy_src
                    || !matches!(
                        path,
                        operation_operands::structural_stores::StructuralCopyPath::Ordinary(_)
                    )
                    || !result.claims.is_empty()
                    || !result.qualification_establishments.is_empty()
                    || !matches!(
                        result.multiplicity,
                        StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                    )
                    || is_view_descriptor(source, result.structural_type)
                    || mutated.binary_search(&result.place).is_ok()
                {
                    continue;
                }
                if terminator_mentions_place(&block.terminator, result.place) {
                    continue;
                }
                if block.instructions[..def_inst_idx]
                    .iter()
                    .any(|prev| instruction_mentions_place(prev, result.place))
                {
                    continue;
                }
                let escapes_block = source.blocks.iter().enumerate().any(|(b_idx, other)| {
                    b_idx != def_block_idx
                        && (other
                            .instructions
                            .iter()
                            .any(|inst| instruction_mentions_place(inst, result.place))
                            || terminator_mentions_place(&other.terminator, result.place))
                });
                if escapes_block {
                    continue;
                }
                let Some(last_use) = ((def_inst_idx + 1)..block.instructions.len()).rfind(|&idx| {
                    instruction_mentions_place(&block.instructions[idx], result.place)
                }) else {
                    continue;
                };
                let intervening_mutation = block.instructions[(def_inst_idx + 1)..last_use]
                    .iter()
                    .any(instruction_may_mutate_existing_memory);
                if intervening_mutation {
                    continue;
                }
                let last_row = &block.instructions[last_use];
                let last_use_safe = if !instruction_may_mutate_existing_memory(last_row) {
                    true
                } else if let Kind::Call(call) = &last_row.kind {
                    // `Owned` call arguments are copied into outgoing call storage
                    // or registers before the call executes, so aliasing `result`
                    // to `copy_src` remains valid even if the callee mutates memory.
                    let all_owned = call.arguments.iter().all(|arg| match arg {
                        LegalizedScalarArgument::Structural { semantic, .. }
                            if semantic.place == result.place =>
                        {
                            semantic.access == StructuralAccess::Owned
                        }
                        _ => true,
                    });
                    let no_binding = !call.access_bindings.iter().any(|binding| {
                        matches!(
                            call.arguments.get(binding.argument_index as usize),
                            Some(LegalizedScalarArgument::Structural { semantic, .. })
                                if semantic.place == result.place
                        )
                    });
                    all_owned && no_binding
                } else {
                    false
                };
                if last_use_safe {
                    same_block_unmutated_leaf_copies.push((row.operation, result.place));
                }
            }
        }
        same_block_unmutated_leaf_copies.sort_unstable();
        same_block_unmutated_leaf_copies.dedup();

        Self {
            mutated,
            needs_memory_home,
            deferred_locals,
            overwritten_before_read,
            direct_indirect_return_records,
            same_block_unmutated_leaf_copies,
        }
    }

    pub(crate) fn is_direct_indirect_return_record(&self, op: OperationId, place: PlaceId) -> bool {
        self.direct_indirect_return_records
            .binary_search(&(op, place))
            .is_ok()
    }

    pub(crate) fn is_same_block_unmutated_leaf_copy(
        &self,
        op: OperationId,
        place: PlaceId,
    ) -> bool {
        self.same_block_unmutated_leaf_copies
            .binary_search(&(op, place))
            .is_ok()
    }

    pub(crate) fn is_overwritten_before_read(&self, op: OperationId, place: PlaceId) -> bool {
        self.overwritten_before_read
            .binary_search(&(op, place))
            .is_ok()
    }

    pub(crate) fn is_immutable_result(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
    }

    pub(crate) fn is_fragment_eligible(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
            && self.needs_memory_home.binary_search(&place).is_err()
    }

    pub(crate) fn is_immutable_source(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
            || self
                .deferred_locals
                .binary_search_by_key(&place, |entry| entry.dest)
                .is_ok()
    }

    pub(crate) fn is_deferred_establish(&self, op: OperationId, place: PlaceId) -> bool {
        self.deferred_locals
            .binary_search_by_key(&place, |entry| entry.dest)
            .is_ok_and(|idx| self.deferred_locals[idx].establish_op == op)
    }

    pub(crate) fn is_deferred_store(&self, op: OperationId, dest: PlaceId, src: PlaceId) -> bool {
        self.deferred_locals
            .binary_search_by_key(&dest, |entry| entry.dest)
            .is_ok_and(|idx| {
                let entry = self.deferred_locals[idx];
                entry.store_op == op && entry.source == src
            })
    }

    /// True when a 4-, 8-, or 16-byte packed result flows exclusively through
    /// optional deferred-local and single-field zero-offset wrapper forwarding
    /// into a direct GPR `ReturnAggregate`, so it can be extracted into GPR
    /// fragments without allocating a stack slot.
    pub(crate) fn packed_result_returns_in_gprs(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        result_bytes: u32,
    ) -> bool {
        let Some(result_placement) = source.call_plan.result.as_ref() else {
            return false;
        };
        let is_gpr = |reg: &calling_conventions::MachineRegister| {
            !matches!(
                reg,
                calling_conventions::MachineRegister::Aarch64V(_)
                    | calling_conventions::MachineRegister::X86Xmm(_)
            )
        };
        let locations_match = match (result_bytes, result_placement.locations.as_slice()) {
            (
                16,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                    calling_conventions::ValueLocation::Register {
                        register: r1,
                        value_byte_offset: 8,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0) && is_gpr(r1),
            (
                8,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0),
            (
                4,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 4,
                    },
                ],
            ) => is_gpr(r0),
            _ => false,
        };
        if result_placement.shape.byte_size != result_bytes
            || !locations_match
            || source.structural.is_none()
        {
            return false;
        }
        let mut current = result_place;
        let mut current_producer = producer_op;
        for _ in 0..5 {
            let mut next_hop: Option<(OperationId, PlaceId)> = None;
            let mut saw_return = false;
            for block in &source.blocks {
                for row in &block.instructions {
                    if row.operation == current_producer
                        || self.is_deferred_establish(row.operation, current)
                    {
                        continue;
                    }
                    if !instruction_mentions_place(row, current) {
                        continue;
                    }
                    if next_hop.is_some() {
                        return false;
                    }
                    match &row.kind {
                        Kind::StoreStructuralField {
                            destination, value, ..
                        } if *value == current
                            && self.is_deferred_store(
                                row.operation,
                                destination.place(),
                                current,
                            ) =>
                        {
                            next_hop = Some((row.operation, destination.place()));
                        }
                        Kind::StructuralLeafCopy {
                            result,
                            source: copy_src,
                            byte_offset,
                            shape,
                            indices,
                            path,
                            ..
                        } if *copy_src == current
                            && matches!(
                                path,
                                operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                                    segments
                                ) if segments.is_empty()
                            )
                            && *byte_offset == 0
                            && shape.byte_size == result_bytes
                            && indices.is_empty()
                            && result.claims.is_empty()
                            && result.qualification_establishments.is_empty()
                            && matches!(
                                result.multiplicity,
                                terminal_psi::StructuralMultiplicity::Unrestricted
                                    | terminal_psi::StructuralMultiplicity::Affine
                            )
                            && !is_view_descriptor(source, result.structural_type)
                            && self.is_fragment_eligible(result.place)
                            && self.is_immutable_source(current) =>
                        {
                            next_hop = Some((row.operation, result.place));
                        }
                        Kind::EstablishRecord {
                            result,
                            fields: initializers,
                            shape,
                            ..
                        } if shape.byte_size == result_bytes
                            && result.claims.is_empty()
                            && result.qualification_establishments.is_empty()
                            && matches!(
                                result.multiplicity,
                                terminal_psi::StructuralMultiplicity::Unrestricted
                                    | terminal_psi::StructuralMultiplicity::Affine
                            )
                            && !is_view_descriptor(source, result.structural_type)
                            && self.is_immutable_result(result.place)
                            && self.is_immutable_source(current)
                            && initializers.len() == 1
                            && matches!(
                                &initializers[0].value,
                                RecordFieldValue::Structural(arg)
                                    if arg.place == current
                                        && arg.access == StructuralAccess::Owned
                                        && arg.path.is_empty()
                            )
                            && crate::instruction_selection::selection::record_input::fields(
                                source, row,
                            )
                            .is_some_and(|fields| {
                                matches!(
                                    fields.as_slice(),
                                    [(0, field_shape, _)]
                                        if field_shape.byte_size == shape.byte_size
                                            && field_shape.alignment >= shape.alignment
                                )
                            })
                            && crate::instruction_selection::selection::reference_input::root_type(
                                source, current,
                            )
                            .is_some_and(|root| {
                                !is_view_descriptor(source, root)
                                    && source.geometry().shape(root).ok().is_some_and(|src_shape| {
                                        src_shape.byte_size >= shape.byte_size
                                            && src_shape.alignment >= shape.alignment
                                    })
                                    && crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
                                        root,
                                        crate::instruction_selection::selection::arrival_parameter_input::parameter(
                                            source, current,
                                        ),
                                        &[],
                                        source.geometry(),
                                    )
                                    .is_some_and(|geometry| {
                                        geometry.readable
                                            && geometry.byte_offset == 0
                                            && geometry.pointer_slots.is_empty()
                                            && geometry.elements.is_empty()
                                    })
                            }) =>
                        {
                            next_hop = Some((row.operation, result.place));
                        }
                        _ => return false,
                    }
                }
                match &block.terminator {
                    LegalizedScalarTerminator::Return(returned) => {
                        if return_value_mentions_place(&returned.value, current) {
                            if next_hop.is_some() {
                                return false;
                            }
                            saw_return = true;
                        }
                    }
                    LegalizedScalarTerminator::Jump { successor, .. } => {
                        if successor_mentions_place(successor, current) {
                            return false;
                        }
                    }
                    LegalizedScalarTerminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        if successor_mentions_place(when_true, current)
                            || successor_mentions_place(when_false, current)
                        {
                            return false;
                        }
                    }
                    LegalizedScalarTerminator::StructuralCase {
                        source: subject,
                        cases,
                        ..
                    } => {
                        let subject_place = match subject {
                            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                result,
                                ..
                            } => result.place,
                            legalized_operations::LegalizedStructuralCaseSource::Parameter {
                                declaration,
                            }
                            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                                declaration,
                            }
                            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                                declaration,
                                ..
                            } => declaration.place,
                        };
                        if subject_place == current
                            || cases.iter().any(|case| {
                                case.structural_bindings
                                    .iter()
                                    .any(|b| b.semantic.argument.place == current)
                                    || case
                                        .cleanup_calls
                                        .iter()
                                        .any(|(_, call)| call_mentions_place(call, current))
                            })
                        {
                            return false;
                        }
                    }
                    LegalizedScalarTerminator::ReturnCleanup {
                        returned, calls, ..
                    } => {
                        if calls
                            .iter()
                            .any(|(_, call)| call_mentions_place(call, current))
                            || return_value_mentions_place(&returned.value, current)
                        {
                            return false;
                        }
                    }
                    LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                        if call_mentions_place(call, current) {
                            return false;
                        }
                    }
                    LegalizedScalarTerminator::PrivilegeExit {
                        restored_registers: Some(regs),
                        ..
                    } if regs.source == current => return false,
                    _ => {}
                }
            }
            if saw_return {
                return next_hop.is_none();
            }
            let Some((hop_op, hop_place)) = next_hop else {
                return false;
            };
            current_producer = hop_op;
            current = hop_place;
        }
        false
    }

    /// True when a 16-byte packed result flows (optionally through deferred
    /// local stores across straight-line single-predecessor blocks) exclusively
    /// to later packed vector consumers along that same straight-line chain,
    /// never escaping through other instructions, terminators, or other blocks.
    pub(crate) fn packed_result_is_local_vector_only(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        consumer_admits: impl Fn(&LegalizedScalarInstruction, PlaceId) -> bool,
    ) -> bool {
        if source.structural.is_none() {
            return false;
        }
        let Some((def_block_idx, def_inst_idx)) =
            source.blocks.iter().enumerate().find_map(|(b_idx, block)| {
                block
                    .instructions
                    .iter()
                    .position(|inst| inst.operation == producer_op)
                    .map(|i_idx| (b_idx, i_idx))
            })
        else {
            return false;
        };
        let block_count = source.blocks.len();
        let block_pos = |id: semantic_vocabulary::BlockId| -> Option<usize> {
            source.blocks.iter().position(|block| block.id == id)
        };
        let mut pred_counts = vec![0u32; block_count];
        for block in &source.blocks {
            let mut bump = |target: semantic_vocabulary::BlockId| {
                if let Some(pos) = block_pos(target) {
                    pred_counts[pos] = pred_counts[pos].saturating_add(1);
                }
            };
            match &block.terminator {
                LegalizedScalarTerminator::Jump { successor, .. } => bump(successor.target),
                LegalizedScalarTerminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    bump(when_true.target);
                    bump(when_false.target);
                }
                LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                    for case in cases {
                        bump(case.target);
                    }
                }
                _ => {}
            }
        }
        // Build the straight-line single-predecessor block chain starting at
        // `def_block_idx` in strictly ascending block index order so lowering
        // always visits the producer before every consumer in the chain.
        let mut chain = vec![def_block_idx];
        let mut cur_block = def_block_idx;
        while let LegalizedScalarTerminator::Jump { successor, .. } =
            &source.blocks[cur_block].terminator
        {
            if !successor.structural_bindings.is_empty() || !successor.cleanup_calls.is_empty() {
                break;
            }
            let Some(next_idx) = block_pos(successor.target) else {
                break;
            };
            if next_idx <= cur_block
                || pred_counts[next_idx] != 1
                || source.blocks[next_idx].id == source.entry_block
                || !source.blocks[next_idx].structural_parameters.is_empty()
            {
                break;
            }
            chain.push(next_idx);
            cur_block = next_idx;
        }
        let mut current = result_place;
        let mut current_pos = (def_block_idx, def_inst_idx);
        for _ in 0..4 {
            for (b_idx, block) in source.blocks.iter().enumerate() {
                let in_chain = chain.contains(&b_idx);
                if !in_chain
                    && block.instructions.iter().any(|inst| {
                        !self.is_deferred_establish(inst.operation, current)
                            && instruction_mentions_place(inst, current)
                    })
                {
                    return false;
                }
                let terminator_mentions = match &block.terminator {
                    LegalizedScalarTerminator::Return(returned) => {
                        return_value_mentions_place(&returned.value, current)
                    }
                    LegalizedScalarTerminator::Jump { successor, .. } => {
                        successor_mentions_place(successor, current)
                    }
                    LegalizedScalarTerminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        successor_mentions_place(when_true, current)
                            || successor_mentions_place(when_false, current)
                    }
                    LegalizedScalarTerminator::StructuralCase {
                        source: subject,
                        cases,
                        ..
                    } => {
                        let subject_place = match subject {
                            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                result,
                                ..
                            } => result.place,
                            legalized_operations::LegalizedStructuralCaseSource::Parameter {
                                declaration,
                            }
                            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                                declaration,
                            }
                            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                                declaration,
                                ..
                            } => declaration.place,
                        };
                        subject_place == current
                            || cases.iter().any(|case| {
                                case.structural_bindings
                                    .iter()
                                    .any(|b| b.semantic.argument.place == current)
                                    || case
                                        .cleanup_calls
                                        .iter()
                                        .any(|(_, call)| call_mentions_place(call, current))
                            })
                    }
                    LegalizedScalarTerminator::ReturnCleanup {
                        returned, calls, ..
                    } => {
                        calls
                            .iter()
                            .any(|(_, call)| call_mentions_place(call, current))
                            || return_value_mentions_place(&returned.value, current)
                    }
                    LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                        call_mentions_place(call, current)
                    }
                    LegalizedScalarTerminator::PrivilegeExit {
                        restored_registers: Some(regs),
                        ..
                    } => regs.source == current,
                    _ => false,
                };
                if terminator_mentions {
                    return false;
                }
            }

            let mut next_hop: Option<((usize, usize), PlaceId)> = None;
            let mut packed_consumers = 0usize;
            for &b_idx in &chain {
                for (i_idx, inst) in source.blocks[b_idx].instructions.iter().enumerate() {
                    if (b_idx, i_idx) == current_pos
                        || self.is_deferred_establish(inst.operation, current)
                    {
                        continue;
                    }
                    if !instruction_mentions_place(inst, current) {
                        continue;
                    }
                    if (b_idx, i_idx) < current_pos {
                        return false;
                    }
                    match &inst.kind {
                        Kind::StoreStructuralField {
                            destination, value, ..
                        } if *value == current
                            && self.is_deferred_store(
                                inst.operation,
                                destination.place(),
                                current,
                            ) =>
                        {
                            if next_hop.is_some() || packed_consumers > 0 {
                                return false;
                            }
                            next_hop = Some(((b_idx, i_idx), destination.place()));
                        }
                        _ if next_hop.is_none() && consumer_admits(inst, current) => {
                            packed_consumers += 1;
                        }
                        _ => return false,
                    }
                }
            }
            if let Some((hop_pos, hop_place)) = next_hop {
                current_pos = hop_pos;
                current = hop_place;
            } else {
                return packed_consumers > 0;
            }
        }
        false
    }
}

fn return_value_mentions_place(
    value: &legalized_operations::LegalizedScalarReturnValue,
    target: PlaceId,
) -> bool {
    match value {
        legalized_operations::LegalizedScalarReturnValue::SharedDescriptor { place }
        | legalized_operations::LegalizedScalarReturnValue::StructuralParameter { place } => {
            *place == target
        }
        legalized_operations::LegalizedScalarReturnValue::Structural { source } => match source {
            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                result, ..
            } => result.place == target,
            legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                declaration,
            }
            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                declaration,
                ..
            } => declaration.place == target,
        },
        _ => false,
    }
}

fn call_mentions_place(call: &legalized_operations::LegalizedScalarCall, target: PlaceId) -> bool {
    call.arguments.iter().any(|arg| {
        matches!(
            arg,
            legalized_operations::LegalizedScalarArgument::Structural { semantic, .. }
                if semantic.place == target
        )
    })
}

fn successor_mentions_place(
    successor: &legalized_operations::LegalizedScalarSuccessor,
    target: PlaceId,
) -> bool {
    successor
        .structural_bindings
        .iter()
        .any(|binding| binding.semantic.argument.place == target)
        || successor
            .cleanup_calls
            .iter()
            .any(|(_, call)| call_mentions_place(call, target))
}

pub(crate) fn is_view_descriptor(source: &NativeFunction<'_>, ty: StructuralTypeId) -> bool {
    source.structural.as_ref().is_some_and(|_| {
        source
            .geometry()
            .declaration(ty)
            .is_ok_and(|decl| decl.shape.is_view_descriptor())
    })
}

/// Returns `(place, byte_offset, byte_size)` when `row` is a direct,
/// canonical, non-fragmented 1/2/4/8-byte scalar read (`StructuralScalarFieldRead`
/// or `PrimitiveScalarRead`) with no runtime indices and no pointer indirections.
pub(crate) fn direct_fragment_scalar_read_geometry(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
) -> Option<(PlaceId, u32, u32)> {
    let expected_place = match &row.kind {
        Kind::StructuralScalarFieldRead {
            source: argument,
            case: None,
            ..
        } if argument.path.is_empty() => argument.place,
        Kind::PrimitiveScalarRead {
            source: place,
            indices,
            ..
        } if indices.is_empty() => *place,
        _ => return None,
    };
    let definition = row.result?;
    let (place, byte_offset, pointer_slots) =
        crate::instruction_selection::selection::primitive_local_input::read_geometry(source, row)?;
    if place != expected_place || !pointer_slots.is_empty() {
        return None;
    }
    if crate::instruction_selection::selection::primitive_local_input::read_storage_fragments(
        source, row,
    )
    .is_some()
    {
        return None;
    }
    let codec = crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
        source, row,
    )?;
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())?;
    if codec != canonical || !matches!(codec.byte_size(), 1 | 2 | 4 | 8) {
        return None;
    }
    let shape =
        calling_conventions::terminal_layout::register_storage_shape(definition.scalar_type)?;
    if shape.byte_size != u32::from(codec.byte_size()) {
        return None;
    }
    Some((place, byte_offset, shape.byte_size))
}

fn fragment_compatible_call_argument(target: &target_vocabulary::TargetStructuralArgument) -> bool {
    if target.shape.byte_size == 0 || target.shape.byte_size > 16 {
        return false;
    }
    if crate::instruction_selection::selection::aggregate_result_input::indirect_argument(
        &target.destination,
    )
    .is_some()
    {
        return true;
    }
    target
        .destination
        .locations
        .iter()
        .all(|location| match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            }
            | calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                ..
            } => {
                *byte_size > 0
                    && value_byte_offset
                        .checked_add(*byte_size)
                        .is_some_and(|end| {
                            end <= target.shape.byte_size && *value_byte_offset / 8 == (end - 1) / 8
                        })
            }
            _ => false,
        })
}

fn return_placement_fragment_compatible(
    placement: Option<&calling_conventions::ValuePlacement>,
) -> bool {
    let Some(placement) = placement else {
        return false;
    };
    if !crate::instruction_selection::selection::aggregate_result_input::direct_fragments(placement)
        || crate::instruction_selection::selection::aggregate_result_input::indirect_result(
            placement,
        )
        .is_some()
    {
        return false;
    }
    let total = placement.shape.byte_size;
    if total == 0 || total > 16 {
        return false;
    }
    placement.locations.iter().all(|location| match location {
        calling_conventions::ValueLocation::Register {
            value_byte_offset,
            byte_size,
            ..
        } => {
            (*value_byte_offset == 0 && *byte_size == total.min(8))
                || (*value_byte_offset == 8 && total > 8 && *byte_size == total - 8)
        }
        _ => false,
    })
}

fn instruction_mentions_place(row: &LegalizedScalarInstruction, target: PlaceId) -> bool {
    match &row.kind {
        Kind::PackedIntegerUnary { source, result, .. }
        | Kind::PackedFloatUnary { source, result, .. } => {
            source.place == target || result.place == target
        }
        Kind::PackedIntegerBinary {
            left,
            right,
            result,
            ..
        }
        | Kind::PackedFloatBinary {
            left,
            right,
            result,
            ..
        } => left.place == target || right.place == target || result.place == target,
        Kind::PackedFloatTernary {
            a, b, c, result, ..
        } => a.place == target || b.place == target || c.place == target || result.place == target,
        Kind::EstablishRecord { result, fields, .. }
        | Kind::EstablishCase { result, fields, .. } => {
            result.place == target
                || fields.iter().any(|field| match &field.value {
                    RecordFieldValue::Structural(arg) => arg.place == target,
                    _ => false,
                })
        }
        Kind::EstablishStructuralArray {
            result, elements, ..
        } => result.place == target || elements.iter().any(|arg| arg.place == target),
        Kind::EstablishScalarArray { result, .. }
        | Kind::EstablishZeroedStructural { result, .. }
        | Kind::EstablishStructuralLocal { result, .. }
        | Kind::EstablishPrimitiveLocal { result, .. } => result.place == target,
        Kind::StructuralLeafCopy { result, source, .. } => {
            result.place == target || *source == target
        }
        Kind::StoreStructuralField {
            destination, value, ..
        } => destination.place() == target || *value == target,
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => *source == target,
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. } => source.place == target,
        Kind::ByteSequenceEqual { left, right } => {
            left.source() == target || right.source() == target
        }
        Kind::ByteSequencePredicate { operand, .. } => operand.source() == target,
        Kind::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            ..
        } => result.place == target || left.source() == target || right.source() == target,
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. } => destination.place() == target,
        Kind::PrimitiveLocalStore { destination, .. } => *destination == target,
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => *destination == target || *source == target,
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        } => destination.place == target || *source == target,
        Kind::StructuralByteViewFieldStore { destination, .. }
        | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
        | Kind::ByteSequenceWrite { destination, .. }
        | Kind::ElementViewWrite { destination, .. } => destination.place == target,
        Kind::Call(call) => {
            call_mentions_place(call, target)
                || call
                    .structural_result
                    .as_ref()
                    .is_some_and(|result| result.place == target)
        }
        Kind::NormalizedForeignCall(call) => call
            .structural_arguments
            .iter()
            .any(|arg| arg.place == target),
        // Scalar-only instructions never touch structural places.
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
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
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => false,
        // Any other instruction conservatively stops intervening-mention scans.
        _ => true,
    }
}

fn terminator_mentions_place(terminator: &LegalizedScalarTerminator, target: PlaceId) -> bool {
    match terminator {
        LegalizedScalarTerminator::Return(returned) => {
            return_value_mentions_place(&returned.value, target)
        }
        LegalizedScalarTerminator::ReturnCleanup {
            returned, calls, ..
        } => {
            return_value_mentions_place(&returned.value, target)
                || calls
                    .iter()
                    .any(|(_, call)| call_mentions_place(call, target))
        }
        LegalizedScalarTerminator::Jump { successor, .. } => {
            successor_mentions_place(successor, target)
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            successor_mentions_place(when_true, target)
                || successor_mentions_place(when_false, target)
        }
        LegalizedScalarTerminator::StructuralCase {
            source: subject,
            cases,
            ..
        } => {
            let subject_place = match subject {
                legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                    result,
                    ..
                } => result.place,
                legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
                | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                    declaration,
                }
                | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                    declaration,
                    ..
                } => declaration.place,
            };
            subject_place == target
                || cases.iter().any(|case| {
                    case.structural_bindings
                        .iter()
                        .any(|b| b.semantic.argument.place == target)
                        || case
                            .cleanup_calls
                            .iter()
                            .any(|(_, call)| call_mentions_place(call, target))
                })
        }
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => call_mentions_place(call, target),
        LegalizedScalarTerminator::ExternalCompletion {
            structural_arguments,
            ..
        } => structural_arguments.iter().any(|arg| arg.place == target),
        LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: Some(regs),
            ..
        } => regs.source == target,
        LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => false,
    }
}

/// Conservative check for whether `row` can write to pre-existing memory or invoke
/// a callee that may mutate pre-existing memory. Exhaustive over `Kind` so newly
/// added instructions must be explicitly classified.
fn instruction_may_mutate_existing_memory(row: &LegalizedScalarInstruction) -> bool {
    match &row.kind {
        // Pure scalar operations and read-only queries never write memory.
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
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
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        // Fresh structural initializations only write their own newly established place.
        | Kind::StructuralLeafCopy { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedFloatTernary { .. } => false,
        // Calls, stores, descriptor mutations, atomics, and host/machine effects may
        // mutate existing memory.
        Kind::Call(_)
        | Kind::NormalizedForeignCall(_)
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::SplitRun { .. }
        | Kind::InitializeByteRun { .. }
        | Kind::EstablishRunSlice { .. }
        | Kind::EstablishElementView { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::HostedReadByte { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::MergeRun { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::ReleaseReference { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. } => true,
    }
}

#[cfg(test)]
mod tests {
    use super::PlaceAliasingFacts;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use calling_conventions::{
        CallSignature, CallingPolicy, ValueClass, ValueShape, evaluate_call_plan,
    };
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarSuccessor, LegalizedScalarTerminator, LegalizedStructuralBinding,
        LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use operation_operands::structural_stores::{StructuralCopyPath, StructuralWindowRoot};
    use operation_operands::values::AbstractStructuralBinding;
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
        StructuralTypeId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use terminal_psi::{
        ArrayExtent, StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralOperationResult, StructuralParameterDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn test_types(
        elem_ty: StructuralTypeId,
        arr_ty: StructuralTypeId,
    ) -> Vec<StructuralTypeDeclaration> {
        let mut names = TerminalIdentityTableBuilder::default();
        let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: elem_ty,
                identity: names.intern("i32"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(i32_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: arr_ty,
                identity: names.intern("[i32; 4]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_ty,
                    length: ArrayExtent::Literal(4),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ]
    }

    fn test_result(
        place: PlaceId,
        ty: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralOperationResult {
        StructuralOperationResult {
            place,
            structural_type: ty,
            multiplicity,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        }
    }

    fn test_instruction(op: u64, kind: Kind) -> LegalizedScalarInstruction {
        LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            result: None,
            kind,
            work: Vec::new(),
            effect: EffectLink {
                input: op,
                output: op + 1,
            },
            ownership: Vec::new(),
        }
    }

    fn test_shape() -> ValueShape {
        ValueShape {
            byte_size: 16,
            alignment: 4,
            class: ValueClass::IntegerAggregate,
        }
    }

    fn analyze_blocks(
        elem_ty: StructuralTypeId,
        arr_ty: StructuralTypeId,
        blocks: Vec<LegalizedScalarBlock>,
    ) -> PlaceAliasingFacts {
        let entry_block = blocks[0].id;
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: test_types(elem_ty, arr_ty).into(),
                parameters: Vec::new(),
                structural_places: Vec::new(),
                entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
            }),
            blocks,
        };
        let geometries = NativeGeometries::new(
            std::iter::once(function.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = function.native_layout_inputs();
        let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
        PlaceAliasingFacts::analyze(&source)
    }

    fn ret_unit(edge: u64) -> LegalizedScalarTerminator {
        LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(edge).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: Vec::new(),
            effect: EffectLink {
                input: edge,
                output: edge + 1,
            },
            ownership: Vec::new(),
        })
    }

    #[test]
    fn deferred_local_aliases_across_single_predecessor_jump() {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let ty = StructuralTypeId::new(2).unwrap();
        let dest = PlaceId::new(1).unwrap();
        let src = PlaceId::new(2).unwrap();
        let shape = test_shape();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let dest_res = test_result(dest, ty, StructuralMultiplicity::Affine);
        let facts = analyze_blocks(
            elem_ty,
            ty,
            vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![
                        test_instruction(
                            1,
                            Kind::EstablishZeroedStructural {
                                result: dest_res.clone(),
                                shape,
                            },
                        ),
                        test_instruction(
                            2,
                            Kind::EstablishZeroedStructural {
                                result: test_result(src, ty, StructuralMultiplicity::Affine),
                                shape,
                            },
                        ),
                    ],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            work: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new(),
                        },
                        effect: EffectLink {
                            input: 3,
                            output: 4,
                        },
                        ownership: Vec::new(),
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![test_instruction(
                        3,
                        Kind::StoreStructuralField {
                            destination: StructuralWindowRoot::OwnedResult {
                                producer: OperationId::new(1).unwrap(),
                                result: dest_res,
                            },
                            path: Vec::new(),
                            field: None,
                            value: src,
                            byte_offset: 0,
                            shape,
                            indices: Vec::new(),
                        },
                    )],
                    terminator: ret_unit(2),
                },
            ],
        );
        assert!(facts.is_deferred_establish(OperationId::new(1).unwrap(), dest));
        assert!(facts.is_deferred_store(OperationId::new(3).unwrap(), dest, src));
        assert!(facts.is_immutable_source(dest));
        assert!(facts.is_immutable_result(src));
    }

    #[test]
    fn deferred_local_rejects_second_store_or_intervening_read() {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let ty = StructuralTypeId::new(2).unwrap();
        let dest = PlaceId::new(1).unwrap();
        let src = PlaceId::new(2).unwrap();
        let copy = PlaceId::new(3).unwrap();
        let shape = test_shape();
        let b1 = BlockId::new(1).unwrap();
        let dest_res = test_result(dest, ty, StructuralMultiplicity::Affine);
        let store_row = |op: u64| {
            test_instruction(
                op,
                Kind::StoreStructuralField {
                    destination: StructuralWindowRoot::OwnedResult {
                        producer: OperationId::new(1).unwrap(),
                        result: dest_res.clone(),
                    },
                    path: Vec::new(),
                    field: None,
                    value: src,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new(),
                },
            )
        };

        // Case 1: two stores to the same local must not defer.
        let two_stores = analyze_blocks(
            elem_ty,
            ty,
            vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(
                        1,
                        Kind::EstablishZeroedStructural {
                            result: dest_res.clone(),
                            shape,
                        },
                    ),
                    test_instruction(
                        2,
                        Kind::EstablishZeroedStructural {
                            result: test_result(src, ty, StructuralMultiplicity::Affine),
                            shape,
                        },
                    ),
                    store_row(3),
                    store_row(4),
                ],
                terminator: ret_unit(1),
            }],
        );
        assert!(!two_stores.is_deferred_establish(OperationId::new(1).unwrap(), dest));
        assert!(!two_stores.is_immutable_source(dest));

        // Case 2: an intervening read before the sole store observes the zeroed bytes.
        let intervening = analyze_blocks(
            elem_ty,
            ty,
            vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(
                        1,
                        Kind::EstablishZeroedStructural {
                            result: dest_res.clone(),
                            shape,
                        },
                    ),
                    test_instruction(
                        2,
                        Kind::EstablishZeroedStructural {
                            result: test_result(src, ty, StructuralMultiplicity::Affine),
                            shape,
                        },
                    ),
                    test_instruction(
                        3,
                        Kind::StructuralLeafCopy {
                            result: test_result(copy, ty, StructuralMultiplicity::Unrestricted),
                            source: dest,
                            byte_offset: 0,
                            shape,
                            indices: Vec::new(),
                            path: StructuralCopyPath::Ordinary(Vec::new()),
                        },
                    ),
                    store_row(4),
                ],
                terminator: ret_unit(1),
            }],
        );
        assert!(!intervening.is_deferred_establish(OperationId::new(1).unwrap(), dest));
        assert!(!intervening.is_immutable_source(dest));
    }

    #[test]
    fn linear_and_block_parameter_places_never_alias() {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let ty = StructuralTypeId::new(2).unwrap();
        let linear = PlaceId::new(1).unwrap();
        let passed = PlaceId::new(2).unwrap();
        let param = PlaceId::new(3).unwrap();
        let shape = test_shape();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let facts = analyze_blocks(
            elem_ty,
            ty,
            vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![
                        test_instruction(
                            1,
                            Kind::EstablishZeroedStructural {
                                result: test_result(linear, ty, StructuralMultiplicity::Linear),
                                shape,
                            },
                        ),
                        test_instruction(
                            2,
                            Kind::EstablishZeroedStructural {
                                result: test_result(
                                    passed,
                                    ty,
                                    StructuralMultiplicity::Unrestricted,
                                ),
                                shape,
                            },
                        ),
                    ],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            work: Vec::new(),
                            structural_bindings: vec![LegalizedStructuralBinding {
                                semantic: AbstractStructuralBinding {
                                    parameter: param,
                                    argument: StructuralArgument {
                                        place: passed,
                                        access: StructuralAccess::SharedBorrow,
                                        path: Vec::new(),
                                    },
                                },
                                indices: Vec::new(),
                            }],
                            cleanup_calls: Vec::new(),
                        },
                        effect: EffectLink {
                            input: 3,
                            output: 4,
                        },
                        ownership: Vec::new(),
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([StructuralParameterDeclaration {
                        position: 0,
                        place: param,
                        structural_type: ty,
                        access: StructuralAccess::SharedBorrow,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                    }]),
                    instructions: Vec::new(),
                    terminator: ret_unit(2),
                },
            ],
        );
        assert!(!facts.is_immutable_result(linear));
        assert!(!facts.is_immutable_source(linear));
        assert!(!facts.is_immutable_result(passed));
        assert!(!facts.is_immutable_source(passed));
        assert!(!facts.is_immutable_result(param));
        assert!(!facts.is_immutable_source(param));
    }

    #[test]
    fn fragment_eligibility_accepts_direct_reads_and_owned_calls_and_rejects_borrows() {
        let mut names = TerminalIdentityTableBuilder::default();
        let u64_closed =
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_ty = StructuralTypeId::new(1).unwrap();
        let rec_ty = StructuralTypeId::new(2).unwrap();
        let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let lo_ident = names.intern("lo");
        let hi_ident = names.intern("hi");
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: u64_ty,
                identity: names.intern("u64"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: rec_ty,
                identity: names.intern("Pair"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: f1,
                            identity: lo_ident,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: f2,
                            identity: hi_ident,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let shape = ValueShape::integer(16, 8);
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let borrow_call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: vec![ValueShape::borrowed_reference(16, 8)],
                result: None,
            },
        )
        .unwrap();
        let frag_place = PlaceId::new(10).unwrap();
        let borrowed_place = PlaceId::new(11).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let mut read_row = test_instruction(
            3,
            Kind::PrimitiveScalarRead {
                source: frag_place,
                path: vec![terminal_psi::StructuralPathSegment::Field(lo_ident)],
                indices: Vec::new(),
                storage_scalar: u64_scalar,
            },
        );
        read_row.result = Some(legalized_operations::LegalizedValueDefinition {
            value: semantic_vocabulary::ValueId::new(1).unwrap(),
            definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                block: b1,
                node: 2,
            },
            scalar_type: semantic_vocabulary::ClosedScalarType::Integer(u64_closed),
        });
        let borrow_call = legalized_operations::LegalizedScalarCall {
            suspension_crossing: None,
            arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
                semantic: StructuralArgument {
                    place: borrowed_place,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                },
                indices: Vec::new(),
                target: target_vocabulary::TargetStructuralArgument {
                    opened_referent: None,
                    place: borrowed_place,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                    root_structural_type: rec_ty,
                    structural_type: rec_ty,
                    shape,
                    source_byte_offset: 0,
                    fixed_array_length: None,
                    element_stride: None,
                    indices: Vec::new(),
                    source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: OperationId::new(2).unwrap(),
                    },
                    destination: borrow_call_plan.parameters[0].clone(),
                },
            }],
            call_plan: borrow_call_plan,
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
            result_placement: None,
            structural_result: None,
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
        };
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: b1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: types.into(),
                parameters: Vec::new(),
                structural_places: vec![
                    terminal_psi::StructuralPlaceDeclaration {
                        id: frag_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(1).unwrap(),
                            structural_type: rec_ty,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: borrowed_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(2).unwrap(),
                            structural_type: rec_ty,
                        },
                    },
                ],
                entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
            }),
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(
                        1,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                frag_place,
                                rec_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    ),
                    test_instruction(
                        2,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                borrowed_place,
                                rec_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    ),
                    read_row,
                    test_instruction(4, Kind::Call(borrow_call)),
                ],
                terminator: ret_unit(1),
            }],
        };
        let geometries = NativeGeometries::new(
            std::iter::once(function.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = function.native_layout_inputs();
        let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&source);
        assert!(facts.is_fragment_eligible(frag_place));
        assert!(facts.is_immutable_result(borrowed_place));
        assert!(!facts.is_fragment_eligible(borrowed_place));
    }

    #[test]
    fn overwritten_before_read_marks_full_overwrite_and_rejects_intervening_mention() {
        let mut names = TerminalIdentityTableBuilder::default();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_ty = StructuralTypeId::new(1).unwrap();
        let rec_ty = StructuralTypeId::new(2).unwrap();
        let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let lo_ident = names.intern("lo");
        let hi_ident = names.intern("hi");
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: u64_ty,
                identity: names.intern("u64"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: rec_ty,
                identity: names.intern("Pair"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: f1,
                            identity: lo_ident,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: f2,
                            identity: hi_ident,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let shape = ValueShape::integer(16, 8);
        let b1 = BlockId::new(1).unwrap();
        let src_place = PlaceId::new(1).unwrap();
        let good_dest = PlaceId::new(2).unwrap();
        let bad_dest = PlaceId::new(3).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let borrow_call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: vec![ValueShape::borrowed_reference(16, 8)],
                result: None,
            },
        )
        .unwrap();
        let borrow_call = legalized_operations::LegalizedScalarCall {
            suspension_crossing: None,
            arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
                semantic: StructuralArgument {
                    place: bad_dest,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                },
                indices: Vec::new(),
                target: target_vocabulary::TargetStructuralArgument {
                    opened_referent: None,
                    place: bad_dest,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                    root_structural_type: rec_ty,
                    structural_type: rec_ty,
                    shape,
                    source_byte_offset: 0,
                    fixed_array_length: None,
                    element_stride: None,
                    indices: Vec::new(),
                    source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: OperationId::new(4).unwrap(),
                    },
                    destination: borrow_call_plan.parameters[0].clone(),
                },
            }],
            call_plan: borrow_call_plan,
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
            result_placement: None,
            structural_result: None,
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
        };
        let src_call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: Some(shape),
            },
        )
        .unwrap();
        let src_call = legalized_operations::LegalizedScalarCall {
            suspension_crossing: None,
            arguments: Vec::new(),
            result_placement: src_call_plan.result.clone(),
            call_plan: src_call_plan,
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(3).unwrap()),
            structural_result: Some(test_result(
                src_place,
                rec_ty,
                StructuralMultiplicity::Unrestricted,
            )),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
        };
        let full_store = |op: u64, producer: u64, dest: PlaceId| {
            test_instruction(
                op,
                Kind::StoreStructuralField {
                    destination: StructuralWindowRoot::OwnedResult {
                        producer: OperationId::new(producer).unwrap(),
                        result: test_result(dest, rec_ty, StructuralMultiplicity::Unrestricted),
                    },
                    path: Vec::new(),
                    field: None,
                    value: src_place,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new(),
                },
            )
        };
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: b1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: types.into(),
                parameters: Vec::new(),
                structural_places: vec![
                    terminal_psi::StructuralPlaceDeclaration {
                        id: src_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(1).unwrap(),
                            structural_type: rec_ty,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: good_dest,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(2).unwrap(),
                            structural_type: rec_ty,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: bad_dest,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(4).unwrap(),
                            structural_type: rec_ty,
                        },
                    },
                ],
                entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
            }),
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(1, Kind::Call(src_call)),
                    test_instruction(
                        2,
                        Kind::EstablishStructuralLocal {
                            result: test_result(
                                good_dest,
                                rec_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    ),
                    full_store(3, 2, good_dest),
                    test_instruction(
                        4,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                bad_dest,
                                rec_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    ),
                    // Intervening read/borrow before the overwrite must keep zero-fill.
                    test_instruction(5, Kind::Call(borrow_call)),
                    full_store(6, 4, bad_dest),
                ],
                terminator: ret_unit(1),
            }],
        };
        let geometries = NativeGeometries::new(
            std::iter::once(function.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = function.native_layout_inputs();
        let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&source);
        // Positive: `good_dest` is overwritten by a full-extent store from a fragment-backed
        // call result with no intervening mention, so its zero-fill is dead.
        assert!(facts.is_overwritten_before_read(OperationId::new(2).unwrap(), good_dest));
        // Negative: `bad_dest` is borrowed by an intervening call before the store, so its
        // zero-fill must be preserved.
        assert!(!facts.is_overwritten_before_read(OperationId::new(4).unwrap(), bad_dest));
    }

    #[test]
    fn packed_result_gpr_pair_return_accepts_direct_chain_and_rejects_extra_use_or_hfa() {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let arr_ty = StructuralTypeId::new(2).unwrap();
        let shape = test_shape();
        let b1 = BlockId::new(1).unwrap();
        let a = PlaceId::new(1).unwrap();
        let b = PlaceId::new(2).unwrap();
        let packed = PlaceId::new(3).unwrap();
        let local = PlaceId::new(4).unwrap();
        let copied = PlaceId::new(6).unwrap();
        let op_packed = OperationId::new(1).unwrap();
        let op_local = OperationId::new(2).unwrap();
        let op_copy = OperationId::new(6).unwrap();

        let make_fn = |return_shape: ValueShape, extra_use: bool| -> LegalizedScalarFunction {
            let mut instructions = vec![
                test_instruction(
                    1,
                    Kind::PackedIntegerBinary {
                        operation:
                            semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                        left: StructuralArgument {
                            place: a,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        right: StructuralArgument {
                            place: b,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        result: test_result(packed, arr_ty, StructuralMultiplicity::Unrestricted),
                    },
                ),
                test_instruction(
                    2,
                    Kind::EstablishStructuralLocal {
                        result: test_result(local, arr_ty, StructuralMultiplicity::Unrestricted),
                        shape,
                    },
                ),
                test_instruction(
                    3,
                    Kind::StoreStructuralField {
                        destination: StructuralWindowRoot::OwnedResult {
                            producer: op_local,
                            result: test_result(
                                local,
                                arr_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                        },
                        path: Vec::new(),
                        field: None,
                        value: packed,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new(),
                    },
                ),
                test_instruction(
                    6,
                    Kind::StructuralLeafCopy {
                        result: test_result(copied, arr_ty, StructuralMultiplicity::Unrestricted),
                        source: local,
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                        byte_offset: 0,
                        shape,
                        indices: Vec::new(),
                    },
                ),
            ];
            if extra_use {
                instructions.push(test_instruction(
                    4,
                    Kind::PackedIntegerBinary {
                        operation:
                            semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                        left: StructuralArgument {
                            place: packed,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        right: StructuralArgument {
                            place: b,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        result: test_result(
                            PlaceId::new(5).unwrap(),
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                ));
            }
            let signature = CallSignature {
                parameters: Vec::new(),
                result: Some(return_shape),
            };
            let target = NativeTarget::host();
            let call_plan =
                evaluate_call_plan(CallingPolicy::native_for_target(target), &signature).unwrap();
            let mut structural_places = vec![
                terminal_psi::StructuralPlaceDeclaration {
                    id: packed,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: op_packed,
                        structural_type: arr_ty,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: local,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: op_local,
                        structural_type: arr_ty,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: copied,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: op_copy,
                        structural_type: arr_ty,
                    },
                },
            ];
            if extra_use {
                structural_places.push(terminal_psi::StructuralPlaceDeclaration {
                    id: PlaceId::new(5).unwrap(),
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(4).unwrap(),
                        structural_type: arr_ty,
                    },
                });
            }
            LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: b1,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: test_types(elem_ty, arr_ty).into(),
                    parameters: Vec::new(),
                    structural_places,
                    entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions,
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Structural {
                            source: legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                operation: op_copy,
                                result: test_result(
                                    copied,
                                    arr_ty,
                                    StructuralMultiplicity::Unrestricted,
                                ),
                            },
                        },
                        work: Vec::new(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new(),
                    }),
                }],
            }
        };

        // Positive: 16B aggregate returned in two 64-bit GPRs through a deferred local.
        let positive = make_fn(shape, false);
        let geometries = NativeGeometries::new(
            std::iter::once(positive.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = positive.native_layout_inputs();
        let src = NativeFunction::new(&positive, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&src);
        assert!(facts.packed_result_returns_in_gprs(&src, op_packed, packed, 16));

        // Negative: extra non-return borrow of `packed` requires a real stack slot.
        let extra = make_fn(shape, true);
        let geometries = NativeGeometries::new(
            std::iter::once(extra.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = extra.native_layout_inputs();
        let src = NativeFunction::new(&extra, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&src);
        assert!(!facts.packed_result_returns_in_gprs(&src, op_packed, packed, 16));

        // Negative: homogeneous float aggregate returned in FP/SIMD registers is not a GPR pair.
        let hfa = make_fn(
            ValueShape {
                byte_size: 16,
                alignment: 8,
                class: ValueClass::HomogeneousFloatAggregate { members: 2 },
            },
            false,
        );
        let geometries = NativeGeometries::new(
            std::iter::once(hfa.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = hfa.native_layout_inputs();
        let src = NativeFunction::new(&hfa, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&src);
        assert!(!facts.packed_result_returns_in_gprs(&src, op_packed, packed, 16));
    }

    #[test]
    fn packed_local_vector_only_accepts_deferred_chain_and_rejects_escape() {
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let arr_ty = StructuralTypeId::new(2).unwrap();
        let a = PlaceId::new(1).unwrap();
        let b = PlaceId::new(2).unwrap();
        let prod_tmp = PlaceId::new(3).unwrap();
        let prod_local = PlaceId::new(4).unwrap();
        let out_place = PlaceId::new(5).unwrap();
        let op_local = OperationId::new(1).unwrap();
        let op_udot = OperationId::new(2).unwrap();
        let op_add = OperationId::new(4).unwrap();
        let shape = ValueShape {
            byte_size: 16,
            alignment: 4,
            class: ValueClass::Integer,
        };
        let make_fn = |escape_to_return: bool| {
            let mut b2_insts = vec![
                test_instruction(
                    2,
                    Kind::PackedIntegerBinary {
                        operation:
                            semantic_vocabulary::PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
                        left: StructuralArgument {
                            place: a,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        right: StructuralArgument {
                            place: b,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        result: test_result(prod_tmp, arr_ty, StructuralMultiplicity::Unrestricted),
                    },
                ),
                test_instruction(
                    3,
                    Kind::StoreStructuralField {
                        destination: StructuralWindowRoot::OwnedResult {
                            producer: op_local,
                            result: test_result(
                                prod_local,
                                arr_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                        },
                        path: Vec::new(),
                        field: None,
                        value: prod_tmp,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new(),
                    },
                ),
                test_instruction(
                    4,
                    Kind::PackedIntegerBinary {
                        operation:
                            semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                        left: StructuralArgument {
                            place: a,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        right: StructuralArgument {
                            place: prod_local,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        result: test_result(
                            out_place,
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                ),
            ];
            let returned_place = if escape_to_return {
                prod_local
            } else {
                out_place
            };
            let returned_op = if escape_to_return { op_local } else { op_add };
            let signature = CallSignature {
                parameters: Vec::new(),
                result: Some(shape),
            };
            let target = NativeTarget::host();
            let call_plan =
                evaluate_call_plan(CallingPolicy::native_for_target(target), &signature).unwrap();
            LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: b1,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: test_types(elem_ty, arr_ty).into(),
                    parameters: Vec::new(),
                    structural_places: vec![
                        terminal_psi::StructuralPlaceDeclaration {
                            id: prod_tmp,
                            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                                producer: op_udot,
                                structural_type: arr_ty,
                            },
                        },
                        terminal_psi::StructuralPlaceDeclaration {
                            id: prod_local,
                            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                                producer: op_local,
                                structural_type: arr_ty,
                            },
                        },
                        terminal_psi::StructuralPlaceDeclaration {
                            id: out_place,
                            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                                producer: op_add,
                                structural_type: arr_ty,
                            },
                        },
                    ],
                    entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![
                    LegalizedScalarBlock {
                        id: b1,
                        parameters: Vec::new(),
                        structural_parameters: Arc::from([]),
                        instructions: vec![test_instruction(
                            1,
                            Kind::EstablishStructuralLocal {
                                result: test_result(
                                    prod_local,
                                    arr_ty,
                                    StructuralMultiplicity::Unrestricted,
                                ),
                                shape,
                            },
                        )],
                        terminator: LegalizedScalarTerminator::Jump {
                            successor: legalized_operations::LegalizedScalarSuccessor {
                                target: b2,
                                edge: EdgeId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_calls: Vec::new(),
                                work: Vec::new(),
                            },
                            effect: EffectLink {
                                input: 0,
                                output: 1,
                            },
                            ownership: Vec::new(),
                        },
                    },
                    LegalizedScalarBlock {
                        id: b2,
                        parameters: Vec::new(),
                        structural_parameters: Arc::from([]),
                        instructions: std::mem::take(&mut b2_insts),
                        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                            edge: EdgeId::new(1).unwrap(),
                            value: LegalizedScalarReturnValue::Structural {
                                source: legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                    operation: returned_op,
                                    result: test_result(
                                        returned_place,
                                        arr_ty,
                                        StructuralMultiplicity::Unrestricted,
                                    ),
                                },
                            },
                            work: Vec::new(),
                            effect: EffectLink {
                                input: 1,
                                output: 2,
                            },
                            ownership: Vec::new(),
                        }),
                    },
                ],
            }
        };

        let admits = |inst: &LegalizedScalarInstruction, target: PlaceId| {
            matches!(
                &inst.kind,
                Kind::PackedIntegerBinary {
                    result,
                    right,
                    ..
                } if result.place != target && right.place == target
            )
        };

        // Positive: `prod_tmp` -> deferred store into `prod_local` (established in b1) -> packed add in b2.
        let positive = make_fn(false);
        let geometries = NativeGeometries::new(
            std::iter::once(positive.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = positive.native_layout_inputs();
        let src = NativeFunction::new(&positive, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&src);
        assert!(facts.packed_result_is_local_vector_only(&src, op_udot, prod_tmp, admits));

        // Negative: `prod_local` escapes into the block terminator `Return`.
        let escaping = make_fn(true);
        let geometries = NativeGeometries::new(
            std::iter::once(escaping.native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (decl, inputs) = escaping.native_layout_inputs();
        let src = NativeFunction::new(&escaping, geometries.get(decl, inputs).unwrap());
        let facts = PlaceAliasingFacts::analyze(&src);
        assert!(!facts.packed_result_is_local_vector_only(&src, op_udot, prod_tmp, admits));
    }

    #[test]
    fn direct_indirect_return_record_accepts_direct_and_deferred_and_rejects_extra_use_or_direct_return()
     {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let big_ty = StructuralTypeId::new(2).unwrap();
        let mut names = TerminalIdentityTableBuilder::default();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let big_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: elem_ty,
                identity: names.intern("u64"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: big_ty,
                identity: names.intern("[u64; 6]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_ty,
                    length: ArrayExtent::Literal(6),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let big_shape = ValueShape::integer(48, 8);
        let b1 = BlockId::new(1).unwrap();
        let rec_place = PlaceId::new(1).unwrap();
        let local_place = PlaceId::new(2).unwrap();
        let extra_copy = PlaceId::new(3).unwrap();
        let ret_place = PlaceId::new(4).unwrap();
        let op_rec = OperationId::new(10).unwrap();
        let op_local = OperationId::new(11).unwrap();

        let analyze_case = |return_shape: ValueShape,
                            via_deferred: bool,
                            extra_use: bool,
                            cleanup_ret: bool| {
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::host()),
                &CallSignature {
                    parameters: Vec::new(),
                    result: Some(return_shape),
                },
            )
            .unwrap();
            let mut instructions = Vec::new();
            if via_deferred {
                instructions.push(test_instruction(
                    11,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            local_place,
                            big_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape: big_shape,
                    },
                ));
            }
            instructions.push(test_instruction(
                10,
                Kind::EstablishRecord {
                    result: test_result(rec_place, big_ty, StructuralMultiplicity::Unrestricted),
                    instantiated: Default::default(),
                    fields: Vec::new(),
                    shape: big_shape,
                },
            ));
            if extra_use {
                instructions.push(test_instruction(
                    12,
                    Kind::StructuralLeafCopy {
                        result: test_result(
                            extra_copy,
                            big_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        source: rec_place,
                        byte_offset: 0,
                        shape: big_shape,
                        indices: Vec::new(),
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                    },
                ));
            }
            if via_deferred {
                instructions.push(test_instruction(
                    13,
                    Kind::StoreStructuralField {
                        destination: StructuralWindowRoot::OwnedResult {
                            producer: op_local,
                            result: test_result(
                                local_place,
                                big_ty,
                                StructuralMultiplicity::Unrestricted,
                            ),
                        },
                        path: Vec::new(),
                        field: None,
                        value: rec_place,
                        byte_offset: 0,
                        shape: big_shape,
                        indices: Vec::new(),
                    },
                ));
            }
            let (ret_op, ret_target) = if via_deferred {
                (op_local, local_place)
            } else {
                (op_rec, rec_place)
            };
            let returned = LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Structural {
                    source: legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                        operation: ret_op,
                        result: test_result(
                            ret_target,
                            big_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 20,
                    output: 21,
                },
                ownership: Vec::new(),
            };
            let terminator = if cleanup_ret {
                LegalizedScalarTerminator::ReturnCleanup {
                    returned,
                    calls: Vec::new(),
                }
            } else {
                LegalizedScalarTerminator::Return(returned)
            };
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: b1,
                structural: Some(LegalizedStructuralContract {
                    result: Some(terminal_psi::StructuralResultDeclaration {
                        place: ret_place,
                        structural_type: big_ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        reference_sources: Vec::new(),
                    }),
                    structural_types: big_types.clone().into(),
                    parameters: Vec::new(),
                    structural_places: Vec::new(),
                    entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions,
                    terminator,
                }],
            };
            let geometries = NativeGeometries::new(
                std::iter::once(function.native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let (decl, inputs) = function.native_layout_inputs();
            let src = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
            PlaceAliasingFacts::analyze(&src)
        };

        // Positive: direct indirect-returned EstablishRecord.
        assert!(
            analyze_case(big_shape, false, false, false)
                .is_direct_indirect_return_record(op_rec, rec_place)
        );
        // Positive: EstablishRecord -> deferred local -> indirect Return.
        assert!(
            analyze_case(big_shape, true, false, false)
                .is_direct_indirect_return_record(op_rec, rec_place)
        );
        // Negative: extra use of the established record before Return.
        assert!(
            !analyze_case(big_shape, false, true, false)
                .is_direct_indirect_return_record(op_rec, rec_place)
        );
        // Negative: ReturnCleanup terminator.
        assert!(
            !analyze_case(big_shape, false, false, true)
                .is_direct_indirect_return_record(op_rec, rec_place)
        );
        // Negative: direct (register-returned) 16-byte result shape.
        assert!(
            !analyze_case(ValueShape::integer(16, 8), false, false, false)
                .is_direct_indirect_return_record(op_rec, rec_place)
        );
    }

    #[test]
    fn same_block_leaf_copy_accepts_read_before_mutation_and_owned_call_and_rejects_intervening_store_or_borrow_call()
     {
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let arr_ty = StructuralTypeId::new(2).unwrap();
        let shape = test_shape();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let src_place = PlaceId::new(1).unwrap();
        let copy_place = PlaceId::new(2).unwrap();
        let updated_place = PlaceId::new(3).unwrap();
        let op_copy = OperationId::new(2).unwrap();

        let make_call = |access: StructuralAccess| {
            let arg_shape = if access == StructuralAccess::Owned {
                shape
            } else {
                ValueShape::borrowed_reference(shape.byte_size, shape.alignment)
            };
            let callee_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::host()),
                &CallSignature {
                    parameters: vec![arg_shape],
                    result: None,
                },
            )
            .unwrap();
            legalized_operations::LegalizedScalarCall {
                suspension_crossing: None,
                arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
                    semantic: StructuralArgument {
                        place: copy_place,
                        access,
                        path: Vec::new(),
                    },
                    indices: Vec::new(),
                    target: target_vocabulary::TargetStructuralArgument {
                        opened_referent: None,
                        place: copy_place,
                        access,
                        path: Vec::new(),
                        root_structural_type: arr_ty,
                        structural_type: arr_ty,
                        shape,
                        source_byte_offset: 0,
                        fixed_array_length: None,
                        element_stride: None,
                        indices: Vec::new(),
                        source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                            psi_operation: op_copy,
                        },
                        destination: callee_plan.parameters[0].clone(),
                    },
                }],
                call_plan: callee_plan,
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
                result_placement: None,
                structural_result: None,
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
                descriptor_origins: Vec::new(),
                access_bindings: Vec::new(),
            }
        };

        let store_to_src = |op: u64| {
            test_instruction(
                op,
                Kind::StoreStructuralField {
                    destination: StructuralWindowRoot::OwnedResult {
                        producer: OperationId::new(1).unwrap(),
                        result: test_result(
                            src_place,
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                    path: Vec::new(),
                    field: None,
                    value: updated_place,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new(),
                },
            )
        };

        let base_prefix = || {
            vec![
                test_instruction(
                    1,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            src_place,
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                test_instruction(
                    9,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            updated_place,
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                test_instruction(
                    2,
                    Kind::StructuralLeafCopy {
                        result: test_result(
                            copy_place,
                            arr_ty,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        source: src_place,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new(),
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                    },
                ),
            ]
        };

        // Positive: copy consumed by Owned call, then src is mutated afterwards.
        let mut positive_insts = base_prefix();
        positive_insts.push(test_instruction(
            3,
            Kind::Call(make_call(StructuralAccess::Owned)),
        ));
        positive_insts.push(store_to_src(4));
        let facts = analyze_blocks(
            elem_ty,
            arr_ty,
            vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: positive_insts,
                terminator: ret_unit(1),
            }],
        );
        assert!(facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

        // Negative 1: src is mutated between the copy and its use.
        let mut intervening_insts = base_prefix();
        intervening_insts.push(store_to_src(3));
        intervening_insts.push(test_instruction(
            4,
            Kind::Call(make_call(StructuralAccess::Owned)),
        ));
        let facts = analyze_blocks(
            elem_ty,
            arr_ty,
            vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: intervening_insts,
                terminator: ret_unit(1),
            }],
        );
        assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

        // Negative 2: copy is passed by SharedBorrow to a call (callee may mutate src).
        let mut borrow_insts = base_prefix();
        borrow_insts.push(test_instruction(
            3,
            Kind::Call(make_call(StructuralAccess::SharedBorrow)),
        ));
        let facts = analyze_blocks(
            elem_ty,
            arr_ty,
            vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: borrow_insts,
                terminator: ret_unit(1),
            }],
        );
        assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

        // Negative 3: copy escapes into a successor block.
        let mut escape_insts = base_prefix();
        escape_insts.push(test_instruction(
            3,
            Kind::Call(make_call(StructuralAccess::Owned)),
        ));
        let facts = analyze_blocks(
            elem_ty,
            arr_ty,
            vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: escape_insts,
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            work: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new(),
                        },
                        effect: EffectLink {
                            input: 10,
                            output: 11,
                        },
                        ownership: Vec::new(),
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![test_instruction(
                        5,
                        Kind::Call(make_call(StructuralAccess::Owned)),
                    )],
                    terminator: ret_unit(2),
                },
            ],
        );
        assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));
    }
}
