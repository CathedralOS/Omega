// Place-use auditing and in-place rewriting for invariant structural block-parameter elimination.

use super::CfgDominance;
use super::structural::StructuralRoot;
use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};
use abstract_operations::StructuralScalarStoreDestination;
use legalized_operations::{
    LegalizedDescriptorOrigin, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarInstructionKind as Kind, LegalizedScalarReturnValue, LegalizedScalarSuccessor,
    LegalizedScalarTerminator as Terminator, LegalizedStructuralBinding,
    LegalizedStructuralCaseSource,
};
use semantic_vocabulary::{BlockId, PlaceId};
use target_vocabulary::TargetStructuralArgumentSource;
use terminal_psi::{RecordFieldValue, StructuralAccess, StructuralParameterDeclaration};

pub(super) fn audit_call_places(
    call: &LegalizedScalarCall,
    use_block_index: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    for origin in call.descriptor_origins.iter() {
        match origin {
            LegalizedDescriptorOrigin::Argument { source, .. } => {
                if resolved.contains_key(&source.place) {
                    rejected.insert(source.place);
                }
            }
            LegalizedDescriptorOrigin::Literal { place, .. } => {
                if resolved.contains_key(place) {
                    rejected.insert(*place);
                }
            }
            LegalizedDescriptorOrigin::Opaque | LegalizedDescriptorOrigin::Empty => {}
        }
    }
    if !call.access_bindings.is_empty() {
        for argument in call.arguments.iter() {
            if let LegalizedScalarArgument::Structural {
                semantic, target, ..
            } = argument
            {
                if resolved.contains_key(&semantic.place) {
                    rejected.insert(semantic.place);
                }
                if resolved.contains_key(&target.place) {
                    rejected.insert(target.place);
                }
            }
        }
    }
    for argument in call.arguments.iter() {
        let LegalizedScalarArgument::Structural {
            semantic, target, ..
        } = argument
        else {
            continue;
        };
        if resolved.contains_key(&semantic.place) || resolved.contains_key(&target.place) {
            if semantic.place != target.place {
                rejected.insert(semantic.place);
                rejected.insert(target.place);
                continue;
            }
            let place = semantic.place;
            let Some(root) = resolved.get(&place) else {
                continue;
            };
            let Some(&(_, param_block, ref param_decl)) = candidates.get(&place) else {
                rejected.insert(place);
                continue;
            };
            let ok = dominance.dominates(
                root.effective_def_block(dominance.entry_idx),
                use_block_index,
            ) && target.root_structural_type == param_decl.structural_type
                && target.source
                    == TargetStructuralArgumentSource::BlockParameter {
                        block: param_block,
                        place,
                    };
            if !ok {
                rejected.insert(place);
            }
        }
    }
}

pub(super) fn audit_foreign_call_places(
    call: &legalized_operations::LegalizedNormalizedForeignCall,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    for arg in call.structural_arguments.iter() {
        if resolved.contains_key(&arg.place) {
            rejected.insert(arg.place);
        }
    }
}

#[cfg(test)]
pub(super) fn audit_instruction_places(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    use_block_index: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    audit_kind_places(
        &instruction.kind,
        use_block_index,
        dominance,
        candidates,
        resolved,
        rejected,
    );
}

pub(super) fn audit_kind_places(
    kind: &Kind,
    use_block_index: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    let check_generic =
        |place: PlaceId, allow_owned_home: bool, rejected: &mut DenseIdSet<PlaceId>| {
            if let Some(root) = resolved.get(&place)
                && (!dominance.dominates(
                    root.effective_def_block(dominance.entry_idx),
                    use_block_index,
                ) || (!allow_owned_home && root.is_owned_home()))
            {
                rejected.insert(place);
            }
        };
    let reject_if_candidate = |place: PlaceId, rejected: &mut DenseIdSet<PlaceId>| {
        if resolved.contains_key(&place) {
            rejected.insert(place);
        }
    };

    match kind {
        Kind::Call(call) => {
            audit_call_places(
                call,
                use_block_index,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ByteSequenceWrite {
            destination: source,
            ..
        }
        | Kind::ByteSequenceSubslice { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. }
        | Kind::ElementViewWrite {
            destination: source,
            ..
        }
        | Kind::ElementViewSubslice { source, .. }
        | Kind::EstablishElementView { source, .. }
        | Kind::ElementViewFixedArray { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            check_generic(source.place, false, rejected);
        }
        Kind::StructuralScalarFieldRead { source, .. } => {
            check_generic(source.place, true, rejected);
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralLeafCopy { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            check_generic(*source, true, rejected);
        }
        Kind::StructuralScalarFieldStore {
            destination, path, ..
        }
        | Kind::WriteOnlyPrimitiveStore {
            destination, path, ..
        } => {
            let place = destination.place();
            if let Some(root) = resolved.get(&place) {
                let is_view_descriptor = candidates
                    .get(&place)
                    .is_some_and(|(_, _, decl)| decl.access == StructuralAccess::Owned);
                let dest_ok = match destination {
                    StructuralScalarStoreDestination::Parameter(_) => true,
                    StructuralScalarStoreDestination::OwnedBlockParameter { .. } => {
                        is_view_descriptor && !path.is_empty()
                    }
                    StructuralScalarStoreDestination::OwnedResult { .. } => false,
                };
                let ok = dominance.dominates(
                    root.effective_def_block(dominance.entry_idx),
                    use_block_index,
                ) && dest_ok
                    && (!is_view_descriptor || !path.is_empty())
                    && root.store_destination().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
        }
        Kind::StoreStructuralField {
            destination,
            path,
            value,
            ..
        } => {
            let place = destination.place();
            if let Some(root) = resolved.get(&place) {
                let is_view_descriptor = candidates
                    .get(&place)
                    .is_some_and(|(_, _, decl)| decl.access == StructuralAccess::Owned);
                let dest_ok = match destination {
                    StructuralScalarStoreDestination::Parameter(_) => true,
                    StructuralScalarStoreDestination::OwnedBlockParameter { .. } => {
                        is_view_descriptor && !path.is_empty()
                    }
                    StructuralScalarStoreDestination::OwnedResult { .. } => false,
                };
                let ok = dominance.dominates(
                    root.effective_def_block(dominance.entry_idx),
                    use_block_index,
                ) && dest_ok
                    && (!is_view_descriptor || !path.is_empty())
                    && root.store_destination().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
            reject_if_candidate(*value, rejected);
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            check_generic(operand.source(), false, rejected);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            check_generic(left.source(), false, rejected);
            check_generic(right.source(), false, rejected);
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            check_generic(*destination, false, rejected);
            check_generic(*source, false, rejected);
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            check_generic(destination.place, false, rejected);
            check_generic(*source, false, rejected);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            check_generic(left.place, false, rejected);
            check_generic(right.place, false, rejected);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            check_generic(first_operand.place, false, rejected);
            check_generic(second_operand.place, false, rejected);
            check_generic(third_operand.place, false, rejected);
        }
        Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
            for field in fields.iter() {
                if let RecordFieldValue::Structural(arg) = &field.value {
                    check_generic(arg.place, false, rejected);
                }
            }
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            for arg in elements.iter() {
                check_generic(arg.place, false, rejected);
            }
        }
        // Fail closed on any reference-graph, system, foreign, atomic, claim, or
        // lifecycle instruction mentioning a candidate place.
        Kind::InstallStaticInterrupt {
            arguments, calls, ..
        } => {
            for arg in arguments.iter() {
                reject_if_candidate(arg.place, rejected);
            }
            for call in calls.iter() {
                for arg in call.arguments.iter() {
                    if let LegalizedScalarArgument::Structural {
                        semantic, target, ..
                    } = arg
                    {
                        reject_if_candidate(semantic.place, rejected);
                        reject_if_candidate(target.place, rejected);
                    }
                }
            }
        }
        Kind::StaticInterrupt { token, .. } => reject_if_candidate(token.place, rejected),
        Kind::AccessLifecycle { operands, .. } => {
            for arg in operands.arguments() {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::ReleaseActivationClaim { source, .. }
        | Kind::SplitActivationClaim { source, .. }
        | Kind::EstablishAccessReference { source, .. }
        | Kind::UpgradeMutability { source, .. }
        | Kind::EstablishReference { source, .. }
        | Kind::DecomposeStructuralValue { subject: source } => {
            reject_if_candidate(source.place, rejected);
        }
        Kind::CoreResidentStore {
            value: target_operations::CoreResidentValueSource::Structural { source, .. },
            ..
        }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::PinnedField { source, .. }
                | target_operations::CoreResidentAddressSource::PlaceAddress { source, .. },
            ..
        } => {
            reject_if_candidate(source.place, rejected);
        }
        Kind::CoreResidentStore {
            value:
                target_operations::CoreResidentValueSource::Scalar { .. }
                | target_operations::CoreResidentValueSource::ZeroBytes { .. }
                | target_operations::CoreResidentValueSource::CopyBytes { .. },
            ..
        }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::ScalarAddress(_)
                | target_operations::CoreResidentAddressSource::Slice { .. },
            ..
        } => {}
        Kind::MergeActivationClaim { lower, upper, .. } => {
            reject_if_candidate(lower.place, rejected);
            reject_if_candidate(upper.place, rejected);
        }
        Kind::ObserveStorageLocation { source, .. }
        | Kind::GlobalDescriptorTable { source, .. }
        | Kind::FxState { source, .. }
        | Kind::ReleaseReference { source, .. }
        | Kind::PrimitiveLocalStore {
            destination: source,
            ..
        } => {
            reject_if_candidate(*source, rejected);
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            reject_if_candidate(gdt.place, rejected);
            reject_if_candidate(task_state.place, rejected);
            reject_if_candidate(scratch.place, rejected);
        }
        Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            reject_if_candidate(gdt.place, rejected);
            reject_if_candidate(scratch.place, rejected);
        }
        Kind::AccessorScalarAccess {
            location, transfer, ..
        } => {
            reject_if_candidate(location.place, rejected);
            if let target_vocabulary::storage::AccessorTransfer::Structural {
                replacement: Some((arg, _)),
                ..
            } = transfer
            {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::AtomicAccess { location, .. } => reject_if_candidate(location.place, rejected),
        Kind::NormalizedForeignCall(call) => {
            for arg in call.structural_arguments.iter() {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::BoundarySettlement(settlement) => {
            for arg in settlement.arguments.iter() {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::RegisterAccess { event, .. } => {
            if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = event {
                reject_if_candidate(*source, rejected);
            }
        }
        Kind::EstablishActivationClaim { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_)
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
        | Kind::WideIntegerConstant { .. }
        | Kind::Compare { .. } => {}
    }
}

pub(super) fn audit_terminator_places(
    terminator: &Terminator,
    use_block_index: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    let audit_successor = |succ: &LegalizedScalarSuccessor, rejected: &mut DenseIdSet<PlaceId>| {
        for (_, call) in succ.cleanup_calls.iter() {
            audit_call_places(
                call,
                use_block_index,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        for binding in &succ.structural_bindings {
            if !resolved.contains_key(&binding.semantic.parameter)
                && let Some(root) = resolved.get(&binding.semantic.argument.place)
                && !dominance.dominates(
                    root.effective_def_block(dominance.entry_idx),
                    use_block_index,
                )
            {
                rejected.insert(binding.semantic.argument.place);
            }
        }
    };
    match terminator {
        Terminator::Jump { successor, .. } => audit_successor(successor, rejected),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            audit_successor(when_true, rejected);
            audit_successor(when_false, rejected);
        }
        Terminator::StructuralCase { source, cases, .. } => {
            let place = source.place();
            if let Some(root) = resolved.get(&place) {
                let ok =
                    dominance.dominates(
                        root.effective_def_block(dominance.entry_idx),
                        use_block_index,
                    ) && matches!(source, LegalizedStructuralCaseSource::BlockParameter { .. })
                        && root.case_source().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
            for case in cases.iter() {
                for action in case.cleanup_actions.iter() {
                    if resolved.contains_key(&action.place()) {
                        rejected.insert(action.place());
                    }
                }
                for (_, call) in case.cleanup_calls.iter() {
                    audit_call_places(
                        call,
                        use_block_index,
                        dominance,
                        candidates,
                        resolved,
                        rejected,
                    );
                }
                for binding in case.structural_bindings.iter() {
                    if !resolved.contains_key(&binding.semantic.parameter)
                        && let Some(root) = resolved.get(&binding.semantic.argument.place)
                        && !dominance.dominates(
                            root.effective_def_block(dominance.entry_idx),
                            use_block_index,
                        )
                    {
                        rejected.insert(binding.semantic.argument.place);
                    }
                }
            }
        }
        Terminator::InvokeNoNormal { call, .. } => {
            audit_call_places(
                call,
                use_block_index,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        Terminator::EliminateEmpty { source, .. } => {
            if resolved.contains_key(source) {
                rejected.insert(*source);
            }
        }
        Terminator::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments.iter() {
                if resolved.contains_key(&argument.place) {
                    rejected.insert(argument.place);
                }
            }
        }
        Terminator::Return(returned) => {
            audit_return_places(&returned.value, resolved, rejected);
        }
        Terminator::ReturnCleanup { returned, calls } => {
            audit_return_places(&returned.value, resolved, rejected);
            for (_, call) in calls.iter() {
                audit_call_places(
                    call,
                    use_block_index,
                    dominance,
                    candidates,
                    resolved,
                    rejected,
                );
            }
        }
        Terminator::PrivilegeExit {
            restored_registers: Some(regs),
            ..
        } => {
            if resolved.contains_key(&regs.source) {
                rejected.insert(regs.source);
            }
        }
        Terminator::Crash { .. }
        | Terminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
}

fn audit_return_places(
    value: &LegalizedScalarReturnValue,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    match value {
        LegalizedScalarReturnValue::SharedDescriptor { place }
        | LegalizedScalarReturnValue::StructuralParameter { place } => {
            if resolved.contains_key(place) {
                rejected.insert(*place);
            }
        }
        LegalizedScalarReturnValue::Structural { source } => {
            if resolved.contains_key(&source.place()) {
                rejected.insert(source.place());
            }
        }
        LegalizedScalarReturnValue::Unit | LegalizedScalarReturnValue::Value { .. } => {}
    }
}

fn rewrite_place(place: &mut PlaceId, resolved: &DenseIdMap<PlaceId, StructuralRoot>) {
    if let Some(root) = resolved.get(place) {
        *place = root.place();
    }
}

pub(super) fn rewrite_store_destination(
    destination: &mut StructuralScalarStoreDestination,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let place = destination.place();
    if let Some(root) = resolved.get(&place)
        && let Some(new_dest) = root.store_destination()
    {
        *destination = new_dest;
    }
    match destination {
        StructuralScalarStoreDestination::Parameter(decl)
        | StructuralScalarStoreDestination::OwnedBlockParameter {
            parameter: decl, ..
        } => {
            if let Some(&new_pos) = renumbered_positions.get(&decl.place) {
                decl.position = new_pos;
            }
        }
        StructuralScalarStoreDestination::OwnedResult { .. } => {}
    }
}

pub(super) fn rewrite_call_places(
    call: &mut LegalizedScalarCall,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
) {
    mutate_arc_slice(&mut call.arguments, |arguments| {
        for argument in arguments {
            let LegalizedScalarArgument::Structural {
                semantic, target, ..
            } = argument
            else {
                continue;
            };
            if let Some(root) = resolved.get(&semantic.place) {
                semantic.place = root.place();
                target.place = root.place();
                target.source = root.call_source();
            }
        }
    });
}

pub(super) fn rewrite_kind_places(
    kind: &mut Kind,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    match kind {
        Kind::Call(call) => rewrite_call_places(std::sync::Arc::make_mut(call), resolved),
        Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ByteSequenceWrite {
            destination: source,
            ..
        }
        | Kind::ByteSequenceSubslice { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. }
        | Kind::ElementViewWrite {
            destination: source,
            ..
        }
        | Kind::ElementViewSubslice { source, .. }
        | Kind::EstablishElementView { source, .. }
        | Kind::ElementViewFixedArray { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::StructuralScalarFieldRead { source, .. }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            rewrite_place(&mut source.place, resolved);
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralLeafCopy { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            rewrite_place(source, resolved);
        }
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. }
        | Kind::StoreStructuralField { destination, .. } => {
            rewrite_store_destination(destination, resolved, renumbered_positions);
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            rewrite_place(&mut operand.argument_mut().place, resolved);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            rewrite_place(&mut left.argument_mut().place, resolved);
            rewrite_place(&mut right.argument_mut().place, resolved);
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            rewrite_place(destination, resolved);
            rewrite_place(source, resolved);
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            rewrite_place(&mut destination.place, resolved);
            rewrite_place(source, resolved);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            rewrite_place(&mut left.place, resolved);
            rewrite_place(&mut right.place, resolved);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            rewrite_place(&mut first_operand.place, resolved);
            rewrite_place(&mut second_operand.place, resolved);
            rewrite_place(&mut third_operand.place, resolved);
        }
        Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
            if !fields.is_empty() {
                mutate_arc_slice(fields, |fields| {
                    for field in fields {
                        if let RecordFieldValue::Structural(arg) = &mut field.value {
                            rewrite_place(&mut arg.place, resolved);
                        }
                    }
                });
            }
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            if !elements.is_empty() {
                mutate_arc_slice(elements, |elements| {
                    for arg in elements {
                        rewrite_place(&mut arg.place, resolved);
                    }
                });
            }
        }
        // Places mentioned by fail-closed instructions below were rejected during
        // `audit_instruction_places` and cannot appear in `resolved`.
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::ReleaseReference { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::NormalizedForeignCall(_)
        | Kind::BoundarySettlement(_)
        | Kind::EstablishActivationClaim { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_)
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
        | Kind::WideIntegerConstant { .. }
        | Kind::Compare { .. } => {}
    }
}

pub(super) fn rewrite_case_source(
    source: &mut LegalizedStructuralCaseSource,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let place = source.place();
    if let Some(root) = resolved.get(&place)
        && let Some(new_source) = root.case_source()
    {
        *source = new_source;
    }
    if let LegalizedStructuralCaseSource::BlockParameter { declaration, .. } = source
        && let Some(&new_pos) = renumbered_positions.get(&declaration.place)
    {
        declaration.position = new_pos;
    }
}

fn rewrite_structural_bindings(
    bindings: &mut Vec<LegalizedStructuralBinding>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
) {
    bindings.retain(|binding| !resolved.contains_key(&binding.semantic.parameter));
    for binding in bindings {
        rewrite_place(&mut binding.semantic.argument.place, resolved);
    }
}

pub(super) fn rewrite_terminator_places(
    terminator: &mut Terminator,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let rewrite_successor = |succ: &mut LegalizedScalarSuccessor| {
        if !succ.cleanup_calls.is_empty() {
            mutate_arc_slice(&mut succ.cleanup_calls, |calls| {
                for (_, call) in calls {
                    rewrite_call_places(call, resolved);
                }
            });
        }
        rewrite_structural_bindings(&mut succ.structural_bindings, resolved);
    };
    match terminator {
        Terminator::Jump { successor, .. } => rewrite_successor(successor),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            rewrite_successor(when_true);
            rewrite_successor(when_false);
        }
        Terminator::StructuralCase { source, cases, .. } => {
            rewrite_case_source(source, resolved, renumbered_positions);
            if !cases.is_empty() {
                mutate_arc_slice(cases, |cases| {
                    for case in cases {
                        mutate_arc_slice(&mut case.cleanup_calls, |cleanup_calls| {
                            for (_, call) in cleanup_calls {
                                rewrite_call_places(call, resolved);
                            }
                        });
                        if !case.structural_bindings.is_empty() {
                            let mut structural_bindings = case.structural_bindings.to_vec();
                            rewrite_structural_bindings(&mut structural_bindings, resolved);
                            case.structural_bindings = structural_bindings.into();
                        }
                    }
                });
            }
        }
        Terminator::InvokeNoNormal { call, .. } => {
            rewrite_call_places(std::sync::Arc::make_mut(call), resolved)
        }
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Structural { source } = &mut returned.value {
                rewrite_case_source(source, resolved, renumbered_positions);
            }
            if !calls.is_empty() {
                mutate_arc_slice(calls, |calls| {
                    for (_, call) in calls {
                        rewrite_call_places(call, resolved);
                    }
                });
            }
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Structural { source } = &mut returned.value {
                rewrite_case_source(source, resolved, renumbered_positions);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
}

// ============================================================================
// Part 2: Invariant Scalar Block Parameters
// ============================================================================

fn mutate_arc_slice<T: Clone>(slice: &mut std::sync::Arc<[T]>, mut update: impl FnMut(&mut [T])) {
    if let Some(unique) = std::sync::Arc::get_mut(slice) {
        update(unique);
    } else {
        let mut owned = slice.to_vec();
        update(&mut owned);
        *slice = owned.into();
    }
}
