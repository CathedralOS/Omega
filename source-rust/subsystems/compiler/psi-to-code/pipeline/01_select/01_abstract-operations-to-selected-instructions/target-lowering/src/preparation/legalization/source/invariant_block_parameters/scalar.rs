// Loop- and state-invariant scalar block-parameter lattice analysis, auditing, and rewriting.

use super::{CfgDominance, Lattice, solve_flat_lattice_worklist};
use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};
use abstract_operations::StructuralCopyPath;
use legalized_operations::{
    InvariantScalarParameter, LegalizedRuntimeIndexOperand, LegalizedScalarArgument,
    LegalizedScalarBlock, LegalizedScalarCall, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind as Kind, LegalizedScalarReturnValue, LegalizedScalarSuccessor,
    LegalizedScalarTerminator as Terminator,
};
use operation_evidence::provenance::ValueDefinitionSite;
use semantic_vocabulary::{ClosedScalarType, ValueId};
use terminal_psi::{RecordFieldValue, StructuralPathSegment};

pub(super) fn eliminate_scalar(
    function: &mut LegalizedScalarFunction,
    dominance: &CfgDominance,
    eliminated: &mut Vec<InvariantScalarParameter>,
) {
    // Exclude any scalar block parameter bound by a StructuralCase payload.
    let mut case_payload_parameters = DenseIdSet::new();
    let mut has_case_predecessor = vec![false; function.blocks.len()];
    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        if let Terminator::StructuralCase { cases, .. } = &block.terminator {
            for case in cases.iter() {
                if let Some(target_idx) = function.block_index(case.target) {
                    has_case_predecessor[target_idx] = true;
                }
                for payload in case.payloads.iter() {
                    case_payload_parameters.insert(payload.parameter.value);
                }
            }
        }
    }

    let mut candidates: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if block_index == dominance.entry_idx
            || !dominance.reachable[block_index]
            || has_case_predecessor[block_index]
        {
            continue;
        }
        for param in &block.parameters {
            if !case_payload_parameters.contains(&param.value) {
                candidates.insert(param.value, (block_index, param.scalar_type));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }

    // Collect reachable incoming bindings for each scalar candidate.
    let mut incoming: DenseIdMap<ValueId, Option<Vec<ValueId>>> = candidates
        .keys()
        .map(|value_id| (value_id, Some(Vec::new())))
        .collect();

    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        let mut visit_edge = |succ: &LegalizedScalarSuccessor| {
            let Some(target_idx) = function.block_index(succ.target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for param in &function.blocks[target_idx].parameters {
                let Some(entry) = incoming.get_mut(&param.value) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<ValueId> = None;
                let mut valid = true;
                for binding in &succ.bindings {
                    if binding.parameter != param.value {
                        continue;
                    }
                    if found.is_some() {
                        valid = false;
                        break;
                    }
                    found = Some(binding.argument);
                }
                if valid && let Some(arg) = found {
                    list.push(arg);
                } else {
                    *entry = None;
                }
            }
        };
        match &block.terminator {
            Terminator::Jump { successor, .. } => visit_edge(successor),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit_edge(when_true);
                visit_edge(when_false);
            }
            Terminator::StructuralCase { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }

    // Pass 1: monotone lattice to find invariant external roots.
    let mut state: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, edges) in &incoming {
        let init = match edges {
            Some(list) if !list.is_empty() => Lattice::Top,
            _ => Lattice::Bottom,
        };
        state.insert(value, init);
    }

    let candidate_values: Vec<ValueId> = candidates.keys().collect();
    solve_flat_lattice_worklist(&candidate_values, &incoming, &mut state, |value, state| {
        let Some(&(_, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(_, src_ty)) = candidates.get(&source) {
                if src_ty == scalar_type {
                    state.get(&source).copied().unwrap_or(Lattice::Bottom)
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Candidate(source)
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    // Pass 2: inner loops invariant over a strictly dominating outer block parameter.
    let mut pass2: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, &st) in &state {
        if st == Lattice::Bottom
            && incoming.get(&value).is_some_and(|edges| {
                edges
                    .as_ref()
                    .is_some_and(|edge_list| !edge_list.is_empty())
            })
        {
            pass2.insert(value, Lattice::Top);
        }
    }
    let pass2_keys: Vec<ValueId> = pass2.keys().collect();
    solve_flat_lattice_worklist(&pass2_keys, &incoming, &mut pass2, |value, pass2| {
        let Some(&(block_index, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(src_block_idx, src_ty)) = candidates.get(&source) {
                if src_ty != scalar_type {
                    Lattice::Bottom
                } else if dominance.strictly_dominates(src_block_idx, block_index)
                    && state.get(&source).copied() == Some(Lattice::Bottom)
                {
                    Lattice::Candidate(source)
                } else if let Some(&p2) = pass2.get(&source) {
                    p2
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Bottom
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    let has_any_candidate_root = candidates.keys().any(|value| {
        matches!(
            state.get(&value).copied().unwrap_or(Lattice::Bottom),
            Lattice::Candidate(_)
        ) || matches!(pass2.get(&value).copied(), Some(Lattice::Candidate(_)))
    });
    if !has_any_candidate_root {
        return;
    }

    // Record defining block and ClosedScalarType of every reachable scalar value.
    let mut value_defs: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for param in &function.parameters {
        value_defs.insert(param.value, (dominance.entry_idx, param.scalar_type));
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_index] {
            continue;
        }
        for param in &block.parameters {
            value_defs.insert(param.value, (block_index, param.scalar_type));
        }
        for instruction in &block.instructions {
            if let Some(result) = &instruction.result {
                value_defs.insert(result.value, (block_index, result.scalar_type));
            }
        }
    }

    let mut resolved: DenseIdMap<ValueId, ValueId> = DenseIdMap::new();
    for (value, &(block_index, scalar_type)) in &candidates {
        let root_val = match state.get(&value).copied().unwrap_or(Lattice::Bottom) {
            Lattice::Candidate(root) => Some(root),
            Lattice::Bottom => match pass2.get(&value).copied() {
                Some(Lattice::Candidate(root)) => Some(root),
                _ => None,
            },
            Lattice::Top => None,
        };
        let Some(root_val) = root_val else {
            continue;
        };
        if root_val == value {
            continue;
        }
        let Some(&(root_block_idx, root_type)) = value_defs.get(&root_val) else {
            continue;
        };
        if root_type != scalar_type || !dominance.strictly_dominates(root_block_idx, block_index) {
            continue;
        }
        resolved.insert(value, root_val);
    }
    if resolved.is_empty() {
        return;
    }

    // Never map to a value that is itself being eliminated.
    let mut filtered_out = true;
    while filtered_out {
        filtered_out = false;
        let to_drop: Vec<ValueId> = resolved
            .iter()
            .filter(|(_, root)| resolved.contains_key(root))
            .map(|(value_id, _)| value_id)
            .collect();
        for value_id in to_drop {
            resolved.remove(&value_id);
            filtered_out = true;
        }
    }

    // Fail closed if any candidate appears in an unsupported value position or in an
    // unreachable/non-dominated block.
    let mut rejected = DenseIdSet::new();
    for (use_block_index, block) in function.blocks.iter().enumerate() {
        let check_dom = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
            if let Some(&root) = resolved.get(&value_id)
                && let Some(&(root_block_idx, _)) = value_defs.get(&root)
                && !dominance.dominates(root_block_idx, use_block_index)
            {
                rejected.insert(value_id);
            }
        };
        for instruction in &block.instructions {
            instruction.visit_scalar_operands(|value_id| check_dom(value_id, &mut rejected));
            audit_unsupported_scalar_uses(instruction, &resolved, &mut rejected);
        }
        audit_terminator_scalar_uses(
            &block.terminator,
            use_block_index,
            dominance,
            &value_defs,
            &resolved,
            &mut rejected,
        );
    }
    for value_id in rejected.iter() {
        resolved.remove(&value_id);
    }
    if resolved.is_empty() {
        return;
    }

    // Remove eliminated scalar block parameters and renumber remaining positions.
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        if block_index == dominance.entry_idx || block.parameters.is_empty() {
            continue;
        }
        if !block
            .parameters
            .iter()
            .any(|parameter| resolved.contains_key(&parameter.value))
        {
            continue;
        }
        block
            .parameters
            .retain(|parameter| !resolved.contains_key(&parameter.value));
        for (parameter_index, param) in block.parameters.iter_mut().enumerate() {
            param.definition_site = ValueDefinitionSite::BlockParameter {
                block: block.id,
                position: parameter_index as u32,
            };
        }
    }

    // Publish exactly the final substitutions used below, after rejecting
    // unsupported uses and roots that would themselves be removed.
    eliminated.extend(
        resolved
            .iter()
            .map(|(parameter, &root)| InvariantScalarParameter {
                machine: function.machine,
                parameter,
                root,
            }),
    );

    // Rewrite every scalar operand and remaining edge binding.
    for block in &mut function.blocks {
        rewrite_block_scalars(block, &resolved);
    }
}

fn audit_call_unsupported_scalars(
    call: &LegalizedScalarCall,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    for argument in call.arguments.iter() {
        if let LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
        } = argument
        {
            for seg in semantic.path.iter().chain(target.path.iter()) {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                    && resolved.contains_key(index)
                {
                    rejected.insert(*index);
                }
            }
            for runtime_index in target.indices.iter() {
                let value_id = runtime_index.operand.source_value();
                if resolved.contains_key(&value_id) {
                    rejected.insert(value_id);
                }
            }
            for runtime_index in indices.iter() {
                if resolved.contains_key(&runtime_index.operand.value) {
                    rejected.insert(runtime_index.operand.value);
                }
            }
        }
    }
}

pub(super) fn audit_unsupported_scalar_uses(
    instruction: &LegalizedScalarInstruction,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    audit_kind_unsupported_scalars(&instruction.kind, resolved, rejected);
}

fn audit_foreign_call_unsupported_scalars(
    call: &legalized_operations::LegalizedNormalizedForeignCall,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    let reject = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if resolved.contains_key(&value_id) {
            rejected.insert(value_id);
        }
    };
    for argument in call.scalar_arguments.iter() {
        reject(argument.source.source_value(), rejected);
    }
    for idxs in call.structural_indices.iter() {
        for runtime_index in idxs.iter() {
            reject(runtime_index.operand.value, rejected);
        }
    }
    for argument in call.structural_arguments.iter() {
        for seg in argument.path.iter() {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                reject(*index, rejected);
            }
        }
    }
}

fn audit_kind_unsupported_scalars(
    kind: &Kind,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    let reject = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if resolved.contains_key(&value_id) {
            rejected.insert(value_id);
        }
    };
    let reject_path = |path: &[StructuralPathSegment], rejected: &mut DenseIdSet<ValueId>| {
        for seg in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                reject(*index, rejected);
            }
        }
    };
    match kind {
        Kind::Call(call) => audit_call_unsupported_scalars(call, resolved, rejected),
        Kind::NormalizedForeignCall(call) => {
            audit_foreign_call_unsupported_scalars(call, resolved, rejected);
        }
        Kind::RegisterAccess { event, .. } => {
            for &value_id in event.inputs() {
                reject(value_id, rejected);
            }
        }
        Kind::AtomicAccess {
            location,
            indices,
            event,
            ..
        } => {
            reject_path(&location.path, rejected);
            for index in indices.iter() {
                reject(index.operand.value, rejected);
            }
            for value_id in event.operands() {
                reject(value_id, rejected);
            }
        }
        Kind::InstallStaticInterrupt {
            arguments,
            indices,
            calls,
            ..
        } => {
            for argument in arguments.iter() {
                reject_path(&argument.path, rejected);
            }
            for runtime_index in indices.iter().flat_map(|items| items.iter()) {
                reject(runtime_index.operand.value, rejected);
            }
            for call in calls.iter() {
                audit_call_unsupported_scalars(call, resolved, rejected);
                if let Some(sel) = call.target.selector() {
                    reject(sel, rejected);
                }
                for argument in call.arguments.iter() {
                    if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                        reject(source.value, rejected);
                    }
                }
            }
        }
        Kind::StaticInterrupt { token, indices, .. } => {
            reject_path(&token.path, rejected);
            for runtime_index in indices.iter() {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::AccessLifecycle {
            operands, indices, ..
        } => {
            for argument in operands.arguments() {
                reject_path(&argument.path, rejected);
            }
            for runtime_index in indices.iter() {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            indices,
            ..
        } => {
            for argument in [gdt, task_state, scratch] {
                reject_path(&argument.path, rejected);
            }
            for runtime_index in indices.iter().flat_map(|items| items.iter()) {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::ReloadSegmentDescriptors {
            gdt,
            scratch,
            indices,
            ..
        } => {
            for argument in [gdt, scratch] {
                reject_path(&argument.path, rejected);
            }
            for runtime_index in indices.iter().flat_map(|items| items.iter()) {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::AccessorScalarAccess {
            location,
            indices,
            transfer,
            ..
        } => {
            reject_path(&location.path, rejected);
            for runtime_index in indices.iter() {
                reject(runtime_index.operand.value, rejected);
            }
            if let target_vocabulary::storage::AccessorTransfer::Structural {
                replacement: Some((argument, sels)),
                ..
            } = transfer
            {
                reject_path(&argument.path, rejected);
                for runtime_index in sels {
                    reject(runtime_index.operand.value, rejected);
                }
            }
        }
        Kind::StructuralLeafCopy {
            path: StructuralCopyPath::Ordinary(segs),
            ..
        } => {
            reject_path(segs, rejected);
        }
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldStore {
            destination: source,
            ..
        }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            reject_path(&source.path, rejected);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            reject_path(&left.path, rejected);
            reject_path(&right.path, rejected);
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
            reject_path(&first_operand.path, rejected);
            reject_path(&second_operand.path, rejected);
            reject_path(&third_operand.path, rejected);
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            for argument in elements.iter() {
                reject_path(&argument.path, rejected);
            }
        }
        Kind::ReleaseActivationClaim { source, .. }
        | Kind::SplitActivationClaim { source, .. }
        | Kind::DecomposeStructuralValue { subject: source } => {
            reject_path(&source.path, rejected);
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
            reject_path(&source.path, rejected);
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
            reject_path(&lower.path, rejected);
            reject_path(&upper.path, rejected);
        }
        Kind::ReleaseReference { path, .. } => {
            reject_path(path, rejected);
        }
        Kind::BoundarySettlement(settlement) => {
            for argument in settlement.arguments.iter() {
                reject_path(&argument.path, rejected);
            }
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            reject_path(&operand.argument().path, rejected);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            reject_path(&left.argument().path, rejected);
            reject_path(&right.argument().path, rejected);
        }
        // All scalar operands and runtime-index paths in the remaining variants are
        // rewritten by `rewrite_block_scalars`, or the variant carries no scalar operands.
        Kind::EstablishActivationClaim { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishCase { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ElementViewLength { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralLeafCopy {
            path: StructuralCopyPath::Case(_),
            ..
        }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::ElementViewRead { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishElementView { .. }
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::TrappingConvert { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::ExactBinary { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_) => {}
    }
}

pub(super) fn audit_terminator_scalar_uses(
    terminator: &Terminator,
    use_block_index: usize,
    dominance: &CfgDominance,
    value_defs: &DenseIdMap<ValueId, (usize, ClosedScalarType)>,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    let check_dom = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if let Some(&root) = resolved.get(&value_id)
            && let Some(&(root_block_idx, _)) = value_defs.get(&root)
            && !dominance.dominates(root_block_idx, use_block_index)
        {
            rejected.insert(value_id);
        }
    };
    let reject = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if resolved.contains_key(&value_id) {
            rejected.insert(value_id);
        }
    };
    let audit_succ = |succ: &LegalizedScalarSuccessor, rejected: &mut DenseIdSet<ValueId>| {
        for (_, call) in succ.cleanup_calls.iter() {
            audit_call_unsupported_scalars(call, resolved, rejected);
            if let Some(sel) = call.target.selector() {
                check_dom(sel, rejected);
            }
            for argument in call.arguments.iter() {
                if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                    check_dom(source.value, rejected);
                }
            }
        }
        for binding in &succ.bindings {
            if !resolved.contains_key(&binding.parameter) {
                check_dom(binding.argument, rejected);
            }
        }
        for sb in &succ.structural_bindings {
            for seg in &sb.semantic.argument.path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
            for runtime_index in sb.indices.iter() {
                reject(runtime_index.operand.value, rejected);
            }
        }
    };
    match terminator {
        Terminator::Jump { successor, .. } => audit_succ(successor, rejected),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            check_dom(*condition, rejected);
            audit_succ(when_true, rejected);
            audit_succ(when_false, rejected);
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                check_dom(value, rejected);
            }
        }
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                check_dom(value, rejected);
            }
            for (_, call) in calls.iter() {
                audit_call_unsupported_scalars(call, resolved, rejected);
                if let Some(sel) = call.target.selector() {
                    check_dom(sel, rejected);
                }
                for argument in call.arguments.iter() {
                    if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                        check_dom(source.value, rejected);
                    }
                }
            }
        }
        Terminator::InvokeNoNormal { call, .. } => {
            audit_call_unsupported_scalars(call, resolved, rejected);
            if let Some(sel) = call.target.selector() {
                check_dom(sel, rejected);
            }
            for argument in call.arguments.iter() {
                if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                    check_dom(source.value, rejected);
                }
            }
        }
        Terminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments.iter() {
                reject(argument.source.source_value(), rejected);
            }
            for argument in structural_arguments.iter() {
                for seg in &argument.path {
                    if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                        reject(*index, rejected);
                    }
                }
            }
        }
        Terminator::EliminateEmpty { path, .. } => {
            for seg in path.iter() {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
        }
        Terminator::StructuralCase {
            path,
            indices,
            cases,
            ..
        } => {
            for seg in path.iter() {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
            for runtime_index in indices.iter() {
                reject(runtime_index.operand.value, rejected);
            }
            for case in cases.iter() {
                for (_, call) in case.cleanup_calls.iter() {
                    audit_call_unsupported_scalars(call, resolved, rejected);
                    if let Some(sel) = call.target.selector() {
                        check_dom(sel, rejected);
                    }
                    for argument in call.arguments.iter() {
                        if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                            check_dom(source.value, rejected);
                        }
                    }
                }
                for sb in case.structural_bindings.iter() {
                    for seg in &sb.semantic.argument.path {
                        if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                            reject(*index, rejected);
                        }
                    }
                    for runtime_index in sb.indices.iter() {
                        reject(runtime_index.operand.value, rejected);
                    }
                }
            }
        }
        Terminator::Crash { .. } => {}
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for operand in operands.iter() {
                reject(*operand, rejected);
            }
            if let Some(regs) = restored_registers {
                for seg in regs.path.iter() {
                    if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                        reject(*index, rejected);
                    }
                }
                for runtime_index in regs.indices.iter() {
                    reject(runtime_index.operand.value, rejected);
                }
            }
        }
    }
}

fn remap_val(value_id: &mut ValueId, map: &DenseIdMap<ValueId, ValueId>) {
    if let Some(&root) = map.get(value_id) {
        *value_id = root;
    }
}

fn remap_path_indices(path: &mut [StructuralPathSegment], map: &DenseIdMap<ValueId, ValueId>) {
    for seg in path {
        if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
            remap_val(index, map);
        }
    }
}

fn mutate_arc_slice<T: Clone>(slice: &mut std::sync::Arc<[T]>, mut update: impl FnMut(&mut [T])) {
    if slice.is_empty() {
        return;
    }
    if let Some(unique) = std::sync::Arc::get_mut(slice) {
        update(unique);
    } else {
        let mut owned = slice.to_vec();
        update(&mut owned);
        *slice = owned.into();
    }
}

fn remap_arc_path_indices(
    path: &mut std::sync::Arc<[StructuralPathSegment]>,
    map: &DenseIdMap<ValueId, ValueId>,
) {
    mutate_arc_slice(path, |path| remap_path_indices(path, map));
}

fn remap_runtime_indices(
    indices: &mut [LegalizedRuntimeIndexOperand],
    map: &DenseIdMap<ValueId, ValueId>,
) {
    for runtime_index in indices {
        remap_val(&mut runtime_index.operand.value, map);
    }
}

fn remap_arc_runtime_indices(
    indices: &mut std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    map: &DenseIdMap<ValueId, ValueId>,
) {
    mutate_arc_slice(indices, |indices| remap_runtime_indices(indices, map));
}

fn remap_call_scalars(call: &mut LegalizedScalarCall, map: &DenseIdMap<ValueId, ValueId>) {
    if let target_vocabulary::NativeCallTarget::Callable { callee, .. } = &mut call.target {
        remap_val(callee, map);
    }
    mutate_arc_slice(&mut call.arguments, |arguments| {
        for argument in arguments {
            if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                remap_val(&mut source.value, map);
            }
        }
    });
}

fn rewrite_block_scalars(block: &mut LegalizedScalarBlock, map: &DenseIdMap<ValueId, ValueId>) {
    for instr in &mut block.instructions {
        rewrite_kind_scalars(&mut instr.kind, map);
    }
    rewrite_terminator_scalars(&mut block.terminator, map);
}

fn rewrite_kind_scalars(kind: &mut Kind, map: &DenseIdMap<ValueId, ValueId>) {
    let mut map_fn = |value_id: ValueId| map.get(&value_id).copied().unwrap_or(value_id);
    match kind {
        Kind::EstablishActivationClaim { committed, .. }
        | Kind::SplitActivationClaim {
            committed_at: committed,
            ..
        } => remap_val(committed, map),
        Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            left.remap_length(&mut map_fn);
            right.remap_length(&mut map_fn);
        }
        Kind::EstablishScalarArray { elements, .. } => {
            mutate_arc_slice(elements, |elements| {
                for value_id in elements {
                    remap_val(value_id, map);
                }
            });
        }
        Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
            mutate_arc_slice(fields, |fields| {
                for field in fields {
                    match &mut field.value {
                        RecordFieldValue::Scalar { value, .. }
                        | RecordFieldValue::PendingScalar { value } => remap_val(value, map),
                        RecordFieldValue::Structural(arg) => {
                            remap_path_indices(&mut arg.path, map);
                        }
                        RecordFieldValue::Uninitialized => {}
                    }
                }
            });
        }
        Kind::HostedWriteByteI32 { source, .. } | Kind::AlphaConsoleWriteByte { source, .. } => {
            remap_val(source, map)
        }
        Kind::AlphaConsoleReadByte { .. } => {}
        Kind::StructuralScalarFieldStore {
            path,
            value,
            indices,
            ..
        }
        | Kind::WriteOnlyPrimitiveStore {
            path,
            value,
            indices,
            ..
        } => {
            remap_arc_path_indices(path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(&mut value.value, map);
        }
        Kind::EstablishPrimitiveLocal { value, .. } | Kind::PrimitiveLocalStore { value, .. } => {
            remap_val(&mut value.value, map)
        }
        Kind::ByteSequenceLength {
            source, indices, ..
        }
        | Kind::ElementViewLength {
            source, indices, ..
        }
        | Kind::StructuralByteSequenceFieldLength {
            source, indices, ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination: source,
            indices,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
        }
        Kind::GlobalDescriptorTable { path, indices, .. }
        | Kind::FxState { path, indices, .. }
        | Kind::ObserveStorageLocation { path, indices, .. }
        | Kind::PrimitiveScalarRead { path, indices, .. }
        | Kind::StructuralCaseMembership { path, indices, .. }
        | Kind::StoreStructuralField { path, indices, .. } => {
            remap_arc_path_indices(path, map);
            remap_arc_runtime_indices(indices, map);
        }
        Kind::StructuralLeafCopy { indices, .. } => remap_arc_runtime_indices(indices, map),
        Kind::ByteSequencePredicate { operand, .. } => operand.remap_length(&mut map_fn),
        Kind::ByteSequenceEqual { left, right } => {
            left.remap_length(&mut map_fn);
            right.remap_length(&mut map_fn);
        }
        Kind::ByteSequenceSubslice {
            source,
            indices,
            start,
            end,
            length,
            ..
        }
        | Kind::ElementViewSubslice {
            source,
            indices,
            start,
            end,
            length,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(start, map);
            remap_val(end, map);
            remap_val(length, map);
        }
        Kind::ByteSequenceStore { length, .. }
        | Kind::StructuralByteSequenceFieldStore { length, .. } => remap_val(length, map),
        Kind::ByteSequenceWrite {
            destination,
            indices,
            index,
            value,
            length,
            ..
        } => {
            remap_path_indices(&mut destination.path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(index, map);
            remap_val(value, map);
            remap_val(length, map);
        }
        Kind::StructuralByteSequenceFieldByteStore {
            index,
            value,
            length,
            ..
        } => {
            remap_val(index, map);
            remap_val(value, map);
            remap_val(length, map);
        }
        Kind::ElementViewWrite {
            path,
            destination,
            indices,
            index,
            value,
            length,
            ..
        } => {
            remap_arc_path_indices(path, map);
            remap_path_indices(&mut destination.path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(index, map);
            remap_val(value, map);
            remap_val(length, map);
        }
        Kind::ByteSequenceRead {
            source,
            indices,
            index,
            length,
            ..
        }
        | Kind::StructuralByteSequenceFieldRead {
            source,
            indices,
            index,
            length,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(index, map);
            remap_val(length, map);
        }
        Kind::ElementViewRead {
            source,
            path,
            indices,
            index,
            length,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_path_indices(path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(index, map);
            remap_val(length, map);
        }
        Kind::BorrowAt {
            address,
            element_count,
            ..
        } => {
            remap_val(address, map);
            if let Some(count) = element_count {
                remap_val(count, map);
            }
        }
        Kind::EstablishAccessReference {
            source, indices, ..
        }
        | Kind::UpgradeMutability {
            source, indices, ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
        }
        Kind::ElementViewFixedArray {
            source,
            indices,
            length,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
            remap_val(length, map);
        }
        Kind::EstablishReference {
            source,
            indices,
            storage,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
            if let Some(storage) = storage {
                remap_val(&mut storage.byte_offset, map);
                if let Some((end, _)) = &mut storage.window_end {
                    remap_val(end, map);
                }
            }
        }
        Kind::EstablishElementView {
            source,
            indices,
            region,
            ..
        } => {
            remap_path_indices(&mut source.path, map);
            remap_arc_runtime_indices(indices, map);
            match region {
                terminal_psi::ElementViewRegion::WholeCollection => {}
                terminal_psi::ElementViewRegion::WholeRepresentation { source_length, .. } => {
                    remap_val(source_length, map)
                }
                terminal_psi::ElementViewRegion::RepresentationBytes { start, end, .. } => {
                    remap_val(start, map);
                    remap_val(end, map);
                }
            }
        }
        Kind::AccessorScalarAccess { transfer, .. } => {
            if let target_vocabulary::storage::AccessorTransfer::Scalar {
                replacement: Some(value),
            } = transfer
            {
                remap_val(value, map);
            }
        }
        Kind::ActivateTaskRegister { selector, .. }
        | Kind::ReloadSegmentDescriptors { selector, .. } => remap_val(selector, map),
        Kind::BooleanNot { operand }
        | Kind::IntegerWiden { operand, .. }
        | Kind::BitwiseNot { operand }
        | Kind::BitOp { operand, .. }
        | Kind::IntegerExactCast { operand, .. }
        | Kind::ScalarRepresentationView { operand, .. }
        | Kind::TrappingConvert { operand, .. } => remap_val(operand, map),
        Kind::Call(call) => remap_call_scalars(std::sync::Arc::make_mut(call), map),
        Kind::SaturatingBinary { left, right, .. }
        | Kind::TrappingBinary { left, right, .. }
        | Kind::ExactBinary { left, right, .. }
        | Kind::WrappingRemainder { left, right, .. }
        | Kind::WrappingDivide { left, right, .. }
        | Kind::WrappingAdd { left, right }
        | Kind::WrappingSubtract { left, right }
        | Kind::WrappingMultiply { left, right }
        | Kind::WrappingShiftLeft {
            value: left,
            count: right,
        }
        | Kind::WrappingShiftRight {
            value: left,
            count: right,
        }
        | Kind::ExactShiftLeft {
            value: left,
            count: right,
            ..
        }
        | Kind::ExactShiftRight {
            value: left,
            count: right,
            ..
        }
        | Kind::BitwiseAnd { left, right }
        | Kind::BitwiseOr { left, right }
        | Kind::BitwiseXor { left, right }
        | Kind::Compare { left, right, .. }
        | Kind::IeeeFloatCompare { left, right, .. } => {
            remap_val(left, map);
            remap_val(right, map);
        }
        Kind::IeeeFloatClassify { argument, .. } => remap_val(argument, map),
        Kind::NearestIeeeFloatArithmetic { arguments, .. } => {
            mutate_arc_slice(arguments, |arguments| {
                for arg in arguments {
                    remap_val(arg, map);
                }
            });
        }
        Kind::FloatResultPolicy { policy, .. } => policy.map_operands(&mut map_fn),
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::AtomicAccess { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::ReleaseReference { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_)
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_) => {}
        Kind::CoreResidentStore { address, value, .. } => {
            remap_val(address, map);
            match value {
                target_operations::CoreResidentValueSource::Scalar { value, .. } => {
                    remap_val(value, map);
                }
                target_operations::CoreResidentValueSource::ZeroBytes { byte_length } => {
                    remap_val(byte_length, map);
                }
                target_operations::CoreResidentValueSource::CopyBytes {
                    source_address,
                    byte_length,
                } => {
                    remap_val(source_address, map);
                    remap_val(byte_length, map);
                }
                target_operations::CoreResidentValueSource::Structural { .. } => {}
            }
        }
        Kind::CoreResidentLoad { address, .. } => {
            remap_val(address, map);
        }
        Kind::CoreResidentProject { address_source, .. } => match address_source {
            target_operations::CoreResidentAddressSource::ScalarAddress(address) => {
                remap_val(address, map);
            }
            target_operations::CoreResidentAddressSource::Slice { base, count } => {
                remap_val(base, map);
                remap_val(count, map);
            }
            target_operations::CoreResidentAddressSource::PinnedField { .. }
            | target_operations::CoreResidentAddressSource::PlaceAddress { .. } => {}
        },
    }
}

fn rewrite_terminator_scalars(terminator: &mut Terminator, map: &DenseIdMap<ValueId, ValueId>) {
    let rewrite_succ = |succ: &mut LegalizedScalarSuccessor| {
        mutate_arc_slice(&mut succ.cleanup_calls, |calls| {
            for (_, call) in calls {
                remap_call_scalars(call, map);
            }
        });
        succ.bindings
            .retain(|binding| !map.contains_key(&binding.parameter));
        for binding in &mut succ.bindings {
            remap_val(&mut binding.argument, map);
        }
    };
    match terminator {
        Terminator::Jump { successor, .. } => rewrite_succ(successor),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            remap_val(condition, map);
            rewrite_succ(when_true);
            rewrite_succ(when_false);
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Value { value, .. } = &mut returned.value {
                remap_val(value, map);
            }
        }
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = &mut returned.value {
                remap_val(value, map);
            }
            mutate_arc_slice(calls, |calls| {
                for (_, call) in calls {
                    remap_call_scalars(call, map);
                }
            });
        }
        Terminator::InvokeNoNormal { call, .. } => {
            remap_call_scalars(std::sync::Arc::make_mut(call), map)
        }
        Terminator::StructuralCase { cases, .. } => {
            mutate_arc_slice(cases, |cases| {
                for case in cases {
                    mutate_arc_slice(&mut case.cleanup_calls, |cleanup_calls| {
                        for (_, call) in cleanup_calls {
                            remap_call_scalars(call, map);
                        }
                    });
                }
            });
        }
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            mutate_arc_slice(operands, |operands| {
                for operand in operands {
                    remap_val(operand, map);
                }
            });
            if let Some(regs) = restored_registers {
                remap_arc_path_indices(&mut regs.path, map);
                remap_arc_runtime_indices(&mut regs.indices, map);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. } => {}
    }
}

pub(super) fn eliminate_scalar_on_slab(
    slab: &mut legalized_operations::LegalizedSlab,
    function: &mut LegalizedScalarFunction,
    dominance: &CfgDominance,
    eliminated: &mut Vec<InvariantScalarParameter>,
) {
    let mut case_payload_parameters = DenseIdSet::new();
    let mut has_case_predecessor = vec![false; function.blocks.len()];
    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        if let Terminator::StructuralCase { cases, .. } = &block.terminator {
            for case in cases.iter() {
                if let Some(target_idx) = function.block_index(case.target) {
                    has_case_predecessor[target_idx] = true;
                }
                for payload in case.payloads.iter() {
                    case_payload_parameters.insert(payload.parameter.value);
                }
            }
        }
    }

    let mut candidates: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if block_index == dominance.entry_idx
            || !dominance.reachable[block_index]
            || has_case_predecessor[block_index]
        {
            continue;
        }
        for param in &block.parameters {
            if !case_payload_parameters.contains(&param.value) {
                candidates.insert(param.value, (block_index, param.scalar_type));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }

    let mut incoming: DenseIdMap<ValueId, Option<Vec<ValueId>>> = candidates
        .keys()
        .map(|value_id| (value_id, Some(Vec::new())))
        .collect();

    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        let mut visit_edge = |succ: &LegalizedScalarSuccessor| {
            let Some(target_idx) = function.block_index(succ.target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for param in &function.blocks[target_idx].parameters {
                let Some(entry) = incoming.get_mut(&param.value) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<ValueId> = None;
                let mut valid = true;
                for binding in &succ.bindings {
                    if binding.parameter != param.value {
                        continue;
                    }
                    if found.is_some() {
                        valid = false;
                        break;
                    }
                    found = Some(binding.argument);
                }
                if valid && let Some(arg) = found {
                    list.push(arg);
                } else {
                    *entry = None;
                }
            }
        };
        match &block.terminator {
            Terminator::Jump { successor, .. } => visit_edge(successor),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit_edge(when_true);
                visit_edge(when_false);
            }
            Terminator::StructuralCase { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }

    let mut state: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, edges) in &incoming {
        let init = match edges {
            Some(list) if !list.is_empty() => Lattice::Top,
            _ => Lattice::Bottom,
        };
        state.insert(value, init);
    }

    let candidate_values: Vec<ValueId> = candidates.keys().collect();
    solve_flat_lattice_worklist(&candidate_values, &incoming, &mut state, |value, state| {
        let Some(&(_, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(_, src_ty)) = candidates.get(&source) {
                if src_ty == scalar_type {
                    state.get(&source).copied().unwrap_or(Lattice::Bottom)
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Candidate(source)
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    let mut pass2: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, &st) in &state {
        if st == Lattice::Bottom
            && incoming.get(&value).is_some_and(|edges| {
                edges
                    .as_ref()
                    .is_some_and(|edge_list| !edge_list.is_empty())
            })
        {
            pass2.insert(value, Lattice::Top);
        }
    }
    let pass2_keys: Vec<ValueId> = pass2.keys().collect();
    solve_flat_lattice_worklist(&pass2_keys, &incoming, &mut pass2, |value, pass2| {
        let Some(&(block_index, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(src_block_idx, src_ty)) = candidates.get(&source) {
                if src_ty != scalar_type {
                    Lattice::Bottom
                } else if dominance.strictly_dominates(src_block_idx, block_index)
                    && state.get(&source).copied() == Some(Lattice::Bottom)
                {
                    Lattice::Candidate(source)
                } else if let Some(&p2) = pass2.get(&source) {
                    p2
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Bottom
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    let has_any_candidate_root = candidates.keys().any(|value| {
        matches!(
            state.get(&value).copied().unwrap_or(Lattice::Bottom),
            Lattice::Candidate(_)
        ) || matches!(pass2.get(&value).copied(), Some(Lattice::Candidate(_)))
    });
    if !has_any_candidate_root {
        return;
    }

    let mut value_defs: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for param in &function.parameters {
        value_defs.insert(param.value, (dominance.entry_idx, param.scalar_type));
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_index] {
            continue;
        }
        for param in &block.parameters {
            value_defs.insert(param.value, (block_index, param.scalar_type));
        }
        for op_index in slab.block_op_range(block_index) {
            if let Some(result) = slab.op_meta(&slab.ops[op_index]).definition_site {
                value_defs.insert(result.value, (block_index, result.scalar_type));
            }
        }
    }

    let mut resolved: DenseIdMap<ValueId, ValueId> = DenseIdMap::new();
    for (value, &(block_index, scalar_type)) in &candidates {
        let root_val = match state.get(&value).copied().unwrap_or(Lattice::Bottom) {
            Lattice::Candidate(root) => Some(root),
            Lattice::Bottom => match pass2.get(&value).copied() {
                Some(Lattice::Candidate(root)) => Some(root),
                _ => None,
            },
            Lattice::Top => None,
        };
        let Some(root_val) = root_val else {
            continue;
        };
        if root_val == value {
            continue;
        }
        let Some(&(root_block_idx, root_type)) = value_defs.get(&root_val) else {
            continue;
        };
        if root_type != scalar_type || !dominance.strictly_dominates(root_block_idx, block_index) {
            continue;
        }
        resolved.insert(value, root_val);
    }
    if resolved.is_empty() {
        return;
    }

    let mut filtered_out = true;
    while filtered_out {
        filtered_out = false;
        let to_drop: Vec<ValueId> = resolved
            .iter()
            .filter(|(_, root)| resolved.contains_key(root))
            .map(|(value_id, _)| value_id)
            .collect();
        for value_id in to_drop {
            resolved.remove(&value_id);
            filtered_out = true;
        }
    }

    let mut rejected = DenseIdSet::new();
    for (use_block_index, block) in function.blocks.iter().enumerate() {
        let check_dom = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
            if let Some(&root) = resolved.get(&value_id)
                && let Some(&(root_block_idx, _)) = value_defs.get(&root)
                && !dominance.dominates(root_block_idx, use_block_index)
            {
                rejected.insert(value_id);
            }
        };
        for op_index in slab.block_op_range(use_block_index) {
            for &value_id in slab.op_args(&slab.ops[op_index]) {
                check_dom(value_id, &mut rejected);
            }
        }
        audit_terminator_scalar_uses(
            &block.terminator,
            use_block_index,
            dominance,
            &value_defs,
            &resolved,
            &mut rejected,
        );
    }
    for call in &slab.cold_calls {
        audit_call_unsupported_scalars(call, &resolved, &mut rejected);
    }
    for call in &slab.cold_foreign_calls {
        audit_foreign_call_unsupported_scalars(call, &resolved, &mut rejected);
    }
    for kind in &slab.cold_structural {
        audit_kind_unsupported_scalars(kind, &resolved, &mut rejected);
    }
    for value_id in rejected.iter() {
        resolved.remove(&value_id);
    }
    if resolved.is_empty() {
        return;
    }

    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        if block_index == dominance.entry_idx || block.parameters.is_empty() {
            continue;
        }
        if !block
            .parameters
            .iter()
            .any(|parameter| resolved.contains_key(&parameter.value))
        {
            continue;
        }
        block
            .parameters
            .retain(|parameter| !resolved.contains_key(&parameter.value));
        for (parameter_index, param) in block.parameters.iter_mut().enumerate() {
            param.definition_site = ValueDefinitionSite::BlockParameter {
                block: block.id,
                position: parameter_index as u32,
            };
        }
    }

    eliminated.extend(
        resolved
            .iter()
            .map(|(parameter, &root)| InvariantScalarParameter {
                machine: function.machine,
                parameter,
                root,
            }),
    );

    // Rewrite flat scalar operand pool and cold call/structural payloads in place.
    for value_id in &mut slab.args {
        remap_val(value_id, &resolved);
    }
    for call in &mut slab.cold_calls {
        remap_call_scalars(std::sync::Arc::make_mut(call), &resolved);
    }
    for kind in &mut slab.cold_structural {
        rewrite_kind_scalars(kind, &resolved);
    }
    for block in &mut function.blocks {
        rewrite_terminator_scalars(&mut block.terminator, &resolved);
    }
}
