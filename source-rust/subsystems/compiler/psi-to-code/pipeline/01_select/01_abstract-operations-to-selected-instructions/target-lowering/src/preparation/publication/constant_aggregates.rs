// Constant aggregate literal pooling, shared-borrow escape analysis,
// and constant scalar/record/array byte encoding.

use super::*;

pub(super) fn has_poolable_aggregate_candidates(operations: FunctionOperations<'_>) -> bool {
    operations.iter().any(|operation| {
        matches!(
            operation,
            Operation::EstablishScalarArray { .. }
                | Operation::EstablishRecord { .. }
                | Operation::EstablishStructuralArray { .. }
        )
    })
}

pub(super) fn scalar_constant_definitions(
    operations: FunctionOperations<'_>,
) -> Option<DenseIdMap<ValueId, &Operation>> {
    let mut definitions = DenseIdMap::new();
    for operation in operations.iter() {
        let value = match operation {
            Operation::IntegerConstant {
                observed: None,
                result,
                ..
            }
            | Operation::BooleanConstant { result, .. }
            | Operation::IeeeFloatConstant { result, .. } => *result,
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishScalarArray { .. }
            | Operation::EstablishStructuralArray { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishZeroedStructural { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::EstablishRecord { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::Call { .. }
            | Operation::IntegerConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerWiden { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::IntegerBitwiseAnd { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => continue,
        };
        if definitions.insert(value, operation).is_some() {
            return None;
        }
    }
    Some(definitions)
}

pub(super) fn analyze_shared_borrow_escapes<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    sources: &[(&AbstractFunction, FunctionOperations<'_>)],
    ranges: &[std::ops::Range<usize>],
) -> SharedBorrowEscapeFacts {
    let function_count = sources.len();
    let mut escaping_machines = DenseIdSet::new();
    if function_count == 0 {
        return SharedBorrowEscapeFacts {
            escaping_machines,
            returned_borrow_escapes: DenseIdSet::new(),
        };
    }
    let mut machine_to_index: DenseIdMap<MachineId, u32> = DenseIdMap::new();
    for (function_index, &(_, ops)) in sources.iter().enumerate() {
        machine_to_index.insert(ops.machine(), function_index as u32);
    }
    // Scan all functions to seed directly-escaping machines and extract compact
    // inter-procedural call edges (in parallel when multiple workers are available).
    let scan_function = |ops: FunctionOperations<'_>| {
        let mut directly_escapes = false;
        let mut forward: Vec<MachineId> = Vec::new();
        let mut reverse: Vec<u32> = Vec::new();
        for operation in ops.iter() {
            match operation {
                Operation::ObserveStorageLocation { .. }
                | Operation::UpgradeMutability { .. }
                | Operation::BoundaryCall { .. }
                | Operation::ExternalCompletion { .. } => {
                    directly_escapes = true;
                }
                Operation::CallStructural { callee, .. } => match callee {
                    target_vocabulary::NativeCallTarget::Machine(target) => {
                        forward.push(*target);
                        if let Some(&callee_index) = machine_to_index.get(target) {
                            reverse.push(callee_index);
                        }
                    }
                    _ => {
                        directly_escapes = true;
                    }
                },
                Operation::InvokeNoNormal { callee, .. } => {
                    if let Some(&callee_index) = machine_to_index.get(callee) {
                        reverse.push(callee_index);
                    }
                }
                Operation::EstablishActivationClaim { .. }
                | Operation::ReleaseActivationClaim { .. }
                | Operation::SplitActivationClaim { .. }
                | Operation::MergeActivationClaim { .. }
                | Operation::EstablishNativeCodeLayout { .. }
                | Operation::MachineAddress { .. }
                | Operation::ActivateTaskRegister { .. }
                | Operation::ReloadSegmentDescriptors { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::GlobalDescriptorTable { .. }
                | Operation::FxState { .. }
                | Operation::EstablishScalarArray { .. }
                | Operation::EstablishStructuralArray { .. }
                | Operation::EstablishPrimitiveLocal { .. }
                | Operation::PrimitiveLocalStore { .. }
                | Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::ByteSequenceSubslice { .. }
                | Operation::ByteSequenceRead { .. }
                | Operation::ByteSequencePredicate { .. }
                | Operation::ByteSequenceEqual { .. }
                | Operation::ByteSequenceWrite { .. }
                | Operation::StructuralByteSequenceFieldByteStore { .. }
                | Operation::ByteSequenceStore { .. }
                | Operation::StructuralByteSequenceFieldStore { .. }
                | Operation::StructuralByteViewFieldStore { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::ByteSequenceLength { .. }
                | Operation::EstablishElementView { .. }
                | Operation::ElementViewLength { .. }
                | Operation::ElementViewRead { .. }
                | Operation::ElementViewWrite { .. }
                | Operation::ElementViewSubslice { .. }
                | Operation::ElementViewFixedArray { .. }
                | Operation::WriteOnlyPrimitiveStore { .. }
                | Operation::StructuralScalarFieldStore { .. }
                | Operation::MoveStructuralField { .. }
                | Operation::MoveStructuralValue { .. }
                | Operation::DecomposeStructuralValue { .. }
                | Operation::TransformContent { .. }
                | Operation::PackedIntegerUnary { .. }
                | Operation::PackedIntegerBinary { .. }
                | Operation::PackedFloatUnary { .. }
                | Operation::PackedFloatBinary { .. }
                | Operation::PackedIntegerTernary { .. }
                | Operation::PackedFloatTernary { .. }
                | Operation::StructuralLeafCopy { .. }
                | Operation::StoreStructuralField { .. }
                | Operation::AtomicEvent { .. }
                | Operation::EstablishCase { .. }
                | Operation::EstablishByteSequenceConcatenation { .. }
                | Operation::EstablishByteSequenceLiteral { .. }
                | Operation::EstablishTrivialAffineLocal { .. }
                | Operation::EstablishZeroedStructural { .. }
                | Operation::EstablishStructuralLocal { .. }
                | Operation::EstablishRecord { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::Call { .. }
                | Operation::IntegerConstant { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::BooleanNot { .. }
                | Operation::BooleanEqual { .. }
                | Operation::IntegerEqual { .. }
                | Operation::IntegerLessThan { .. }
                | Operation::IntegerLessOrEqual { .. }
                | Operation::IntegerBitwiseNot { .. }
                | Operation::IntegerBitOp { .. }
                | Operation::IntegerWiden { .. }
                | Operation::IntegerExactCast { .. }
                | Operation::ScalarRepresentationView { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Jump { .. }
                | Operation::Conditional { .. }
                | Operation::StructuralCase { .. }
                | Operation::Return { .. }
                | Operation::ReturnUnit { .. }
                | Operation::ReturnStructural { .. }
                | Operation::EstablishAccessReference { .. }
                | Operation::BorrowAt { .. }
                | Operation::EstablishReference { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit { .. } => {}
            }
        }
        (directly_escapes, forward, reverse)
    };
    let scanned = optimization_core::function_ranges::ordered::<Workers, _, _>(
        ranges.iter().cloned(),
        |range| {
            sources[range]
                .iter()
                .map(|&(_, ops)| scan_function(ops))
                .collect::<Vec<_>>()
        },
    );
    let mut escape_worklist: Vec<MachineId> = Vec::new();
    let mut reverse_edges: Vec<(u32, MachineId)> = Vec::new();
    let mut forward_offsets: Vec<u32> = Vec::with_capacity(function_count + 1);
    let mut forward_targets: Vec<MachineId> = Vec::new();
    forward_offsets.push(0u32);
    for (&(_, ops), (directly_escapes, forward, reverse)) in
        sources.iter().zip(scanned.into_iter().flatten())
    {
        let machine = ops.machine();
        forward_targets.extend(forward);
        forward_offsets.push(forward_targets.len() as u32);
        for callee_index in reverse {
            reverse_edges.push((callee_index, machine));
        }
        if directly_escapes && escaping_machines.insert(machine) {
            escape_worklist.push(machine);
        }
    }
    assert_eq!(
        forward_offsets.len(),
        function_count + 1,
        "escape analysis omitted functions"
    );
    if escape_worklist.is_empty() {
        return SharedBorrowEscapeFacts {
            escaping_machines,
            returned_borrow_escapes: DenseIdSet::new(),
        };
    }

    // Build flat u32 CSR over reverse edges for O(V + E) backward propagation,
    // reusing `rev_counts` in place as the write cursor.
    let mut rev_counts = vec![0u32; function_count];
    for &(callee_index, _) in &reverse_edges {
        rev_counts[callee_index as usize] += 1;
    }
    let mut rev_offsets: Vec<u32> = Vec::with_capacity(function_count + 1);
    let mut running = 0u32;
    rev_offsets.push(0u32);
    for slot in &mut rev_counts {
        let count = *slot;
        *slot = running;
        running += count;
        rev_offsets.push(running);
    }
    let mut rev_callers = vec![sources[0].1.machine(); reverse_edges.len()];
    for &(callee_index, caller_machine) in &reverse_edges {
        let callee_slot = callee_index as usize;
        let slot = rev_counts[callee_slot] as usize;
        rev_callers[slot] = caller_machine;
        rev_counts[callee_slot] = (slot + 1) as u32;
    }
    while let Some(machine) = escape_worklist.pop() {
        let Some(&callee_u32) = machine_to_index.get(&machine) else {
            continue;
        };
        let callee_index = callee_u32 as usize;
        let start = rev_offsets[callee_index] as usize;
        let end = rev_offsets[callee_index + 1] as usize;
        for &caller_machine in &rev_callers[start..end] {
            if escaping_machines.insert(caller_machine) {
                escape_worklist.push(caller_machine);
            }
        }
    }

    // O(V + E) forward propagation over `CallStructural` edges.
    let mut returned_borrow_escapes = escaping_machines.clone();
    let mut forward_worklist: Vec<u32> = Vec::new();
    for (function_index, &(_, ops)) in sources.iter().enumerate() {
        if returned_borrow_escapes.contains(&ops.machine()) {
            forward_worklist.push(function_index as u32);
        }
    }
    while let Some(caller_u32) = forward_worklist.pop() {
        let caller_index = caller_u32 as usize;
        let start = forward_offsets[caller_index] as usize;
        let end = forward_offsets[caller_index + 1] as usize;
        for &target in &forward_targets[start..end] {
            if returned_borrow_escapes.insert(target)
                && let Some(&target_index) = machine_to_index.get(&target)
            {
                forward_worklist.push(target_index);
            }
        }
    }
    SharedBorrowEscapeFacts {
        escaping_machines,
        returned_borrow_escapes,
    }
}

fn is_plain_poolable_aggregate(
    plan: &AbstractOperationPlan,
    structural_type: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
    has_claims: bool,
    has_qualification_establishments: bool,
) -> bool {
    if has_claims || has_qualification_establishments {
        return false;
    }
    match multiplicity {
        terminal_psi::StructuralMultiplicity::Unrestricted => true,
        terminal_psi::StructuralMultiplicity::Affine => {
            plan.structural_type(structural_type).is_some_and(|decl| {
                decl.no_code_affine_cleanup
                    && !decl.owns_linear_claim
                    && decl.nominal_cleanup.is_none()
            })
        }
        terminal_psi::StructuralMultiplicity::Linear => false,
    }
}

fn checked_align_up_u32(offset: u32, alignment: u32) -> Option<u32> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    offset.checked_add(mask).map(|aligned| aligned & !mask)
}

pub(super) fn constant_aggregate_literals(
    plan: &AbstractOperationPlan,
    function: &AbstractFunction,
    operations: FunctionOperations<'_>,
    layouts: Option<&StructuralLayouts<'_>>,
    constants: Option<&DenseIdMap<ValueId, &Operation>>,
    escape_facts: &SharedBorrowEscapeFacts,
) -> DenseIdMap<OperationId, NativeByteLiteral> {
    let mut literals = DenseIdMap::new();
    let (Some(layouts), Some(constants)) = (layouts, constants) else {
        return literals;
    };
    let candidates: Vec<(OperationId, &Operation)> = operations
        .iter()
        .filter_map(|operation| {
            let psi_operation = operation.psi_operation()?;
            matches!(
                operation,
                Operation::EstablishScalarArray { .. }
                    | Operation::EstablishRecord { .. }
                    | Operation::EstablishStructuralArray { .. }
                    | Operation::EstablishZeroedStructural { .. }
            )
            .then_some((psi_operation, operation))
        })
        .collect();
    if candidates.is_empty() {
        return literals;
    }

    // Build a candidate dependency CSR (`producer_candidate -> waiting_candidates`)
    // so each constant aggregate candidate is evaluated at most once when all of
    // its nested structural dependencies have joined `constant_places`.
    let candidate_count = candidates.len();
    let mut producer_by_slot: DenseIdMap<PlaceId, u32> = DenseIdMap::new();
    for (candidate_index, &(_, operation)) in candidates.iter().enumerate() {
        let result_place = match operation {
            Operation::EstablishScalarArray { result, .. }
            | Operation::EstablishRecord { result, .. }
            | Operation::EstablishStructuralArray { result, .. }
            | Operation::EstablishZeroedStructural { result, .. } => result.place,
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::Call { .. }
            | Operation::IntegerConstant { .. }
            | Operation::IeeeFloatConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::BooleanConstant { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerWiden { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::IntegerBitwiseAnd { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => continue,
        };
        producer_by_slot.insert(result_place, candidate_index as u32);
    }

    let mut remaining_deps = vec![0u32; candidate_count];
    let mut dep_edges: Vec<(u32, u32)> = Vec::new();
    let mut ready_queue: VecDeque<u32> = VecDeque::new();
    let mut seen_producers: Vec<u32> = Vec::new();
    let mut seen_producer_stamp = vec![0u32; candidate_count];
    for (candidate_index, &(_, operation)) in candidates.iter().enumerate() {
        let candidate_u32 = candidate_index as u32;
        seen_producers.clear();
        let producer_stamp = candidate_u32 + 1;
        let mut resolvable = true;
        match operation {
            Operation::EstablishScalarArray { .. }
            | Operation::EstablishZeroedStructural { .. } => {}
            Operation::EstablishRecord { fields, .. } => {
                for field in fields {
                    if let terminal_psi::RecordFieldValue::Structural(arg) = &field.value {
                        if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                            resolvable = false;
                            break;
                        }
                        let Some(&producer_index) = producer_by_slot.get(&arg.place) else {
                            resolvable = false;
                            break;
                        };
                        if producer_index == candidate_u32 {
                            resolvable = false;
                            break;
                        }
                        if seen_producer_stamp[producer_index as usize] != producer_stamp {
                            seen_producer_stamp[producer_index as usize] = producer_stamp;
                            seen_producers.push(producer_index);
                        }
                    }
                }
            }
            Operation::EstablishStructuralArray { elements, .. } => {
                for arg in elements {
                    if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                        resolvable = false;
                        break;
                    }
                    let Some(&producer_index) = producer_by_slot.get(&arg.place) else {
                        resolvable = false;
                        break;
                    };
                    if producer_index == candidate_u32 {
                        resolvable = false;
                        break;
                    }
                    if seen_producer_stamp[producer_index as usize] != producer_stamp {
                        seen_producer_stamp[producer_index as usize] = producer_stamp;
                        seen_producers.push(producer_index);
                    }
                }
            }
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::Call { .. }
            | Operation::IntegerConstant { .. }
            | Operation::IeeeFloatConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::BooleanConstant { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerWiden { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::IntegerBitwiseAnd { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => {
                resolvable = false;
            }
        }
        if !resolvable {
            continue;
        }
        remaining_deps[candidate_index] = seen_producers.len() as u32;
        if seen_producers.is_empty() {
            ready_queue.push_back(candidate_u32);
        } else {
            for &producer_index in &seen_producers {
                dep_edges.push((producer_index, candidate_u32));
            }
        }
    }

    let (waiter_offsets, waiter_candidates) = build_u32_csr(candidate_count, &dep_edges);

    let mut constant_places: DenseIdMap<PlaceId, Arc<[u8]>> = DenseIdMap::new();
    let mut read_only_index: Option<ReadOnlyAliasIndex<'_>> = None;
    while let Some(candidate_u32) = ready_queue.pop_front() {
        let candidate_index = candidate_u32 as usize;
        let (psi_operation, operation) = candidates[candidate_index];
        if literals.contains_key(&psi_operation) {
            continue;
        }
        let is_zeroed_only = matches!(operation, Operation::EstablishZeroedStructural { .. });
        let encoded = match operation {
            Operation::EstablishScalarArray {
                result, elements, ..
            } => encode_constant_scalar_array(
                layouts,
                constants,
                result.is_unrestricted_plain(),
                result.place,
                result.structural_type,
                elements,
            ),
            Operation::EstablishRecord {
                result,
                fields,
                instantiated,
                ..
            } => encode_constant_record(
                plan,
                layouts,
                constants,
                &constant_places,
                is_plain_poolable_aggregate(
                    plan,
                    result.structural_type,
                    result.multiplicity,
                    !result.claims.is_empty(),
                    !result.qualification_establishments.is_empty(),
                ),
                result.place,
                result.structural_type,
                fields,
                |field_id| instantiated.get(field_id),
            ),
            Operation::EstablishStructuralArray {
                result, elements, ..
            } => encode_constant_structural_array(
                plan,
                layouts,
                &constant_places,
                is_plain_poolable_aggregate(
                    plan,
                    result.structural_type,
                    result.multiplicity,
                    !result.claims.is_empty(),
                    !result.qualification_establishments.is_empty(),
                ),
                result.place,
                result.structural_type,
                elements,
            ),
            Operation::EstablishZeroedStructural { result, .. } => {
                encode_constant_zeroed_structural(
                    layouts,
                    is_plain_poolable_aggregate(
                        plan,
                        result.structural_type,
                        result.multiplicity,
                        !result.claims.is_empty(),
                        !result.qualification_establishments.is_empty(),
                    ),
                    result.place,
                    result.structural_type,
                )
            }
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::Call { .. }
            | Operation::IntegerConstant { .. }
            | Operation::IeeeFloatConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::BooleanConstant { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerWiden { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::IntegerBitwiseAnd { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => None,
        };
        let Some((place, alignment, bytes)) = encoded else {
            continue;
        };
        let index = read_only_index.get_or_insert_with(|| {
            ReadOnlyAliasIndex::new(plan, function, operations, escape_facts)
        });
        if !index.is_read_only(psi_operation, place) {
            continue;
        }
        let bytes: Arc<[u8]> = Arc::from(bytes);
        constant_places.insert(place, Arc::clone(&bytes));
        if !is_zeroed_only {
            literals.insert(
                psi_operation,
                NativeByteLiteral {
                    operation: psi_operation,
                    place,
                    alignment,
                    bytes,
                },
            );
        }
        let w_start = waiter_offsets[candidate_index] as usize;
        let w_end = waiter_offsets[candidate_index + 1] as usize;
        for &waiter_u32 in &waiter_candidates[w_start..w_end] {
            let waiter_index = waiter_u32 as usize;
            if remaining_deps[waiter_index] > 0 {
                remaining_deps[waiter_index] -= 1;
                if remaining_deps[waiter_index] == 0 {
                    ready_queue.push_back(waiter_u32);
                }
            }
        }
    }
    literals
}

fn encode_constant_scalar_array(
    layouts: &StructuralLayouts<'_>,
    constants: &DenseIdMap<ValueId, &Operation>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    elements: &[ValueId],
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || elements.is_empty() {
        return None;
    }
    let storage = layouts.scalar_array_storage(structural_type)?;
    let shape = storage.shape();
    if !storage.matches(structural_type, shape, elements.len())
        || shape.byte_size == 0
        || !shape.alignment.is_power_of_two()
        || shape.alignment > 16
    {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    for (ordinal, value) in elements.iter().enumerate() {
        let offset = usize::try_from(storage.element_byte_offset(ordinal)?).ok()?;
        let (width, encoded) = encode_scalar_constant(constants.get(value)?, storage.element())?;
        let end = offset.checked_add(width)?;
        if end > bytes.len() {
            return None;
        }
        bytes[offset..end].copy_from_slice(&encoded[..width]);
    }
    Some((place, alignment, bytes))
}

fn encode_constant_record<'a>(
    plan: &AbstractOperationPlan,
    layouts: &StructuralLayouts<'_>,
    constants: &DenseIdMap<ValueId, &Operation>,
    constant_places: &DenseIdMap<PlaceId, Arc<[u8]>>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    fields: &[terminal_psi::RecordFieldInitializer],
    instantiated_field: impl Fn(
        semantic_vocabulary::StructuralFieldId,
    ) -> Option<&'a terminal_psi::StructuralFieldType>,
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || fields.is_empty() {
        return None;
    }
    let declaration = plan.structural_type(structural_type)?;
    let StructuralTypeShape::Record {
        fields: expected,
        storage: terminal_psi::StructuralRecordStorage::Packed,
    } = &declaration.shape
    else {
        return None;
    };
    let shape = layouts.shape(structural_type).ok()?;
    if shape.byte_size == 0 || !shape.alignment.is_power_of_two() || shape.alignment > 16 {
        return None;
    }
    let is_live_record_field = |field: &&terminal_psi::StructuralFieldDeclaration| {
        !field.relevance.is_erased()
            && !matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
    };
    let live_expected_count = expected.iter().filter(is_live_record_field).count();
    if fields.len() != live_expected_count {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    let mut offset = 0u32;
    let mut max_align = 1u16;
    for (field, expected) in fields
        .iter()
        .zip(expected.iter().filter(is_live_record_field))
    {
        if field.field != expected.id {
            return None;
        }
        let field_type = instantiated_field(expected.id).unwrap_or(&expected.field_type);
        let field_shape = layouts.field_shape(field_type, structural_type).ok()?;
        offset = checked_align_up_u32(offset, u32::from(field_shape.alignment))?;
        max_align = max_align.max(field_shape.alignment);
        let start = usize::try_from(offset).ok()?;
        let field_size = usize::try_from(field_shape.byte_size).ok()?;
        let end = start.checked_add(field_size)?;
        if end > bytes.len() {
            return None;
        }
        match (&field.value, field_type) {
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::Scalar(scalar),
            ) => {
                let closed = ClosedScalarType::try_from(*scalar).ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::RefinedScalar(refinement),
            ) => {
                let closed = ClosedScalarType::try_from(refinement.carrier()).ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::BoundedInteger(bounds),
            ) => {
                let closed = ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(
                    bounds.integer_type(),
                ))
                .ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::IeeeFloat(format),
            ) => {
                let closed = ClosedScalarType::IeeeFloat(*format);
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Structural(arg),
                terminal_psi::StructuralFieldType::Structural(_),
            ) => {
                if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                    return None;
                }
                let nested = constant_places.get(&arg.place)?;
                if nested.len() != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(nested);
            }
            _ => return None,
        }
        offset = offset.checked_add(field_shape.byte_size)?;
    }
    if checked_align_up_u32(offset, u32::from(max_align))? != shape.byte_size
        || max_align != shape.alignment
    {
        return None;
    }
    Some((place, alignment, bytes))
}

fn encode_constant_structural_array(
    plan: &AbstractOperationPlan,
    layouts: &StructuralLayouts<'_>,
    constant_places: &DenseIdMap<PlaceId, Arc<[u8]>>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    elements: &[terminal_psi::StructuralArgument],
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || elements.is_empty() {
        return None;
    }
    let declaration = plan.structural_type(structural_type)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = declaration.shape
    else {
        return None;
    };
    if u64::try_from(elements.len()).ok() != Some(length) {
        return None;
    }
    let shape = layouts.shape(structural_type).ok()?;
    let element_shape = layouts.shape(element).ok()?;
    let stride = checked_align_up_u32(element_shape.byte_size, u32::from(element_shape.alignment))?;
    if shape.byte_size == 0
        || !shape.alignment.is_power_of_two()
        || shape.alignment > 16
        || u64::from(stride).checked_mul(length) != Some(u64::from(shape.byte_size))
    {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let elem_size = usize::try_from(element_shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    for (ordinal, argument) in elements.iter().enumerate() {
        if !argument.path.is_empty() || argument.access == StructuralAccess::MutableBorrow {
            return None;
        }
        let nested = constant_places.get(&argument.place)?;
        if nested.len() != elem_size {
            return None;
        }
        let start = usize::try_from(u32::try_from(ordinal).ok()?.checked_mul(stride)?).ok()?;
        let end = start.checked_add(elem_size)?;
        if end > bytes.len() {
            return None;
        }
        bytes[start..end].copy_from_slice(nested);
    }
    Some((place, alignment, bytes))
}

fn encode_constant_zeroed_structural(
    layouts: &StructuralLayouts<'_>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain {
        return None;
    }
    let shape = layouts.shape(structural_type).ok()?;
    if shape.byte_size == 0 || !shape.alignment.is_power_of_two() || shape.alignment > 16 {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    Some((place, alignment, vec![0u8; byte_size]))
}

fn encode_scalar_constant(
    operation: &Operation,
    element: ClosedScalarType,
) -> Option<(usize, [u8; 16])> {
    let mut encoded = [0u8; 16];
    match (operation, element) {
        (
            Operation::IntegerConstant {
                observed: None,
                scalar_type,
                value,
                ..
            },
            ClosedScalarType::Integer(int),
        ) if *scalar_type == element.as_checking() && int.carrier() == IntegerCarrier::Fixed => {
            let bits = usize::from(int.bits());
            let width = bits.div_ceil(8);
            if !(1..=16).contains(&width) || bits != width * 8 {
                return None;
            }
            match *value {
                IntegerValue::Signed(signed) => {
                    let fits = if bits == 128 {
                        true
                    } else {
                        let min = -(1i128 << (bits - 1));
                        let max = (1i128 << (bits - 1)) - 1;
                        signed >= min && signed <= max
                    };
                    if !fits {
                        return None;
                    }
                    encoded = signed.to_le_bytes();
                }
                IntegerValue::Unsigned(unsigned) => {
                    let max = if bits == 128 {
                        u128::MAX
                    } else {
                        (1u128 << bits) - 1
                    };
                    if unsigned > max {
                        return None;
                    }
                    encoded = unsigned.to_le_bytes();
                }
            }
            Some((width, encoded))
        }
        (
            Operation::BooleanConstant {
                value, result_type, ..
            },
            ClosedScalarType::BooleanBits(width),
        ) if *result_type == semantic_vocabulary::ScalarType::BooleanBits(width)
            && width.bits() <= 128 =>
        {
            encoded[0] = u8::from(*value);
            Some((usize::from(width.bytes()), encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary32(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ) => {
            encoded[..4].copy_from_slice(&bits.to_le_bytes());
            Some((4, encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary64(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ) => {
            encoded[..8].copy_from_slice(&bits.to_le_bytes());
            Some((8, encoded))
        }
        _ => None,
    }
}

pub(super) fn is_shared_borrow_type(
    plan: &AbstractOperationPlan,
    structural_type: StructuralTypeId,
) -> bool {
    let Some(declaration) = plan.structural_type(structural_type) else {
        return false;
    };
    matches!(
        declaration.shape,
        StructuralTypeShape::Reference {
            access: StructuralAccess::SharedBorrow,
            ..
        } | StructuralTypeShape::ElementView {
            access: Some(StructuralAccess::SharedBorrow),
            ..
        } | StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView {
                access: None | Some(StructuralAccess::SharedBorrow),
            } | ByteSequenceCarrier::BoundedView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            },
        )
    )
}
