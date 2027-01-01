// Per-function CSR alias index (`ReadOnlyAliasIndex`) for O(|aliases| + |incident ops|)
// read-only constant aggregate verification.

use super::*;

impl<'a> ReadOnlyAliasIndex<'a> {
    pub(super) fn new(
        plan: &'a AbstractOperationPlan,
        function: &'a AbstractFunction,
        ops: FunctionOperations<'a>,
        escape_facts: &'a SharedBorrowEscapeFacts,
    ) -> Self {
        let mut operations_vec: Vec<&'a Operation> =
            Vec::with_capacity(ops.operation_count().unwrap_or(0));
        ops.for_each_op(|operation| operations_vec.push(operation));
        let operations: Box<[&'a Operation]> = operations_vec.into_boxed_slice();
        let mut slot_by_id: arena::DirectProbeTable<FastId, u32> = arena::DirectProbeTable::new();
        let mut last_touched_op: Vec<u32> = Vec::new();
        let mut touch_pairs: Vec<(u32, u32)> = Vec::new();
        let mut alias_edges: Vec<(u32, u32)> = Vec::new();

        let intern_and_touch = |slot_by_id: &mut arena::DirectProbeTable<FastId, u32>,
                                last_touched_op: &mut Vec<u32>,
                                touch_pairs: &mut Vec<(u32, u32)>,
                                id: PlaceId,
                                op_index: u32|
         -> u32 {
            let slot = if let Some(existing) = slot_by_id.get(FastId(id.get())) {
                existing
            } else {
                let next_slot = last_touched_op.len() as u32;
                slot_by_id.insert(FastId(id.get()), next_slot);
                last_touched_op.push(u32::MAX);
                next_slot
            };
            if last_touched_op[slot as usize] != op_index {
                last_touched_op[slot as usize] = op_index;
                touch_pairs.push((slot, op_index));
            }
            slot
        };

        let touch_cleanup = |slot_by_id: &mut arena::DirectProbeTable<FastId, u32>,
                             last_touched_op: &mut Vec<u32>,
                             touch_pairs: &mut Vec<(u32, u32)>,
                             actions: &[CleanupAction],
                             op_index: u32| {
            for action in actions {
                match action {
                    CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => {}
                    CleanupAction::DiscardResidual(discard) => {
                        intern_and_touch(
                            slot_by_id,
                            last_touched_op,
                            touch_pairs,
                            discard.place,
                            op_index,
                        );
                    }
                    CleanupAction::InvokeOwned(cleanup) => {
                        intern_and_touch(
                            slot_by_id,
                            last_touched_op,
                            touch_pairs,
                            cleanup.subject.place,
                            op_index,
                        );
                    }
                }
            }
        };

        let record_binding = |slot_by_id: &mut arena::DirectProbeTable<FastId, u32>,
                              last_touched_op: &mut Vec<u32>,
                              touch_pairs: &mut Vec<(u32, u32)>,
                              alias_edges: &mut Vec<(u32, u32)>,
                              binding: &abstract_operations::AbstractStructuralBinding,
                              op_index: u32| {
            let argument_slot = intern_and_touch(
                slot_by_id,
                last_touched_op,
                touch_pairs,
                binding.argument.place,
                op_index,
            );
            let parameter_slot = intern_and_touch(
                slot_by_id,
                last_touched_op,
                touch_pairs,
                binding.parameter,
                op_index,
            );
            if binding.argument.access == StructuralAccess::SharedBorrow
                && let Some(param) = function.arrival_parameter(binding.parameter)
                && param.access == StructuralAccess::SharedBorrow
                && is_shared_borrow_type(plan, param.structural_type)
            {
                alias_edges.push((argument_slot, parameter_slot));
            }
        };

        for (op_index_usize, &operation) in operations.iter().enumerate() {
            let op_index = op_index_usize as u32;
            match operation {
                Operation::EstablishScalarArray { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::StructuralCase { .. }
                | Operation::WideIntegerConstant { .. } => {}
                Operation::ObserveStorageLocation { source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                }
                Operation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::ByteSequenceRead { source, .. }
                | Operation::ByteSequenceLength { source, .. }
                | Operation::ElementViewRead { source, .. }
                | Operation::ElementViewLength { source, .. }
                | Operation::PackedIntegerUnary { source, .. }
                | Operation::PackedFloatUnary { source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::ByteSequencePredicate { operand, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        operand.argument().place,
                        op_index,
                    );
                }
                Operation::ByteSequenceEqual { left, right, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.argument().place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.argument().place,
                        op_index,
                    );
                }
                Operation::PackedIntegerBinary { left, right, .. }
                | Operation::PackedFloatBinary { left, right, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.place,
                        op_index,
                    );
                }
                Operation::PackedIntegerTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                }
                | Operation::PackedFloatTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                } => {
                    for arg in [first_operand, second_operand, third_operand] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::EstablishReference { result, source, .. }
                | Operation::ByteSequenceSubslice { result, source, .. }
                | Operation::ElementViewSubslice { result, source, .. }
                | Operation::ElementViewFixedArray { result, source, .. } => {
                    let source_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    let res_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    if source.access == StructuralAccess::SharedBorrow
                        && is_shared_borrow_type(plan, result.structural_type)
                    {
                        alias_edges.push((source_slot, res_slot));
                    }
                }
                Operation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    let source_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    let res_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                    if source.access == StructuralAccess::SharedBorrow
                        && is_shared_borrow_type(plan, result.structural_type)
                    {
                        alias_edges.push((source_slot, res_slot));
                    }
                }
                Operation::StructuralLeafCopy { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::CallStructural {
                    structural_arguments,
                    result,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractStructuralCallResult::Structural {
                        result,
                        ..
                    } = result
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            result.place,
                            op_index,
                        );
                    }
                }
                Operation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            result.place,
                            op_index,
                        );
                    }
                }
                Operation::InvokeNoNormal {
                    structural_arguments,
                    ..
                }
                | Operation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                    for binding in structural_bindings {
                        record_binding(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            &mut alias_edges,
                            binding,
                            op_index,
                        );
                    }
                }
                Operation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        touch_cleanup(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            &successor.cleanup_actions,
                            op_index,
                        );
                        for binding in &successor.structural_bindings {
                            record_binding(
                                &mut slot_by_id,
                                &mut last_touched_op,
                                &mut touch_pairs,
                                &mut alias_edges,
                                binding,
                                op_index,
                            );
                        }
                    }
                }
                Operation::Return {
                    cleanup_actions, ..
                }
                | Operation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                }
                Operation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                    for (_, local_place, _) in trivial_affine_locals {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            local_place.id,
                            op_index,
                        );
                    }
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                }
                Operation::EstablishActivationClaim { result, .. }
                | Operation::EstablishNativeCodeLayout { result, .. }
                | Operation::EstablishPrimitiveLocal { result, .. }
                | Operation::EstablishZeroedStructural { result, .. }
                | Operation::EstablishStructuralLocal { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    for arg in elements {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::EstablishByteSequenceConcatenation {
                    result,
                    left,
                    right,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.source(),
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.source(),
                        op_index,
                    );
                }
                Operation::EstablishByteSequenceLiteral { place, .. }
                | Operation::EstablishTrivialAffineLocal { place, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        place.id,
                        op_index,
                    );
                }
                Operation::EstablishRecord { result, fields, .. }
                | Operation::EstablishCase { result, fields, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    for field in fields {
                        if let terminal_psi::RecordFieldValue::Structural(arg) = &field.value {
                            intern_and_touch(
                                &mut slot_by_id,
                                &mut last_touched_op,
                                &mut touch_pairs,
                                arg.place,
                                op_index,
                            );
                        }
                    }
                }
                Operation::ReleaseActivationClaim { source, .. }
                | Operation::GlobalDescriptorTable { source, .. }
                | Operation::FxState { source, .. }
                | Operation::PrivilegeExit {
                    restored_registers: Some(source),
                    ..
                }
                | Operation::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | Operation::ElementViewWrite {
                    destination: source,
                    ..
                }
                | Operation::DecomposeStructuralValue {
                    subject: source, ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::SplitActivationClaim { result, source, .. }
                | Operation::MoveStructuralValue { result, source, .. }
                | Operation::EstablishAccessReference { result, source, .. }
                | Operation::UpgradeMutability { result, source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    for place in [result.place, lower.place, upper.place] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                }
                Operation::BorrowAt { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    for place in [gdt.place, task_state.place, scratch.place] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                }
                Operation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        gdt.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        scratch.place,
                        op_index,
                    );
                }
                Operation::PrimitiveLocalStore { destination, .. }
                | Operation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                }
                Operation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                }
                Operation::WriteOnlyPrimitiveStore { destination, .. }
                | Operation::StructuralScalarFieldStore { destination, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        destination.place(),
                        op_index,
                    );
                }
                Operation::MoveStructuralField { result, source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place(),
                        op_index,
                    );
                }
                Operation::StoreStructuralField {
                    disposition,
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    let destination_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        destination.place(),
                        op_index,
                    );
                    let val_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        value.place,
                        op_index,
                    );
                    if matches!(
                        disposition,
                        terminal_psi::StructuralStoreDisposition::Vacant
                    ) && field.is_none()
                        && path.is_empty()
                        && value.path.is_empty()
                        && value.access == StructuralAccess::Owned
                    {
                        alias_edges.push((val_slot, destination_slot));
                    }
                }
                Operation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    for parent in parents {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            parent.place,
                            op_index,
                        );
                    }
                }
                Operation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place() {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            outcome.place,
                            op_index,
                        );
                    }
                }
                Operation::MachineAddress { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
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
                | Operation::ScalarSelect { .. }
                | Operation::ScalarClassify { .. }
                | Operation::ScalarDeclassify { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }

        let slot_count = last_touched_op.len();
        let (slot_op_offsets, slot_op_indices) = build_u32_csr(slot_count, &touch_pairs);
        let (alias_edge_offsets, alias_edge_targets) = build_u32_csr(slot_count, &alias_edges);
        let op_count = operations.len();
        Self {
            plan,
            function,
            escape_facts,
            operations,
            slot_by_id,
            slot_op_offsets,
            slot_op_indices,
            alias_edge_offsets,
            alias_edge_targets,
            query_generation: 0,
            slot_alias_gen: vec![0; slot_count].into_boxed_slice(),
            op_touched_gen: vec![0; op_count].into_boxed_slice(),
            bfs_queue: VecDeque::new(),
            touched_ops: Vec::new(),
        }
    }

    pub(super) fn is_read_only(
        &mut self,
        owner_operation: OperationId,
        root_place: PlaceId,
    ) -> bool {
        if self.function.arrival_parameter(root_place).is_some() {
            return false;
        }
        let Some(root_slot) = self.slot_by_id.get(FastId(root_place.get())) else {
            return true;
        };
        if self.query_generation == u32::MAX {
            self.slot_alias_gen.fill(0);
            self.op_touched_gen.fill(0);
            self.query_generation = 0;
        }
        self.query_generation += 1;
        let active_generation = self.query_generation;

        self.bfs_queue.clear();
        self.touched_ops.clear();
        self.slot_alias_gen[root_slot as usize] = active_generation;
        self.bfs_queue.push_back(root_slot);

        while let Some(slot_u32) = self.bfs_queue.pop_front() {
            let slot = slot_u32 as usize;
            let op_start = self.slot_op_offsets[slot] as usize;
            let op_end = self.slot_op_offsets[slot + 1] as usize;
            for &op_index_u32 in &self.slot_op_indices[op_start..op_end] {
                let op_index = op_index_u32 as usize;
                if self.op_touched_gen[op_index] != active_generation {
                    self.op_touched_gen[op_index] = active_generation;
                    self.touched_ops.push(op_index_u32);
                }
            }
            let edge_start = self.alias_edge_offsets[slot] as usize;
            let edge_end = self.alias_edge_offsets[slot + 1] as usize;
            for &target_slot_u32 in &self.alias_edge_targets[edge_start..edge_end] {
                let target_slot = target_slot_u32 as usize;
                if self.slot_alias_gen[target_slot] != active_generation {
                    self.slot_alias_gen[target_slot] = active_generation;
                    self.bfs_queue.push_back(target_slot_u32);
                }
            }
        }

        let is_alias = |place: &PlaceId| -> bool {
            self.slot_by_id
                .get(FastId(place.get()))
                .is_some_and(|slot| self.slot_alias_gen[slot as usize] == active_generation)
        };
        let check_shared = |arg: &terminal_psi::StructuralArgument| {
            !is_alias(&arg.place) || arg.access == StructuralAccess::SharedBorrow
        };
        let check_cleanup = |actions: &[CleanupAction]| {
            actions.iter().all(|action| match action {
                CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => true,
                CleanupAction::DiscardResidual(discard) => !is_alias(&discard.place),
                CleanupAction::InvokeOwned(cleanup) => !is_alias(&cleanup.subject.place),
            })
        };
        let check_binding = |binding: &abstract_operations::AbstractStructuralBinding| {
            if !is_alias(&binding.argument.place) {
                return !is_alias(&binding.parameter);
            }
            if binding.argument.access != StructuralAccess::SharedBorrow {
                return false;
            }
            let Some(param) = self.function.arrival_parameter(binding.parameter) else {
                return false;
            };
            param.access == StructuralAccess::SharedBorrow
                && is_shared_borrow_type(self.plan, param.structural_type)
        };

        for &op_index_u32 in &self.touched_ops {
            let operation = self.operations[op_index_u32 as usize];
            match operation {
                Operation::EstablishScalarArray {
                    psi_operation,
                    result,
                    ..
                } => {
                    if *psi_operation != owner_operation && is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::StructuralCase { .. }
                | Operation::WideIntegerConstant { .. } => {}
                Operation::ObserveStorageLocation { source, .. } => {
                    if is_alias(source) {
                        return false;
                    }
                }
                Operation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed
                        && !check_shared(arg)
                    {
                        return false;
                    }
                }
                Operation::ByteSequenceRead { source, .. }
                | Operation::ByteSequenceLength { source, .. }
                | Operation::ElementViewRead { source, .. }
                | Operation::ElementViewLength { source, .. }
                | Operation::PackedIntegerUnary { source, .. }
                | Operation::PackedFloatUnary { source, .. } => {
                    if !check_shared(source) {
                        return false;
                    }
                }
                Operation::ByteSequencePredicate { operand, .. } => {
                    if !check_shared(operand.argument()) {
                        return false;
                    }
                }
                Operation::ByteSequenceEqual { left, right, .. } => {
                    if !check_shared(left.argument()) || !check_shared(right.argument()) {
                        return false;
                    }
                }
                Operation::PackedIntegerBinary { left, right, .. }
                | Operation::PackedFloatBinary { left, right, .. } => {
                    if !check_shared(left) || !check_shared(right) {
                        return false;
                    }
                }
                Operation::PackedIntegerTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                }
                | Operation::PackedFloatTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                } => {
                    if !check_shared(first_operand)
                        || !check_shared(second_operand)
                        || !check_shared(third_operand)
                    {
                        return false;
                    }
                }
                Operation::EstablishReference { result, source, .. }
                | Operation::ByteSequenceSubslice { result, source, .. }
                | Operation::ElementViewSubslice { result, source, .. }
                | Operation::ElementViewFixedArray { result, source, .. } => {
                    if is_alias(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(self.plan, result.structural_type)
                        {
                            return false;
                        }
                    } else if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    if is_alias(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(self.plan, result.structural_type)
                            || (destination != &result.place && is_alias(destination))
                        {
                            return false;
                        }
                    } else if is_alias(&result.place) || is_alias(destination) {
                        return false;
                    }
                }
                Operation::StructuralLeafCopy { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::CallStructural {
                    callee,
                    structural_arguments,
                    result,
                    ..
                } => {
                    let callee_escapes = match callee {
                        target_vocabulary::AbstractCallTarget::Machine(target) => {
                            self.escape_facts.escaping_machines.contains(target)
                        }
                        target_vocabulary::AbstractCallTarget::Callable { .. } => true,
                    };
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !(callee_escapes && is_alias(&arg.place)))
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractStructuralCallResult::Structural {
                        result,
                        ..
                    } = result
                        && is_alias(&result.place)
                    {
                        return false;
                    }
                }
                Operation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !is_alias(&arg.place))
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result
                        && is_alias(&result.place)
                    {
                        return false;
                    }
                }
                Operation::InvokeNoNormal {
                    callee,
                    structural_arguments,
                    ..
                } => {
                    let callee_escapes = self.escape_facts.escaping_machines.contains(callee);
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !(callee_escapes && is_alias(&arg.place)))
                    {
                        return false;
                    }
                }
                Operation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !is_alias(&arg.place))
                    {
                        return false;
                    }
                }
                Operation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    if !check_cleanup(cleanup_actions) {
                        return false;
                    }
                    for binding in structural_bindings {
                        if !check_binding(binding) {
                            return false;
                        }
                    }
                }
                Operation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        if !check_cleanup(&successor.cleanup_actions) {
                            return false;
                        }
                        for binding in &successor.structural_bindings {
                            if !check_binding(binding) {
                                return false;
                            }
                        }
                    }
                }
                Operation::Return {
                    cleanup_actions, ..
                }
                | Operation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if !check_cleanup(cleanup_actions) {
                        return false;
                    }
                }
                Operation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    let returns_shared_borrow =
                        self.function
                            .result
                            .structural()
                            .is_some_and(|result_info| {
                                is_shared_borrow_type(self.plan, result_info.structural_type)
                            });
                    if (is_alias(source)
                        && returns_shared_borrow
                        && self
                            .escape_facts
                            .returned_borrow_escapes
                            .contains(&self.function.machine))
                        || trivial_affine_locals
                            .iter()
                            .any(|(_, place, _)| is_alias(&place.id))
                        || !check_cleanup(cleanup_actions)
                    {
                        return false;
                    }
                }
                Operation::EstablishActivationClaim { result, .. }
                | Operation::EstablishNativeCodeLayout { result, .. }
                | Operation::EstablishPrimitiveLocal { result, .. }
                | Operation::EstablishStructuralLocal { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishZeroedStructural {
                    psi_operation,
                    result,
                    ..
                } => {
                    if *psi_operation != owner_operation && is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishStructuralArray {
                    psi_operation,
                    result,
                    elements,
                    ..
                } => {
                    if *psi_operation != owner_operation
                        && (is_alias(&result.place)
                            || elements.iter().any(|arg| {
                                is_alias(&arg.place)
                                    && arg.access == StructuralAccess::MutableBorrow
                            }))
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceConcatenation {
                    result,
                    left,
                    right,
                    ..
                } => {
                    if is_alias(&result.place)
                        || is_alias(&left.source())
                        || is_alias(&right.source())
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceLiteral { place, .. }
                | Operation::EstablishTrivialAffineLocal { place, .. } => {
                    if is_alias(&place.id) {
                        return false;
                    }
                }
                Operation::EstablishRecord {
                    psi_operation,
                    result,
                    fields,
                    ..
                } => {
                    if *psi_operation != owner_operation
                        && (is_alias(&result.place)
                            || fields.iter().any(|field| match &field.value {
                                terminal_psi::RecordFieldValue::Structural(arg) => {
                                    is_alias(&arg.place)
                                        && arg.access == StructuralAccess::MutableBorrow
                                }
                                terminal_psi::RecordFieldValue::Uninitialized
                                | terminal_psi::RecordFieldValue::Scalar { .. }
                                | terminal_psi::RecordFieldValue::PendingScalar { .. } => false,
                            }))
                    {
                        return false;
                    }
                }
                Operation::EstablishCase { result, fields, .. } => {
                    if is_alias(&result.place)
                        || fields.iter().any(|field| match &field.value {
                            terminal_psi::RecordFieldValue::Structural(arg) => is_alias(&arg.place),
                            terminal_psi::RecordFieldValue::Uninitialized
                            | terminal_psi::RecordFieldValue::Scalar { .. }
                            | terminal_psi::RecordFieldValue::PendingScalar { .. } => false,
                        })
                    {
                        return false;
                    }
                }
                Operation::ReleaseActivationClaim { source, .. }
                | Operation::GlobalDescriptorTable { source, .. }
                | Operation::FxState { source, .. }
                | Operation::PrivilegeExit {
                    restored_registers: Some(source),
                    ..
                }
                | Operation::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | Operation::ElementViewWrite {
                    destination: source,
                    ..
                }
                | Operation::DecomposeStructuralValue {
                    subject: source, ..
                } => {
                    if is_alias(&source.place) {
                        return false;
                    }
                }
                Operation::SplitActivationClaim { result, source, .. }
                | Operation::MoveStructuralValue { result, source, .. }
                | Operation::EstablishAccessReference { result, source, .. }
                | Operation::UpgradeMutability { result, source, .. } => {
                    if is_alias(&result.place) || is_alias(&source.place) {
                        return false;
                    }
                }
                Operation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    if is_alias(&result.place) || is_alias(&lower.place) || is_alias(&upper.place) {
                        return false;
                    }
                }
                Operation::BorrowAt { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    if is_alias(&gdt.place)
                        || is_alias(&task_state.place)
                        || is_alias(&scratch.place)
                    {
                        return false;
                    }
                }
                Operation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    if is_alias(&gdt.place) || is_alias(&scratch.place) {
                        return false;
                    }
                }
                Operation::PrimitiveLocalStore { destination, .. }
                | Operation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    if is_alias(destination) {
                        return false;
                    }
                }
                Operation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    if is_alias(destination) || is_alias(source) {
                        return false;
                    }
                }
                Operation::WriteOnlyPrimitiveStore { destination, .. }
                | Operation::StructuralScalarFieldStore { destination, .. } => {
                    if is_alias(&destination.place()) {
                        return false;
                    }
                }
                Operation::MoveStructuralField { result, source, .. } => {
                    if is_alias(&result.place) || is_alias(&source.place()) {
                        return false;
                    }
                }
                Operation::StoreStructuralField {
                    disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                    path,
                    field: None,
                    value,
                    ..
                } if path.is_empty()
                    && value.path.is_empty()
                    && value.access == StructuralAccess::Owned
                    && is_alias(&value.place) => {}
                Operation::StoreStructuralField {
                    destination, value, ..
                } => {
                    if is_alias(&destination.place())
                        || (is_alias(&value.place)
                            && value.access == StructuralAccess::MutableBorrow)
                    {
                        return false;
                    }
                }
                Operation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    if is_alias(&result.place)
                        || is_alias(&source.place)
                        || parents.iter().any(|parent| is_alias(&parent.place))
                    {
                        return false;
                    }
                }
                Operation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place()
                        && is_alias(&place)
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                        && is_alias(&outcome.place)
                    {
                        return false;
                    }
                }
                Operation::MachineAddress { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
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
                | Operation::ScalarSelect { .. }
                | Operation::ScalarClassify { .. }
                | Operation::ScalarDeclassify { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }
        true
    }
}

pub(super) fn build_u32_csr(node_count: usize, edges: &[(u32, u32)]) -> (Box<[u32]>, Box<[u32]>) {
    let mut counts = vec![0u32; node_count];
    for &(from, _) in edges {
        counts[from as usize] += 1;
    }
    let mut offsets = Vec::with_capacity(node_count + 1);
    let mut running = 0u32;
    offsets.push(0u32);
    for slot in &mut counts {
        let count = *slot;
        *slot = running;
        running += count;
        offsets.push(running);
    }
    let mut targets = vec![0u32; edges.len()];
    for &(from, to) in edges {
        let from_index = from as usize;
        let write_pos = counts[from_index] as usize;
        targets[write_pos] = to;
        counts[from_index] = (write_pos + 1) as u32;
    }
    (offsets.into_boxed_slice(), targets.into_boxed_slice())
}
