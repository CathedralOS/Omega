// Fresh ID allocation and callee-to-caller operation/place/obligation remapping.

use super::*;

impl IdAllocator {
    pub(super) fn from_function(function: &AbstractFunction) -> Self {
        let mut max_block = function.entry.get();
        let mut max_value = 0u64;
        let mut max_place = 0u64;
        let mut max_op = 0u64;
        let mut max_edge = 0u64;

        for parameter in function.parameters.iter() {
            max_value = max_value.max(parameter.value.get());
        }
        for parameter in function.structural_parameters.iter() {
            max_place = max_place.max(parameter.place.get());
        }
        match &function.result {
            AbstractFunctionResult::Unit => {}
            AbstractFunctionResult::Scalar(func_result) => {
                max_value = max_value.max(func_result.value.get())
            }
            AbstractFunctionResult::Structural(func_result) => {
                max_place = max_place.max(func_result.place.get())
            }
        }
        for block in &function.blocks {
            max_block = max_block.max(block.block.get());
            for parameter in &block.parameters {
                max_value = max_value.max(parameter.value.get());
            }
            for parameter in &block.structural_parameters {
                max_place = max_place.max(parameter.place.get());
            }
            for operation in &block.operations {
                scan_op_max_ids(
                    operation,
                    &mut max_value,
                    &mut max_place,
                    &mut max_op,
                    &mut max_edge,
                );
            }
        }
        let max_obligation = function
            .inlined_origins
            .obligations()
            .iter()
            .map(|row| row.obligation.get())
            .max()
            .unwrap_or(0)
            .max(1_000_000_000);
        Self {
            next_block: max_block.saturating_add(1),
            next_value: max_value.saturating_add(1),
            next_place: max_place.saturating_add(1),
            next_op: max_op.saturating_add(1),
            next_edge: max_edge.saturating_add(1),
            next_obligation: max_obligation.saturating_add(1),
        }
    }

    pub(super) fn alloc_block(&mut self) -> BlockId {
        let id = BlockId::new(self.next_block).expect("block id overflow");
        self.next_block += 1;
        id
    }

    pub(super) fn alloc_value(&mut self) -> ValueId {
        let id = ValueId::new(self.next_value).expect("value id overflow");
        self.next_value += 1;
        id
    }

    pub(super) fn alloc_place(&mut self) -> PlaceId {
        let id = PlaceId::new(self.next_place).expect("place id overflow");
        self.next_place += 1;
        id
    }

    pub(super) fn alloc_op(&mut self) -> OperationId {
        let id = OperationId::new(self.next_op).expect("operation id overflow");
        self.next_op += 1;
        id
    }

    pub(super) fn alloc_edge(&mut self) -> EdgeId {
        let id = EdgeId::new(self.next_edge).expect("edge id overflow");
        self.next_edge += 1;
        id
    }
}

pub(super) fn scan_op_max_ids(
    operation: &AbstractOperation,
    max_value: &mut u64,
    max_place: &mut u64,
    max_op: &mut u64,
    max_edge: &mut u64,
) {
    if let Some(op_id) = operation.psi_operation() {
        *max_op = (*max_op).max(op_id.get());
    }
    if let Some((_, func_result)) = operation_structural_result(operation) {
        *max_place = (*max_place).max(func_result.place.get());
    }
    if let Some((value, _)) = optimization_unit::operation_definition(operation) {
        *max_value = (*max_value).max(value.get());
    }
    match operation {
        AbstractOperation::EstablishByteSequenceLiteral { place, .. }
        | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
            *max_place = (*max_place).max(place.id.get());
        }
        AbstractOperation::ReturnStructural {
            psi_edge,
            trivial_affine_locals,
            ..
        } => {
            *max_edge = (*max_edge).max(psi_edge.get());
            for (local_op, place, _) in trivial_affine_locals {
                *max_op = (*max_op).max(local_op.get());
                *max_place = (*max_place).max(place.id.get());
            }
        }
        AbstractOperation::Jump { psi_edge, .. }
        | AbstractOperation::Return { psi_edge, .. }
        | AbstractOperation::ReturnUnit { psi_edge, .. }
        | AbstractOperation::EliminateEmpty { psi_edge, .. }
        | AbstractOperation::InvokeNoNormal { psi_edge, .. }
        | AbstractOperation::ExternalCompletion { psi_edge, .. }
        | AbstractOperation::Crash { psi_edge, .. }
        | AbstractOperation::PrivilegeExit { psi_edge, .. } => {
            *max_edge = (*max_edge).max(psi_edge.get());
        }
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            *max_edge = (*max_edge).max(when_true.psi_edge.get());
            *max_edge = (*max_edge).max(when_false.psi_edge.get());
        }
        AbstractOperation::StructuralCase { cases, .. } => {
            for case in cases {
                *max_edge = (*max_edge).max(case.psi_edge.get());
            }
        }
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::CallStructural { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. } => {}
    }
}

impl<'a> Remapper<'a> {
    pub(super) fn map_value(&self, value: ValueId) -> ValueId {
        self.value_map
            .get(FastId(value.get()))
            .map(|raw| ValueId::new(raw).expect("remapped value id must be nonzero"))
            .unwrap_or(value)
    }

    pub(super) fn map_result(&self, result: AbstractResult) -> AbstractResult {
        AbstractResult {
            value: self.map_value(result.value),
            scalar_type: result.scalar_type,
        }
    }

    pub(super) fn map_op(&self, operation: OperationId) -> OperationId {
        self.op_map
            .get(FastId(operation.get()))
            .map(|raw| OperationId::new(raw).expect("remapped operation id must be nonzero"))
            .unwrap_or(operation)
    }

    pub(super) fn map_edge(&self, edge: EdgeId) -> EdgeId {
        self.edge_map
            .get(FastId(edge.get()))
            .map(|raw| EdgeId::new(raw).expect("remapped edge id must be nonzero"))
            .unwrap_or(edge)
    }

    pub(super) fn map_block(&self, block: BlockId) -> BlockId {
        self.block_map
            .get(FastId(block.get()))
            .map(|raw| BlockId::new(raw).expect("remapped block id must be nonzero"))
            .unwrap_or(block)
    }

    pub(super) fn map_fresh_place(&self, place: PlaceId) -> PlaceId {
        match self.place_map.get(place.get()) {
            Some(PlaceSubst::Fresh(fresh)) => *fresh,
            Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
            None => place,
        }
    }

    pub(super) fn map_op_result(
        &self,
        result: &StructuralOperationResult,
    ) -> StructuralOperationResult {
        let mut out = result.clone();
        out.place = self.map_fresh_place(result.place);
        out
    }

    pub(super) fn map_path_segments(
        &self,
        segments: &[StructuralPathSegment],
    ) -> Vec<StructuralPathSegment> {
        segments
            .iter()
            .map(|seg| match seg {
                StructuralPathSegment::RuntimeIndex { index, obligation } => {
                    StructuralPathSegment::RuntimeIndex {
                        index: self.map_value(*index),
                        obligation: *obligation,
                    }
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::Case(_)
                | StructuralPathSegment::Field(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. }
                | StructuralPathSegment::Referent => seg.clone(),
            })
            .collect()
    }

    pub(super) fn push_caller_arg_path(
        &self,
        out: &mut Vec<StructuralPathSegment>,
        caller_path: &[StructuralPathSegment],
    ) {
        if self.caller_obligation_origins.is_empty() && self.pending_value_substs.is_empty() {
            out.extend_from_slice(caller_path);
            return;
        }
        for seg in caller_path {
            if let StructuralPathSegment::RuntimeIndex { index, obligation } = seg {
                let resolved_index = resolve_pending_value(self.pending_value_substs, *index);
                if self.caller_obligation_origins.is_empty() {
                    out.push(StructuralPathSegment::RuntimeIndex {
                        index: resolved_index,
                        obligation: *obligation,
                    });
                    continue;
                }
                let current_op = self
                    .current_op
                    .get()
                    .expect("splicing RuntimeIndex into operation with psi_operation");
                let &(_, (origin_machine, origin_operation, origin_obligation)) = self
                    .caller_obligation_origins
                    .iter()
                    .find(|(obl, _)| obl == obligation)
                    .expect("pre-resolved caller RuntimeIndex obligation origin");
                let raw = self.next_obligation.get();
                self.next_obligation.set(raw + 1);
                let fresh_obligation = ObligationId::new(raw).expect("obligation id overflow");
                self.emitted_obligation_origins
                    .borrow_mut()
                    .push(InlinedObligationOrigin {
                        operation: current_op,
                        obligation: fresh_obligation,
                        origin_machine,
                        origin_operation,
                        origin_obligation,
                    });
                out.push(StructuralPathSegment::RuntimeIndex {
                    index: resolved_index,
                    obligation: fresh_obligation,
                });
            } else {
                out.push(seg.clone());
            }
        }
    }

    pub(super) fn map_structural_arg(&self, formal: &StructuralArgument) -> StructuralArgument {
        let mapped_tail = self.map_path_segments(&formal.path);
        match self.place_map.get(formal.place.get()) {
            Some(PlaceSubst::CallerArg { arg, .. }) => {
                let mut path = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut path, &arg.path);
                path.extend(mapped_tail);
                StructuralArgument {
                    place: arg.place,
                    path: path.into(),
                    access: formal.access,
                }
            }
            Some(PlaceSubst::Fresh(fresh)) => StructuralArgument {
                place: *fresh,
                path: (mapped_tail).into(),
                access: formal.access,
            },
            None => StructuralArgument {
                place: formal.place,
                path: (mapped_tail).into(),
                access: formal.access,
            },
        }
    }

    pub(super) fn map_place_and_path(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> (PlaceId, Vec<StructuralPathSegment>) {
        let mapped_tail = self.map_path_segments(path);
        match self.place_map.get(place.get()) {
            Some(PlaceSubst::CallerArg { arg, .. }) => {
                let mut out = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut out, &arg.path);
                out.extend(mapped_tail);
                (arg.place, out)
            }
            Some(PlaceSubst::Fresh(fresh)) => (*fresh, mapped_tail),
            None => (place, mapped_tail),
        }
    }

    pub(super) fn map_place_and_canonical_path(
        &self,
        place: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> (PlaceId, Vec<CanonicalStructuralPathSegment>) {
        match self.place_map.get(place.get()) {
            Some(PlaceSubst::CallerArg { arg, root }) => {
                if arg.path.is_empty() {
                    return (arg.place, path.to_vec());
                }
                let root_type = root
                    .as_ref()
                    .expect("checked root for canonical arg path")
                    .structural_type();
                let mut prefix =
                    try_convert_path_to_canonical(self.structural_types, root_type, &arg.path)
                        .expect("prechecked canonical path conversion");
                prefix.extend_from_slice(path);
                (arg.place, prefix)
            }
            Some(PlaceSubst::Fresh(fresh)) => (*fresh, path.to_vec()),
            None => (place, path.to_vec()),
        }
    }

    pub(super) fn map_window_root_and_path(
        &self,
        destination: &StructuralScalarStoreDestination,
        path: &[StructuralPathSegment],
    ) -> (StructuralScalarStoreDestination, Vec<StructuralPathSegment>) {
        let mapped_tail = self.map_path_segments(path);
        let orig_place = destination.place();
        match self.place_map.get(orig_place.get()) {
            Some(PlaceSubst::CallerArg { arg, root }) => {
                let caller_root = root
                    .as_ref()
                    .expect("prechecked caller StructuralScalarStoreDestination")
                    .clone();
                let mut out = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut out, &arg.path);
                out.extend(mapped_tail);
                (caller_root, out)
            }
            Some(PlaceSubst::Fresh(fresh)) => {
                if let Some(remapped_root) = self.new_window_roots.get(fresh.get()) {
                    return (remapped_root.clone(), mapped_tail);
                }
                let remapped_root = match destination {
                    StructuralScalarStoreDestination::Parameter(param) => {
                        let mut mapped_param = param.clone();
                        mapped_param.place = *fresh;
                        StructuralScalarStoreDestination::Parameter(mapped_param)
                    }
                    StructuralScalarStoreDestination::OwnedResult { producer, result } => {
                        let mut mapped_result = result.clone();
                        mapped_result.place = *fresh;
                        StructuralScalarStoreDestination::OwnedResult {
                            producer: self.map_op(*producer),
                            result: mapped_result,
                        }
                    }
                    StructuralScalarStoreDestination::OwnedBlockParameter { block, parameter } => {
                        let mut mapped_param = parameter.clone();
                        mapped_param.place = *fresh;
                        StructuralScalarStoreDestination::OwnedBlockParameter {
                            block: self.map_block(*block),
                            parameter: mapped_param,
                        }
                    }
                };
                (remapped_root, mapped_tail)
            }
            None => (destination.clone(), mapped_tail),
        }
    }

    pub(super) fn map_byte_seq_operand(
        &self,
        operand: &ByteSequenceOperand,
    ) -> ByteSequenceOperand {
        match operand {
            ByteSequenceOperand::Whole { source, length } => ByteSequenceOperand::Whole {
                source: self.map_structural_arg(source),
                length: self.map_value(*length),
            },
            ByteSequenceOperand::Field {
                source,
                field,
                length,
            } => ByteSequenceOperand::Field {
                source: self.map_structural_arg(source),
                field: *field,
                length: self.map_value(*length),
            },
        }
    }

    pub(super) fn map_record_fields(
        &self,
        fields: &[RecordFieldInitializer],
    ) -> Vec<RecordFieldInitializer> {
        fields
            .iter()
            .map(|init| RecordFieldInitializer {
                field: init.field,
                value: match &init.value {
                    RecordFieldValue::Uninitialized => RecordFieldValue::Uninitialized,
                    RecordFieldValue::PendingScalar { value } => RecordFieldValue::PendingScalar {
                        value: self.map_value(*value),
                    },
                    RecordFieldValue::Scalar {
                        value,
                        range_obligation,
                    } => RecordFieldValue::Scalar {
                        value: self.map_value(*value),
                        range_obligation: *range_obligation,
                    },
                    RecordFieldValue::Structural(arg) => {
                        RecordFieldValue::Structural(self.map_structural_arg(arg))
                    }
                },
            })
            .collect()
    }

    pub(super) fn map_cleanup_actions(
        &self,
        actions: &[TerminalAffineCleanupAction],
    ) -> Vec<TerminalAffineCleanupAction> {
        actions
            .iter()
            .map(|action| match action {
                TerminalAffineCleanupAction::DiscardRoot(place) => {
                    TerminalAffineCleanupAction::DiscardRoot(self.map_fresh_place(*place))
                }
                TerminalAffineCleanupAction::RetireHome(place) => {
                    TerminalAffineCleanupAction::RetireHome(self.map_fresh_place(*place))
                }
                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    let (place, path) = self.map_place_and_path(discard.place, &discard.path);
                    let mut out = discard.clone();
                    out.place = place;
                    out.path = path;
                    TerminalAffineCleanupAction::DiscardResidual(out)
                }
                TerminalAffineCleanupAction::InvokeOwned(_) => {
                    unreachable!("InvokeOwned callees are rejected before inlining")
                }
            })
            .collect()
    }

    pub(super) fn map_bindings(&self, bindings: &[ValueBinding]) -> Vec<ValueBinding> {
        bindings
            .iter()
            .map(|binding| ValueBinding {
                parameter: self.map_value(binding.parameter),
                argument: self.map_value(binding.argument),
                scalar_type: binding.scalar_type,
            })
            .collect()
    }

    pub(super) fn map_structural_bindings(
        &self,
        bindings: &[AbstractStructuralBinding],
    ) -> Vec<AbstractStructuralBinding> {
        bindings
            .iter()
            .map(|binding| AbstractStructuralBinding {
                parameter: self.map_fresh_place(binding.parameter),
                argument: self.map_structural_arg(&binding.argument),
            })
            .collect()
    }

    pub(super) fn map_successor(&self, succ: &AbstractSuccessor) -> AbstractSuccessor {
        AbstractSuccessor {
            psi_edge: self.map_edge(succ.psi_edge),
            target: self.map_block(succ.target),
            bindings: self.map_bindings(&succ.bindings),
            structural_bindings: self.map_structural_bindings(&succ.structural_bindings),
            cleanup_actions: self.map_cleanup_actions(&succ.cleanup_actions),
        }
    }

    pub(super) fn map_atomic_edge(&self, edge: &AtomicResidencyEdge) -> AtomicResidencyEdge {
        match edge {
            AtomicResidencyEdge::InitialResidency => AtomicResidencyEdge::InitialResidency,
            AtomicResidencyEdge::Write { operation } => AtomicResidencyEdge::Write {
                operation: self.map_op(*operation),
            },
            AtomicResidencyEdge::AfterEffect { operation } => AtomicResidencyEdge::AfterEffect {
                operation: self.map_op(*operation),
            },
            AtomicResidencyEdge::PathAlternatives { sources } => {
                AtomicResidencyEdge::PathAlternatives {
                    sources: sources
                        .iter()
                        .map(|source| match source {
                            AtomicResidencySource::Initial => AtomicResidencySource::Initial,
                            AtomicResidencySource::Write { operation } => {
                                AtomicResidencySource::Write {
                                    operation: self.map_op(*operation),
                                }
                            }
                            AtomicResidencySource::AfterEffect { operation } => {
                                AtomicResidencySource::AfterEffect {
                                    operation: self.map_op(*operation),
                                }
                            }
                        })
                        .collect(),
                }
            }
        }
    }

    pub(super) fn map_operation(&self, operation: &AbstractOperation) -> AbstractOperation {
        self.current_op
            .set(operation.psi_operation().map(|id| self.map_op(id)));
        match operation {
            AbstractOperation::MachineAddress {
                psi_operation,
                result,
                machine,
            } => AbstractOperation::MachineAddress {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                machine: *machine,
            },
            AbstractOperation::ObserveStorageLocation {
                query,
                psi_operation,
                result,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::ObserveStorageLocation {
                    query: *query,
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                }
            }
            AbstractOperation::EstablishScalarArray {
                psi_operation,
                result,
                elements,
            } => AbstractOperation::EstablishScalarArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                elements: elements
                    .iter()
                    .map(|value| self.map_value(*value))
                    .collect(),
            },
            AbstractOperation::EstablishStructuralArray {
                psi_operation,
                result,
                elements,
            } => AbstractOperation::EstablishStructuralArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                elements: elements
                    .iter()
                    .map(|argument| self.map_structural_arg(argument))
                    .collect(),
            },
            AbstractOperation::EstablishPrimitiveLocal {
                psi_operation,
                result,
                value,
                range_obligation,
            } => AbstractOperation::EstablishPrimitiveLocal {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                value: self.map_result(*value),
                range_obligation: *range_obligation,
            },
            AbstractOperation::PrimitiveLocalStore {
                psi_operation,
                destination,
                value,
            } => AbstractOperation::PrimitiveLocalStore {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_fresh_place(*destination),
                value: self.map_result(*value),
            },
            AbstractOperation::PrimitiveScalarRead {
                storage_scalar,
                psi_operation,
                result,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::PrimitiveScalarRead {
                    storage_scalar: *storage_scalar,
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                }
            }
            AbstractOperation::StructuralCaseMembership {
                psi_operation,
                result,
                source,
                path,
                case,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralCaseMembership {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    case: *case,
                }
            }
            AbstractOperation::ByteSequenceSubslice {
                psi_operation,
                result,
                source,
                start,
                end,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceSubslice {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                start: self.map_value(*start),
                end: self.map_value(*end),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ByteSequenceRead {
                psi_operation,
                result,
                source,
                index,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceRead {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
                index: self.map_value(*index),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ByteSequencePredicate {
                psi_operation,
                result,
                operand,
                predicate,
            } => AbstractOperation::ByteSequencePredicate {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                operand: self.map_byte_seq_operand(operand),
                predicate: *predicate,
            },
            AbstractOperation::ByteSequenceEqual {
                psi_operation,
                result,
                left,
                right,
            } => AbstractOperation::ByteSequenceEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                left: self.map_byte_seq_operand(left),
                right: self.map_byte_seq_operand(right),
            },
            AbstractOperation::ByteSequenceWrite {
                psi_operation,
                destination,
                index,
                value,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceWrite {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_structural_arg(destination),
                index: self.map_value(*index),
                value: self.map_value(*value),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::StructuralByteSequenceFieldByteStore {
                psi_operation,
                destination,
                path,
                field,
                index,
                value,
                length,
                obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteSequenceFieldByteStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    index: self.map_value(*index),
                    value: self.map_value(*value),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::ByteSequenceStore {
                psi_operation,
                destination,
                source,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceStore {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_fresh_place(*destination),
                source: self.map_fresh_place(*source),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::StructuralByteSequenceFieldStore {
                psi_operation,
                destination,
                path,
                field,
                source,
                length,
                obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteSequenceFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    source: self.map_fresh_place(*source),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::StructuralByteViewFieldStore {
                psi_operation,
                destination,
                path,
                field,
                source,
                predicate_obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteViewFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    source: self.map_fresh_place(*source),
                    predicate_obligation: *predicate_obligation,
                }
            }
            AbstractOperation::StructuralByteSequenceFieldRead {
                psi_operation,
                result,
                source,
                path,
                field,
                index,
                length,
                obligation,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralByteSequenceFieldRead {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                    index: self.map_value(*index),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::StructuralByteSequenceFieldLength {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralByteSequenceFieldLength {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::ByteSequenceLength {
                psi_operation,
                result,
                source,
            } => AbstractOperation::ByteSequenceLength {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::EstablishElementView {
                psi_operation,
                result,
                destination,
                source,
                element,
                region,
            } => AbstractOperation::EstablishElementView {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                destination: self.map_fresh_place(*destination),
                source: self.map_structural_arg(source),
                element: *element,
                region: match region {
                    ElementViewRegion::WholeCollection => ElementViewRegion::WholeCollection,
                    ElementViewRegion::WholeRepresentation {
                        source_length,
                        obligation,
                    } => ElementViewRegion::WholeRepresentation {
                        source_length: self.map_value(*source_length),
                        obligation: *obligation,
                    },
                    ElementViewRegion::RepresentationBytes {
                        start,
                        end,
                        obligation,
                    } => ElementViewRegion::RepresentationBytes {
                        start: self.map_value(*start),
                        end: self.map_value(*end),
                        obligation: *obligation,
                    },
                },
            },
            AbstractOperation::ElementViewLength {
                psi_operation,
                result,
                source,
            } => AbstractOperation::ElementViewLength {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::ElementViewRead {
                psi_operation,
                result,
                source,
                index,
                length,
                obligation,
                path,
            } => AbstractOperation::ElementViewRead {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
                index: self.map_value(*index),
                length: self.map_value(*length),
                obligation: *obligation,
                path: self.map_path_segments(path),
            },
            AbstractOperation::ElementViewWrite {
                path,
                psi_operation,
                destination,
                index,
                value,
                length,
                obligation,
            } => AbstractOperation::ElementViewWrite {
                path: self.map_path_segments(path),
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_structural_arg(destination),
                index: self.map_value(*index),
                value: self.map_value(*value),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ElementViewSubslice {
                psi_operation,
                result,
                source,
                start,
                end,
                length,
                obligation,
            } => AbstractOperation::ElementViewSubslice {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                start: self.map_value(*start),
                end: self.map_value(*end),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ElementViewFixedArray {
                psi_operation,
                result,
                source,
                length,
                extent,
                obligation,
            } => AbstractOperation::ElementViewFixedArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                length: self.map_value(*length),
                extent: *extent,
                obligation: *obligation,
            },
            AbstractOperation::WriteOnlyPrimitiveStore {
                psi_operation,
                destination,
                path,
                value,
                range_obligation,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::WriteOnlyPrimitiveStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    value: self.map_result(*value),
                    range_obligation: *range_obligation,
                }
            }
            AbstractOperation::StructuralScalarFieldStore {
                psi_operation,
                destination,
                path,
                field,
                opened_callable,
                value,
                range_obligation,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::StructuralScalarFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    opened_callable: *opened_callable,
                    value: self.map_result(*value),
                    range_obligation: *range_obligation,
                }
            }
            AbstractOperation::MoveStructuralField {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_window_root_and_path(source, path);
                AbstractOperation::MoveStructuralField {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_op_result(result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::MoveStructuralValue {
                psi_operation,
                result,
                source,
                package_storage_type,
                reclassify_storage,
            } => AbstractOperation::MoveStructuralValue {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                package_storage_type: *package_storage_type,
                reclassify_storage: *reclassify_storage,
            },
            AbstractOperation::DecomposeStructuralValue {
                psi_operation,
                subject,
            } => AbstractOperation::DecomposeStructuralValue {
                psi_operation: self.map_op(*psi_operation),
                subject: self.map_structural_arg(subject),
            },
            AbstractOperation::TransformContent {
                psi_operation,
                result,
                source,
                parents,
                derivations,
            } => AbstractOperation::TransformContent {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                parents: parents
                    .iter()
                    .map(|argument| self.map_structural_arg(argument))
                    .collect(),
                derivations: derivations.clone(),
            },
            AbstractOperation::PackedIntegerUnary {
                psi_operation,
                result,
                operation,
                source,
            } => AbstractOperation::PackedIntegerUnary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                source: self.map_structural_arg(source),
            },
            AbstractOperation::PackedIntegerBinary {
                psi_operation,
                result,
                operation,
                left,
                right,
            } => AbstractOperation::PackedIntegerBinary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                left: self.map_structural_arg(left),
                right: self.map_structural_arg(right),
            },
            AbstractOperation::PackedFloatUnary {
                psi_operation,
                result,
                operation,
                source,
            } => AbstractOperation::PackedFloatUnary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                source: self.map_structural_arg(source),
            },
            AbstractOperation::PackedFloatBinary {
                psi_operation,
                result,
                operation,
                left,
                right,
            } => AbstractOperation::PackedFloatBinary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                left: self.map_structural_arg(left),
                right: self.map_structural_arg(right),
            },
            AbstractOperation::PackedIntegerTernary {
                psi_operation,
                result,
                operation,
                a: first_operand,
                b: second_operand,
                c: third_operand,
            } => AbstractOperation::PackedIntegerTernary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                a: self.map_structural_arg(first_operand),
                b: self.map_structural_arg(second_operand),
                c: self.map_structural_arg(third_operand),
            },
            AbstractOperation::PackedFloatTernary {
                psi_operation,
                result,
                operation,
                a: first_operand,
                b: second_operand,
                c: third_operand,
            } => AbstractOperation::PackedFloatTernary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                a: self.map_structural_arg(first_operand),
                b: self.map_structural_arg(second_operand),
                c: self.map_structural_arg(third_operand),
            },
            AbstractOperation::StructuralLeafCopy {
                psi_operation,
                result,
                source,
                path,
                package_storage_type,
            } => {
                let (source, path) = match path {
                    StructuralCopyPath::Ordinary(segs) => {
                        let (mapped_source, mapped_path) = self.map_place_and_path(*source, segs);
                        (mapped_source, StructuralCopyPath::Ordinary(mapped_path))
                    }
                    StructuralCopyPath::Case(segs) => {
                        let (mapped_source, mapped_path) =
                            self.map_place_and_canonical_path(*source, segs);
                        (mapped_source, StructuralCopyPath::Case(mapped_path))
                    }
                };
                AbstractOperation::StructuralLeafCopy {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_op_result(result),
                    source,
                    path,
                    package_storage_type: *package_storage_type,
                }
            }
            AbstractOperation::StoreStructuralField {
                streaming,
                disposition,
                psi_operation,
                destination,
                path,
                field,
                value,
                opened_value_type,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::StoreStructuralField {
                    streaming: *streaming,
                    disposition: *disposition,
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    value: self.map_structural_arg(value),
                    opened_value_type: *opened_value_type,
                }
            }
            AbstractOperation::AtomicEvent {
                psi_operation,
                event,
                resident_obligation,
                reads_from,
                modification_after,
            } => {
                let map_loc = |loc: &abstract_operations::atomic::AbstractAtomicLocation| {
                    let (root, path) = self.map_place_and_path(loc.root, &loc.path);
                    abstract_operations::atomic::AbstractAtomicLocation { root, path }
                };
                let mapped_event = match event {
                    AbstractAtomicEvent::Load {
                        location,
                        ordering,
                        result,
                    } => AbstractAtomicEvent::Load {
                        location: map_loc(location),
                        ordering: *ordering,
                        result: self.map_result(*result),
                    },
                    AbstractAtomicEvent::Store {
                        location,
                        ordering,
                        value,
                    } => AbstractAtomicEvent::Store {
                        location: map_loc(location),
                        ordering: *ordering,
                        value: self.map_value(*value),
                    },
                    AbstractAtomicEvent::ReadModifyWrite {
                        location,
                        operation,
                        ordering,
                        operand,
                        prior,
                    } => AbstractAtomicEvent::ReadModifyWrite {
                        location: map_loc(location),
                        operation: *operation,
                        ordering: *ordering,
                        operand: self.map_value(*operand),
                        prior: self.map_result(*prior),
                    },
                    AbstractAtomicEvent::Swap {
                        location,
                        ordering,
                        value,
                        prior,
                    } => AbstractAtomicEvent::Swap {
                        location: map_loc(location),
                        ordering: *ordering,
                        value: self.map_value(*value),
                        prior: self.map_result(*prior),
                    },
                    AbstractAtomicEvent::CompareExchange {
                        location,
                        success,
                        failure,
                        expected,
                        replacement,
                        observed,
                    } => AbstractAtomicEvent::CompareExchange {
                        location: map_loc(location),
                        success: *success,
                        failure: *failure,
                        expected: self.map_value(*expected),
                        replacement: self.map_value(*replacement),
                        observed: self.map_result(*observed),
                    },
                    AbstractAtomicEvent::CompareExchangeOnce {
                        location,
                        success,
                        failure,
                        expected,
                        replacement,
                        outcome,
                        custody,
                    } => AbstractAtomicEvent::CompareExchangeOnce {
                        location: map_loc(location),
                        success: *success,
                        failure: *failure,
                        expected: self.map_value(*expected),
                        replacement: self.map_value(*replacement),
                        outcome: self.map_op_result(outcome),
                        custody: *custody,
                    },
                    AbstractAtomicEvent::Fence { ordering } => AbstractAtomicEvent::Fence {
                        ordering: *ordering,
                    },
                };
                AbstractOperation::AtomicEvent {
                    psi_operation: self.map_op(*psi_operation),
                    event: mapped_event,
                    resident_obligation: *resident_obligation,
                    reads_from: reads_from.as_ref().map(|edge| self.map_atomic_edge(edge)),
                    modification_after: modification_after
                        .as_ref()
                        .map(|edge| self.map_atomic_edge(edge)),
                }
            }
            AbstractOperation::EstablishCase {
                psi_operation,
                result,
                result_case,
                fields,
            } => AbstractOperation::EstablishCase {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                result_case: *result_case,
                fields: self.map_record_fields(fields),
            },
            AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation,
                result,
                left,
                right,
                capacity_obligation,
            } => AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                left: self.map_byte_seq_operand(left),
                right: self.map_byte_seq_operand(right),
                capacity_obligation: *capacity_obligation,
            },
            AbstractOperation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                structural_type,
                bytes,
                qualifications,
            } => {
                let mut mapped_place = *place;
                mapped_place.id = self.map_fresh_place(place.id);
                AbstractOperation::EstablishByteSequenceLiteral {
                    psi_operation: self.map_op(*psi_operation),
                    place: mapped_place,
                    structural_type: structural_type.clone(),
                    bytes: bytes.clone(),
                    qualifications: qualifications.clone(),
                }
            }
            AbstractOperation::EstablishTrivialAffineLocal {
                psi_operation,
                place,
                structural_type,
            } => {
                let mut mapped_place = *place;
                mapped_place.id = self.map_fresh_place(place.id);
                AbstractOperation::EstablishTrivialAffineLocal {
                    psi_operation: self.map_op(*psi_operation),
                    place: mapped_place,
                    structural_type: structural_type.clone(),
                }
            }
            AbstractOperation::EstablishZeroedStructural {
                psi_operation,
                result,
            } => AbstractOperation::EstablishZeroedStructural {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
            },
            AbstractOperation::EstablishStructuralLocal {
                psi_operation,
                result,
            } => AbstractOperation::EstablishStructuralLocal {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
            },
            AbstractOperation::EstablishRecord {
                psi_operation,
                result,
                instantiated,
                fields,
            } => AbstractOperation::EstablishRecord {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                instantiated: instantiated.clone(),
                fields: self.map_record_fields(fields),
            },
            AbstractOperation::CallStructural {
                psi_operation,
                suspension_crossing,
                callee,
                opening,
                arguments,
                structural_arguments,
                claim_transfers,
                result,
                requirement_obligations,
                crash_continuations,
            } => AbstractOperation::CallStructural {
                psi_operation: self.map_op(*psi_operation),
                suspension_crossing: *suspension_crossing,
                callee: match callee {
                    AbstractCallTarget::Machine(machine_target) => {
                        AbstractCallTarget::Machine(*machine_target)
                    }
                    AbstractCallTarget::Callable { callee, contract } => {
                        AbstractCallTarget::Callable {
                            callee: self.map_value(*callee),
                            contract: *contract,
                        }
                    }
                },
                opening: opening.clone(),
                arguments: arguments
                    .iter()
                    .map(|value| self.map_value(*value))
                    .collect(),
                structural_arguments: structural_arguments
                    .iter()
                    .map(|argument| self.map_structural_arg(argument))
                    .collect(),
                claim_transfers: claim_transfers.clone(),
                result: match result {
                    AbstractStructuralCallResult::Unit => AbstractStructuralCallResult::Unit,
                    AbstractStructuralCallResult::Scalar(scalar_result) => {
                        AbstractStructuralCallResult::Scalar(self.map_result(*scalar_result))
                    }
                    AbstractStructuralCallResult::Structural {
                        result,
                        selected_evidence,
                    } => AbstractStructuralCallResult::Structural {
                        result: self.map_op_result(result),
                        selected_evidence: selected_evidence.clone(),
                    },
                },
                requirement_obligations: requirement_obligations.clone(),
                crash_continuations: crash_continuations.clone(),
            },
            AbstractOperation::SelectMachine {
                psi_operation,
                result,
                descriptor,
            } => AbstractOperation::SelectMachine {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                descriptor: *descriptor,
            },
            AbstractOperation::RegisterAccess {
                psi_operation,
                service,
                event,
                result,
            } => {
                let mapped_event = match event {
                    RegisterAccessEvent::CpuPause => RegisterAccessEvent::CpuPause,
                    RegisterAccessEvent::CpuNop => RegisterAccessEvent::CpuNop,
                    RegisterAccessEvent::Aarch64ReadDit => RegisterAccessEvent::Aarch64ReadDit,
                    RegisterAccessEvent::Aarch64EnableDit => RegisterAccessEvent::Aarch64EnableDit,
                    RegisterAccessEvent::Aarch64RestoreDit { value } => {
                        RegisterAccessEvent::Aarch64RestoreDit {
                            value: self.map_value(*value),
                        }
                    }
                    RegisterAccessEvent::Aarch64SpeculationBarrier => {
                        RegisterAccessEvent::Aarch64SpeculationBarrier
                    }
                    RegisterAccessEvent::PrefetchRead { source, streaming } => {
                        RegisterAccessEvent::PrefetchRead {
                            source: self.map_fresh_place(*source),
                            streaming: *streaming,
                        }
                    }
                    RegisterAccessEvent::MemoryFence { kind } => {
                        RegisterAccessEvent::MemoryFence { kind: *kind }
                    }
                    RegisterAccessEvent::CpuFeatureProbe(feature_probe) => {
                        RegisterAccessEvent::CpuFeatureProbe(*feature_probe)
                    }
                    RegisterAccessEvent::TimeStampCounterRead => {
                        RegisterAccessEvent::TimeStampCounterRead
                    }
                    RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. }
                    | RegisterAccessEvent::ModelSpecificEntryWrite { .. } => {
                        unreachable!("privileged register access rejected before inlining")
                    }
                };
                AbstractOperation::RegisterAccess {
                    psi_operation: self.map_op(*psi_operation),
                    service: *service,
                    event: mapped_event,
                    result: result.map(|result| self.map_result(result)),
                }
            }
            AbstractOperation::IntegerConstant {
                psi_operation,
                observed,
                result,
                scalar_type,
                value,
            } => AbstractOperation::IntegerConstant {
                psi_operation: self.map_op(*psi_operation),
                observed: observed
                    .as_ref()
                    .map(|argument| self.map_structural_arg(argument)),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                value: *value,
            },
            AbstractOperation::WideIntegerConstant {
                psi_operation,
                result,
                scalar_type,
                limbs,
            } => AbstractOperation::WideIntegerConstant {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                limbs: std::sync::Arc::clone(limbs),
            },
            AbstractOperation::IeeeFloatConstant {
                psi_operation,
                result,
                value,
            } => AbstractOperation::IeeeFloatConstant {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                value: *value,
            },
            AbstractOperation::FloatResultPolicy {
                psi_operation,
                result,
                format,
                policy,
            } => {
                let mut policy = *policy;
                policy.map_operands(&mut |value| self.map_value(value));
                AbstractOperation::FloatResultPolicy {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_value(*result),
                    format: *format,
                    policy,
                }
            }
            AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                psi_operation,
                result,
                format,
                left,
                right,
                addend,
            } => AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                format: *format,
                left: self.map_value(*left),
                right: self.map_value(*right),
                addend: self.map_value(*addend),
            },
            AbstractOperation::IeeeFloatCompare {
                psi_operation,
                result,
                result_type,
                comparison,
                format,
                left,
                right,
            } => AbstractOperation::IeeeFloatCompare {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                comparison: *comparison,
                format: *format,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::BooleanConstant {
                psi_operation,
                result,
                result_type,
                value,
            } => AbstractOperation::BooleanConstant {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                value: *value,
            },
            AbstractOperation::StructuralScalarFieldRead {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_place_and_canonical_path(*source, path);
                AbstractOperation::StructuralScalarFieldRead {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::BooleanNot {
                psi_operation,
                result,
                result_type,
                operand,
            } => AbstractOperation::BooleanNot {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::BooleanEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::BooleanEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerLessThan {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerLessThan {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerLessOrEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerLessOrEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseNot {
                psi_operation,
                result,
                scalar_type,
                operand,
            } => AbstractOperation::IntegerBitwiseNot {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerBitOp {
                psi_operation,
                result,
                scalar_type,
                operation,
                operand,
            } => AbstractOperation::IntegerBitOp {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                operation: *operation,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerWiden {
                psi_operation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::IntegerWiden {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerExactCast {
                psi_operation,
                obligation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::IntegerExactCast {
                psi_operation: self.map_op(*psi_operation),
                obligation: *obligation,
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::ScalarRepresentationView {
                psi_operation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::ScalarRepresentationView {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::ScalarSelect {
                psi_operation,
                result,
                condition,
                when_true,
                when_false,
            } => AbstractOperation::ScalarSelect {
                psi_operation: self.map_op(*psi_operation),
                result: abstract_operations::AbstractResult {
                    value: self.map_value(result.value),
                    scalar_type: result.scalar_type,
                },
                condition: self.map_value(*condition),
                when_true: self.map_value(*when_true),
                when_false: self.map_value(*when_false),
            },
            AbstractOperation::ScalarClassify {
                psi_operation,
                result,
                value,
            } => AbstractOperation::ScalarClassify {
                psi_operation: self.map_op(*psi_operation),
                result: abstract_operations::AbstractResult {
                    value: self.map_value(result.value),
                    scalar_type: result.scalar_type,
                },
                value: self.map_value(*value),
            },
            AbstractOperation::ScalarDeclassify {
                psi_operation,
                result,
                value,
            } => AbstractOperation::ScalarDeclassify {
                psi_operation: self.map_op(*psi_operation),
                result: abstract_operations::AbstractResult {
                    value: self.map_value(result.value),
                    scalar_type: result.scalar_type,
                },
                value: self.map_value(*value),
            },
            AbstractOperation::IntegerBitwiseAnd {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseAnd {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseOr {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseOr {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseXor {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseXor {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerShift {
                psi_operation,
                result,
                value_type,
                count_type,
                policy,
                direction,
                value,
                count,
            } => AbstractOperation::IntegerShift {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                value_type: *value_type,
                count_type: *count_type,
                policy: *policy,
                direction: *direction,
                value: self.map_value(*value),
                count: self.map_value(*count),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation,
                result,
                scalar_type,
                arithmetic,
                left,
                right,
            } => AbstractOperation::IntegerArithmetic {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                arithmetic: *arithmetic,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::TrappingInteger {
                psi_operation,
                result,
                scalar_type,
                operand_type,
                operation,
            } => {
                let mapped_op = match *operation {
                    TrappingIntegerOperation::Add { left, right } => {
                        TrappingIntegerOperation::Add {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Subtract { left, right } => {
                        TrappingIntegerOperation::Subtract {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Multiply { left, right } => {
                        TrappingIntegerOperation::Multiply {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Divide { left, right } => {
                        TrappingIntegerOperation::Divide {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Remainder { left, right } => {
                        TrappingIntegerOperation::Remainder {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::ShiftLeft { value, count } => {
                        TrappingIntegerOperation::ShiftLeft {
                            value: self.map_value(value),
                            count: self.map_value(count),
                        }
                    }
                    TrappingIntegerOperation::ShiftRight { value, count } => {
                        TrappingIntegerOperation::ShiftRight {
                            value: self.map_value(value),
                            count: self.map_value(count),
                        }
                    }
                    TrappingIntegerOperation::Convert { operand } => {
                        TrappingIntegerOperation::Convert {
                            operand: self.map_value(operand),
                        }
                    }
                };
                AbstractOperation::TrappingInteger {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_value(*result),
                    scalar_type: *scalar_type,
                    operand_type: *operand_type,
                    operation: mapped_op,
                }
            }
            AbstractOperation::Jump {
                psi_edge,
                target,
                bindings,
                structural_bindings,
                cleanup_actions,
            } => AbstractOperation::Jump {
                psi_edge: self.map_edge(*psi_edge),
                target: self.map_block(*target),
                bindings: self.map_bindings(bindings),
                structural_bindings: self.map_structural_bindings(structural_bindings),
                cleanup_actions: self.map_cleanup_actions(cleanup_actions),
            },
            AbstractOperation::Conditional {
                condition,
                when_true,
                when_false,
            } => AbstractOperation::Conditional {
                condition: self.map_value(*condition),
                when_true: self.map_successor(when_true),
                when_false: self.map_successor(when_false),
            },
            AbstractOperation::StructuralCase {
                psi_block,
                source,
                path,
                cases,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralCase {
                    psi_block: self.map_block(*psi_block),
                    source,
                    path,
                    cases: cases
                        .iter()
                        .map(|case_edge| AbstractStructuralCaseSuccessor {
                            psi_edge: self.map_edge(case_edge.psi_edge),
                            target: self.map_block(case_edge.target),
                            case: case_edge.case,
                            payloads: case_edge
                                .payloads
                                .iter()
                                .map(|parameter| {
                                    let mut out = *parameter;
                                    out.parameter = self.map_value(parameter.parameter);
                                    out
                                })
                                .collect(),
                            structural_bindings: self
                                .map_structural_bindings(&case_edge.structural_bindings),
                            cleanup_actions: self.map_cleanup_actions(&case_edge.cleanup_actions),
                        })
                        .collect(),
                }
            }
            AbstractOperation::EstablishAccessReference {
                psi_operation,
                result,
                source,
                correspondence,
            } => AbstractOperation::EstablishAccessReference {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                correspondence: correspondence.clone(),
            },
            AbstractOperation::BoundaryCall {
                psi_operation,
                boundary,
                arguments,
                structural_arguments,
                result: AbstractBoundaryResult::Structural(result),
                suspension_crossing: None,
                completion_claim_sources,
                completion_receipts,
            } => AbstractOperation::BoundaryCall {
                psi_operation: self.map_op(*psi_operation),
                boundary: *boundary,
                arguments: arguments
                    .iter()
                    .map(|argument| self.map_value(*argument))
                    .collect(),
                structural_arguments: structural_arguments
                    .iter()
                    .map(|argument| self.map_structural_arg(argument))
                    .collect(),
                result: AbstractBoundaryResult::Structural(self.map_op_result(result)),
                suspension_crossing: None,
                completion_claim_sources: completion_claim_sources.clone(),
                completion_receipts: completion_receipts.clone(),
            },
            AbstractOperation::BorrowAt {
                psi_operation,
                result,
                address,
                element_count,
            } => AbstractOperation::BorrowAt {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                address: self.map_value(*address),
                element_count: element_count.map(|value| self.map_value(value)),
            },
            AbstractOperation::UpgradeMutability {
                psi_operation,
                result,
                source,
            } => AbstractOperation::UpgradeMutability {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::EstablishReference {
                psi_operation,
                result,
                source,
                storage,
            } => AbstractOperation::EstablishReference {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                storage: storage.map(|mut view| {
                    view.byte_offset = self.map_value(view.byte_offset);
                    if let Some((ref mut window_end, _)) = view.window_end {
                        *window_end = self.map_value(*window_end);
                    }
                    view
                }),
            },
            AbstractOperation::ReleaseReference {
                psi_operation,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::ReleaseReference {
                    psi_operation: self.map_op(*psi_operation),
                    source,
                    path,
                }
            }
            AbstractOperation::EliminateEmpty {
                psi_edge,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::EliminateEmpty {
                    psi_edge: self.map_edge(*psi_edge),
                    source,
                    path,
                }
            }
            AbstractOperation::InvokeNoNormal {
                psi_edge,
                callee,
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            } => AbstractOperation::InvokeNoNormal {
                psi_edge: self.map_edge(*psi_edge),
                callee: *callee,
                arguments: arguments
                    .iter()
                    .map(|value| self.map_value(*value))
                    .collect(),
                structural_arguments: structural_arguments
                    .iter()
                    .map(|argument| self.map_structural_arg(argument))
                    .collect(),
                claim_transfers: claim_transfers.clone(),
                requirement_obligations: requirement_obligations.clone(),
                crash_continuations: crash_continuations.clone(),
            },
            AbstractOperation::Crash {
                psi_edge,
                cause,
                site_guard,
                frontier_lower_bound,
            } => AbstractOperation::Crash {
                psi_edge: self.map_edge(*psi_edge),
                cause: *cause,
                site_guard: site_guard.clone(),
                frontier_lower_bound: frontier_lower_bound.clone(),
            },
            AbstractOperation::Return { .. }
            | AbstractOperation::ReturnUnit { .. }
            | AbstractOperation::ReturnStructural { .. }
            | AbstractOperation::EstablishActivationClaim { .. }
            | AbstractOperation::ReleaseActivationClaim { .. }
            | AbstractOperation::SplitActivationClaim { .. }
            | AbstractOperation::MergeActivationClaim { .. }
            | AbstractOperation::EstablishNativeCodeLayout { .. }
            | AbstractOperation::ActivateTaskRegister { .. }
            | AbstractOperation::ReloadSegmentDescriptors { .. }
            | AbstractOperation::ReadSegmentSelector { .. }
            | AbstractOperation::ReadTaskRegister { .. }
            | AbstractOperation::GlobalDescriptorTable { .. }
            | AbstractOperation::FxState { .. }
            | AbstractOperation::BoundaryCall { .. }
            | AbstractOperation::PortWrite { .. }
            | AbstractOperation::ExternalCompletion { .. }
            | AbstractOperation::PrivilegeExit { .. } => {
                unreachable!("return or disallowed operation reached map_operation")
            }
        }
    }
}
