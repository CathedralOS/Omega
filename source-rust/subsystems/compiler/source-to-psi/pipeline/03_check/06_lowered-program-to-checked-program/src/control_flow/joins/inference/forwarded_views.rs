// Forwarded view root worklist, formal extent snapshots, and arrival tracking.

use super::*;

pub(super) fn propagate_edge_view_root(source_root: ViewRoot, edge_exact: bool) -> ViewRoot {
    match source_root {
        ViewRoot::Formal { place, exact } => ViewRoot::Formal {
            place,
            exact: exact && edge_exact,
        },
        other @ ViewRoot::Unknown | other @ ViewRoot::None => other,
    }
}

pub(super) fn merge_view_root(current_root: ViewRoot, incoming_root: ViewRoot) -> ViewRoot {
    match (current_root, incoming_root) {
        (_, ViewRoot::None) | (ViewRoot::None, _) => ViewRoot::None,
        (current, ViewRoot::Unknown) => current,
        (ViewRoot::Unknown, formal) => formal,
        (
            ViewRoot::Formal {
                place: left,
                exact: left_exact,
            },
            ViewRoot::Formal {
                place: right,
                exact: right_exact,
            },
        ) if left == right => ViewRoot::Formal {
            place: left,
            exact: left_exact && right_exact,
        },
        _ => ViewRoot::None,
    }
}

pub(super) fn solve_forwarded_view_roots_worklist(
    roots: &mut [Option<ViewRoot>],
    dep_edges: &mut Vec<(usize, usize, bool)>,
) {
    let place_count = roots.len();
    if place_count == 0 || dep_edges.is_empty() {
        return;
    }
    dep_edges.sort_unstable();
    dep_edges.dedup();
    let mut offsets = vec![0usize; place_count + 1];
    for &(source_slot, _, _) in dep_edges.iter() {
        offsets[source_slot + 1] += 1;
    }
    for slot in 0..place_count {
        offsets[slot + 1] += offsets[slot];
    }
    let targets: Vec<(usize, bool)> = dep_edges
        .iter()
        .map(|&(_, target_slot, edge_exact)| (target_slot, edge_exact))
        .collect();

    let mut in_worklist = crate::storage::places::InlineBitset::new();
    let mut worklist = Vec::with_capacity(place_count);
    for (slot, root) in roots.iter().enumerate() {
        if matches!(root, Some(ViewRoot::Formal { .. } | ViewRoot::None)) {
            in_worklist.insert(slot);
            worklist.push(slot);
        }
    }
    while let Some(source_slot) = worklist.pop() {
        in_worklist.remove(source_slot);
        let Some(source_root) = roots[source_slot] else {
            continue;
        };
        let edge_start = offsets[source_slot];
        let edge_end = offsets[source_slot + 1];
        for &(target_slot, edge_exact) in &targets[edge_start..edge_end] {
            let Some(current_root) = roots[target_slot] else {
                continue;
            };
            let incoming_root = propagate_edge_view_root(source_root, edge_exact);
            let next_root = merge_view_root(current_root, incoming_root);
            if next_root != current_root {
                roots[target_slot] = Some(next_root);
                if in_worklist.insert(target_slot) {
                    worklist.push(target_slot);
                }
            }
        }
    }
}

impl ForwardedViewRoots {
    pub(super) fn slot(
        machine: &TerminalMachine,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<usize> {
        usize::try_from(place.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < machine.structural_places.len())
    }

    pub(super) fn is_view(
        module: &terminal_psi::TerminalModule,
        type_id: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        module.structural_type(type_id).is_some_and(|type_id| {
            matches!(
                type_id.shape,
                terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
            )
        })
    }

    pub(super) fn compute(
        module: &terminal_psi::TerminalModule,
        machine: &TerminalMachine,
    ) -> Self {
        use semantic_vocabulary::PlaceId;
        let has_view_parameter = machine.blocks.iter().any(|block| {
            block
                .structural_parameters
                .iter()
                .any(|param| Self::is_view(module, param.structural_type))
        });
        if !has_view_parameter {
            return Self { roots: Vec::new() };
        }
        // Mark every view-typed block parameter and descriptor result first so
        // arrivals can stream directly into `roots` and `dep_edges` without an
        // intermediate `Vec<Option<Vec<...>>>` per structural place.
        let mut roots: Vec<Option<ViewRoot>> = vec![None; machine.structural_places.len()];
        for block in &machine.blocks {
            for param in &block.structural_parameters {
                if Self::is_view(module, param.structural_type)
                    && let Some(at) = Self::slot(machine, param.place)
                {
                    roots[at] = Some(ViewRoot::Unknown);
                }
            }
            for operation in &block.operations {
                let is_view_forward = matches!(
                    operation.kind,
                    terminal_psi::OperationKind::StructuralLeafCopy { .. }
                        | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                        | terminal_psi::OperationKind::ElementViewSubslice { .. }
                );
                if is_view_forward
                    && let Some(result) = operation.result.as_structural()
                    && Self::is_view(module, result.structural_type)
                    && let Some(at) = Self::slot(machine, result.place)
                {
                    roots[at] = Some(ViewRoot::Unknown);
                }
            }
        }
        let mut has_arrival = crate::storage::places::InlineBitset::new();
        let mut dep_edges: Vec<(usize, usize, bool)> = Vec::new();
        let slot_of = |place: PlaceId| Self::slot(machine, place);
        let is_formal = |place: PlaceId| machine.signature_structural_parameter(place).is_some();

        // Whole copies preserve length; whole subslices keep `len <= source.len`.
        for block in &machine.blocks {
            for operation in &block.operations {
                let incoming = match &operation.kind {
                    terminal_psi::OperationKind::StructuralLeafCopy { source, path } => {
                        Some(path.is_empty().then_some((*source, true)))
                    }
                    terminal_psi::OperationKind::ByteSequenceSubslice { source, .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { source, .. } => {
                        Some(source.path.is_empty().then_some((source.place, false)))
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::ScalarSelect { .. }
                    | terminal_psi::OperationKind::ScalarClassify { .. }
                    | terminal_psi::OperationKind::ScalarDeclassify { .. }
                    | terminal_psi::OperationKind::ReclassifyStorage { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => None,
                };
                if let Some(edge) = incoming
                    && let Some(result) = operation.result.as_structural()
                    && Self::is_view(module, result.structural_type)
                    && let Some(at) = Self::slot(machine, result.place)
                {
                    record_forwarded_view_arrival(
                        at,
                        edge,
                        &mut roots,
                        &mut has_arrival,
                        &mut dep_edges,
                        slot_of,
                        is_formal,
                    );
                }
            }
        }
        for block in &machine.blocks {
            let mut record = |target: BlockId, actuals: &[terminal_psi::StructuralArgument]| {
                let Some(destination) = machine.block(&target) else {
                    return;
                };
                for (param, actual) in destination.structural_parameters.iter().zip(actuals) {
                    if let Some(at) = Self::slot(machine, param.place) {
                        record_forwarded_view_arrival(
                            at,
                            actual.path.is_empty().then_some((actual.place, true)),
                            &mut roots,
                            &mut has_arrival,
                            &mut dep_edges,
                            slot_of,
                            is_formal,
                        );
                    }
                }
                for param in destination.structural_parameters.iter().skip(actuals.len()) {
                    if let Some(at) = Self::slot(machine, param.place) {
                        record_forwarded_view_arrival(
                            at,
                            None,
                            &mut roots,
                            &mut has_arrival,
                            &mut dep_edges,
                            slot_of,
                            is_formal,
                        );
                    }
                }
            };
            match &block.terminator {
                terminal_psi::Terminator::Jump {
                    target,
                    structural_arguments,
                    ..
                } => record(*target, structural_arguments),
                terminal_psi::Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    record(when_true.target, &when_true.structural_arguments);
                    record(when_false.target, &when_false.structural_arguments);
                }
                terminal_psi::Terminator::StructuralCase { cases, .. } => {
                    // Dispatch arms carry no arrival-invariant check, so mark their
                    // structural parameters unknown rather than forwarding past them.
                    for case in cases {
                        record(case.target, &[]);
                    }
                }
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => {}
            }
        }
        // Optimistic fixpoint via O(P + E) CSR worklist: a parameter keeps the
        // one formal all of its arrivals lead to; any mismatch, projection or
        // unknown source clears it.
        finalize_unreached_view_roots(&mut roots, &has_arrival);
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);
        Self { roots }
    }

    pub(super) fn root(
        &self,
        machine: &TerminalMachine,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<ViewRoot> {
        if machine.signature_structural_parameter(place).is_some() {
            return Some(ViewRoot::Formal { place, exact: true });
        }
        Self::slot(machine, place).and_then(|at| self.roots.get(at).copied().flatten())
    }

    pub(super) fn extents_for(
        &self,
        machine: &TerminalMachine,
        tables: &MachineTables,
        join: &terminal_psi::Block,
        snapshots: &[(ValueId, ScalarType)],
    ) -> Vec<Proposition> {
        if self.roots.is_empty() || join.structural_parameters.is_empty() {
            return Vec::new();
        }
        // The parameter's length is named by its entry snapshot, the value its
        // `requires` and its reads see; each arrival rebinds it to the length
        // that edge passes.
        let snapshot = |param: semantic_vocabulary::PlaceId| {
            snapshots.iter().find_map(|(value, scalar_type)| {
                let row = tables.values.get(*value)?;
                let terminal_check_tables::values::ValueOrigin::StorageContent {
                    place,
                    after: None,
                } = row.origin
                else {
                    return None;
                };
                use terminal_check_tables::bindings::{PlaceOrigin, Segment};
                let PlaceOrigin::Projection {
                    parent,
                    segment: Segment::Extent,
                } = tables.places.get(place)?.origin
                else {
                    return None;
                };
                matches!(tables.places.get(parent)?.origin, PlaceOrigin::Root(root) if root == param)
                    .then(|| ScalarTerm::value(*value, *scalar_type))
            })
        };
        // Prefer the formal's entry extent snapshot (which `ensures` observes
        // directly even when the entry block never reads `.length`), falling
        // back to an entry-block length read when no snapshot was demanded.
        let formal_extent = |formal: semantic_vocabulary::PlaceId| {
            formal_extent_snapshot(tables, formal)
                .map(|(value, scalar_type)| ScalarTerm::value(value, scalar_type))
                .or_else(|| {
                    machine
                        .block(&machine.entry)?
                        .operations
                        .iter()
                        .find_map(|operation| match &operation.kind {
                            terminal_psi::OperationKind::ElementViewLength { source }
                            | terminal_psi::OperationKind::ByteSequenceLength { source }
                                if source.place == formal && source.path.is_empty() =>
                            {
                                let result = operation.result.as_scalar()?;
                                Some(ScalarTerm::value(result.id, result.scalar_type))
                            }
                            terminal_psi::OperationKind::CpuSupports { .. }
                            | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                            | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                            | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                            | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                            | terminal_psi::OperationKind::PackedFloatUnary { .. }
                            | terminal_psi::OperationKind::PackedFloatBinary { .. }
                            | terminal_psi::OperationKind::PackedFloatTernary { .. }
                            | terminal_psi::OperationKind::ReadTaskRegister { .. }
                            | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                            | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                            | terminal_psi::OperationKind::ReadScalarApplication { .. }
                            | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                            | terminal_psi::OperationKind::MachineAddress { .. }
                            | terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                            | terminal_psi::OperationKind::StorageAddress { .. }
                            | terminal_psi::OperationKind::StorageAlignment { .. }
                            | terminal_psi::OperationKind::FixedArrayLength { .. }
                            | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                            | terminal_psi::OperationKind::FxState { .. }
                            | terminal_psi::OperationKind::EstablishAccessReference { .. }
                            | terminal_psi::OperationKind::EstablishReference { .. }
                            | terminal_psi::OperationKind::ReleaseReference { .. }
                            | terminal_psi::OperationKind::EstablishScalarArray { .. }
                            | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                            | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                            | terminal_psi::OperationKind::SplitActivationClaim { .. }
                            | terminal_psi::OperationKind::MergeActivationClaim { .. }
                            | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                            | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                            | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                            | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                            | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldLength {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                                ..
                            }
                            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                            | terminal_psi::OperationKind::ByteSequenceStore { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteViewFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldRead {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                            | terminal_psi::OperationKind::MoveStructuralField { .. }
                            | terminal_psi::OperationKind::StoreStructuralField { .. }
                            | terminal_psi::OperationKind::EstablishScalarCase { .. }
                            | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                            | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                            | terminal_psi::OperationKind::MoveStructuralValue { .. }
                            | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                            | terminal_psi::OperationKind::TransformContent { .. }
                            | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                            | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                            | terminal_psi::OperationKind::EstablishByteSequenceConcatenation {
                                ..
                            }
                            | terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                                ..
                            }
                            | terminal_psi::OperationKind::ByteSequenceLength { .. }
                            | terminal_psi::OperationKind::ByteSequenceRead { .. }
                            | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                            | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                            | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                            | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                            | terminal_psi::OperationKind::EstablishElementView { .. }
                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                            | terminal_psi::OperationKind::ElementViewLength { .. }
                            | terminal_psi::OperationKind::ElementViewRead { .. }
                            | terminal_psi::OperationKind::ElementViewSubslice { .. }
                            | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                            | terminal_psi::OperationKind::ElementViewWrite { .. }
                            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                            | terminal_psi::OperationKind::EstablishRecord { .. }
                            | terminal_psi::OperationKind::SelectMachine { .. }
                            | terminal_psi::OperationKind::CallMachine { .. }
                            | terminal_psi::OperationKind::Call { .. }
                            | terminal_psi::OperationKind::CallUnit { .. }
                            | terminal_psi::OperationKind::CallStructuralScalar { .. }
                            | terminal_psi::OperationKind::CallStructural { .. }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                ..
                            }
                            | terminal_psi::OperationKind::BoundaryCall { .. }
                            | terminal_psi::OperationKind::PortWrite { .. }
                            | terminal_psi::OperationKind::RegisterAccess { .. }
                            | terminal_psi::OperationKind::IntegerConstant { .. }
                            | terminal_psi::OperationKind::BooleanConstant { .. }
                            | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                            | terminal_psi::OperationKind::FloatResultPolicy { .. }
                            | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                            | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                            | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                                ..
                            }
                            | terminal_psi::OperationKind::ScalarStructuralField { .. }
                            | terminal_psi::OperationKind::BooleanNot { .. }
                            | terminal_psi::OperationKind::BooleanEqual { .. }
                            | terminal_psi::OperationKind::IntegerEqual { .. }
                            | terminal_psi::OperationKind::IntegerLessThan { .. }
                            | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                            | terminal_psi::OperationKind::IntegerBitOp { .. }
                            | terminal_psi::OperationKind::IntegerWiden { .. }
                            | terminal_psi::OperationKind::IntegerExactCast { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                            | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                            | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                            | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                            | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                            | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                            | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::TrappingInteger { .. }
                            | terminal_psi::OperationKind::AtomicAccess { .. }
                            | terminal_psi::OperationKind::ScalarSelect { .. }
                            | terminal_psi::OperationKind::ScalarClassify { .. }
                            | terminal_psi::OperationKind::ScalarDeclassify { .. }
                            | terminal_psi::OperationKind::ReclassifyStorage { .. }
                            | terminal_psi::OperationKind::AtomicFence { .. } => None,
                        })
                })
        };
        join.structural_parameters
            .iter()
            .filter_map(|param| {
                let root = Self::slot(machine, param.place)
                    .and_then(|at| self.roots.get(at).copied().flatten())?;
                match root {
                    ViewRoot::Formal {
                        place: formal_place,
                        exact,
                    } if formal_place != param.place => {
                        let left = snapshot(param.place)?;
                        let right = formal_extent(formal_place)?;
                        Some(if exact {
                            Proposition::Equal(left, right)
                        } else {
                            Proposition::LessOrEqual(left, right)
                        })
                    }
                    ViewRoot::Unknown | ViewRoot::Formal { .. } | ViewRoot::None => None,
                }
            })
            .collect()
    }
}

pub(super) fn formal_extent_snapshot(
    tables: &MachineTables,
    formal: semantic_vocabulary::PlaceId,
) -> Option<(ValueId, ScalarType)> {
    use terminal_check_tables::bindings::{PlaceOrigin, Segment};
    tables.values.iter().find_map(|(value, row)| {
        let terminal_check_tables::values::ValueOrigin::StorageContent { place, after: None } =
            row.origin
        else {
            return None;
        };
        let PlaceOrigin::Projection {
            parent,
            segment: Segment::Extent,
        } = tables.places.get(place)?.origin
        else {
            return None;
        };
        matches!(tables.places.get(parent)?.origin, PlaceOrigin::Root(root) if root == formal)
            .then_some((value, row.scalar_type))
    })
}

/// Stream one arrival edge for a tracked view place directly into `roots` and
/// `dep_edges`, avoiding an intermediate `Vec<Option<Vec<...>>>` per place.
pub(super) fn record_forwarded_view_arrival(
    place: usize,
    edge: Option<(semantic_vocabulary::PlaceId, bool)>,
    roots: &mut [Option<ViewRoot>],
    has_arrival: &mut crate::storage::places::InlineBitset,
    dep_edges: &mut Vec<(usize, usize, bool)>,
    slot_of: impl Fn(semantic_vocabulary::PlaceId) -> Option<usize>,
    is_formal: impl Fn(semantic_vocabulary::PlaceId) -> bool,
) {
    let Some(current) = roots[place] else {
        return;
    };
    has_arrival.insert(place);
    match edge {
        None => {
            roots[place] = Some(ViewRoot::None);
        }
        Some((actual, edge_exact)) => {
            if let Some(actual_slot) = slot_of(actual)
                && roots[actual_slot].is_some()
            {
                dep_edges.push((actual_slot, place, edge_exact));
            } else if is_formal(actual) {
                roots[place] = Some(merge_view_root(
                    current,
                    ViewRoot::Formal {
                        place: actual,
                        exact: edge_exact,
                    },
                ));
            } else {
                roots[place] = Some(ViewRoot::None);
            }
        }
    }
}

pub(super) fn finalize_unreached_view_roots(
    roots: &mut [Option<ViewRoot>],
    has_arrival: &crate::storage::places::InlineBitset,
) {
    for (slot, root) in roots.iter_mut().enumerate() {
        if root.is_some() && !has_arrival.contains(slot) {
            *root = Some(ViewRoot::None);
        }
    }
}
