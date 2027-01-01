// Dominator-scoped global value numbering and dead pure-scalar elimination.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum GvnOperand {
    Value(ValueId),
    Bool(bool),
    Int(ScalarType, IntegerValue),
}

pub(super) fn gvn_operand_ord_key(operand: GvnOperand) -> (u8, u64, u128) {
    match operand {
        GvnOperand::Value(id) => (0, id.get(), 0),
        GvnOperand::Bool(value) => (1, u64::from(value), 0),
        GvnOperand::Int(_, IntegerValue::Unsigned(value)) => (2, 0, value),
        GvnOperand::Int(_, IntegerValue::Signed(value)) => (3, 0, value as u128),
    }
}

pub(super) fn ordered_pair(left: GvnOperand, right: GvnOperand) -> (GvnOperand, GvnOperand) {
    if gvn_operand_ord_key(left) <= gvn_operand_ord_key(right) {
        (left, right)
    } else {
        (right, left)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum PureExprKey {
    BooleanConstant(bool),
    IntegerConstant(IntegerValue),
    BooleanNot(GvnOperand),
    BooleanEqual(GvnOperand, GvnOperand),
    IntegerEqual(GvnOperand, GvnOperand),
    IntegerLessThan(GvnOperand, GvnOperand),
    IntegerLessOrEqual(GvnOperand, GvnOperand),
    IntegerBitwiseNot(GvnOperand),
    IntegerBitOp(semantic_vocabulary::ScalarBitOperation, GvnOperand),
    IntegerBitwiseAnd(GvnOperand, GvnOperand),
    IntegerBitwiseOr(GvnOperand, GvnOperand),
    IntegerBitwiseXor(GvnOperand, GvnOperand),
    IntegerWiden(GvnOperand),
    ScalarRepresentationView(GvnOperand),
    WrappingIntegerAdd(GvnOperand, GvnOperand),
    WrappingIntegerSubtract(GvnOperand, GvnOperand),
    WrappingIntegerMultiply(GvnOperand, GvnOperand),
    WrappingIntegerShiftLeft(GvnOperand, GvnOperand),
    WrappingIntegerShiftRight(GvnOperand, GvnOperand),
    SaturatingIntegerAdd(GvnOperand, GvnOperand),
    SaturatingIntegerSubtract(GvnOperand, GvnOperand),
    SaturatingIntegerMultiply(GvnOperand, GvnOperand),
}

impl PureExprKey {
    fn is_constant(self) -> bool {
        matches!(self, Self::BooleanConstant(_) | Self::IntegerConstant(_))
    }
}

pub(super) fn pure_expr_key(
    kind: &OperationKind,
    resolve: impl Fn(ValueId) -> GvnOperand,
) -> Option<PureExprKey> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { value } => PureExprKey::BooleanConstant(value),
        Op::IntegerConstant { value } => PureExprKey::IntegerConstant(value),
        Op::BooleanNot { operand } => PureExprKey::BooleanNot(resolve(operand)),
        Op::BooleanEqual { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::BooleanEqual(first, second)
        }
        Op::IntegerEqual { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerEqual(first, second)
        }
        Op::IntegerLessThan { left, right } => {
            PureExprKey::IntegerLessThan(resolve(left), resolve(right))
        }
        Op::IntegerLessOrEqual { left, right } => {
            PureExprKey::IntegerLessOrEqual(resolve(left), resolve(right))
        }
        Op::IntegerBitwiseNot { operand } => PureExprKey::IntegerBitwiseNot(resolve(operand)),
        Op::IntegerBitOp { operation, operand } => {
            PureExprKey::IntegerBitOp(operation, resolve(operand))
        }
        Op::IntegerBitwiseAnd { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseAnd(first, second)
        }
        Op::IntegerBitwiseOr { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseOr(first, second)
        }
        Op::IntegerBitwiseXor { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseXor(first, second)
        }
        Op::IntegerWiden { operand } => PureExprKey::IntegerWiden(resolve(operand)),
        Op::ScalarRepresentationView {
            operand,
            landing_obligation: None,
        } => PureExprKey::ScalarRepresentationView(resolve(operand)),
        Op::WrappingIntegerAdd { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::WrappingIntegerAdd(first, second)
        }
        Op::WrappingIntegerSubtract { left, right } => {
            PureExprKey::WrappingIntegerSubtract(resolve(left), resolve(right))
        }
        Op::WrappingIntegerMultiply { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::WrappingIntegerMultiply(first, second)
        }
        Op::WrappingIntegerShiftLeft { value, count } => {
            PureExprKey::WrappingIntegerShiftLeft(resolve(value), resolve(count))
        }
        Op::WrappingIntegerShiftRight { value, count } => {
            PureExprKey::WrappingIntegerShiftRight(resolve(value), resolve(count))
        }
        Op::SaturatingIntegerAdd { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::SaturatingIntegerAdd(first, second)
        }
        Op::SaturatingIntegerSubtract { left, right } => {
            PureExprKey::SaturatingIntegerSubtract(resolve(left), resolve(right))
        }
        Op::SaturatingIntegerMultiply { left, right } => {
            let (first, second) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::SaturatingIntegerMultiply(first, second)
        }
        Op::CpuSupports { .. }
        | Op::ActivateTaskRegister { .. }
        | Op::PackedIntegerUnary { .. }
        | Op::PackedIntegerBinary { .. }
        | Op::PackedIntegerTernary { .. }
        | Op::PackedFloatUnary { .. }
        | Op::PackedFloatBinary { .. }
        | Op::PackedFloatTernary { .. }
        | Op::ReadTaskRegister { .. }
        | Op::ReloadSegmentDescriptors { .. }
        | Op::ReadSegmentSelector { .. }
        | Op::ReadScalarApplication { .. }
        | Op::EstablishNativeCodeLayout { .. }
        | Op::MachineAddress { .. }
        | Op::BorrowAt { .. }
        | Op::UpgradeMutability { .. }
        | Op::StorageAddress { .. }
        | Op::StorageAlignment { .. }
        | Op::FixedArrayLength { .. }
        | Op::GlobalDescriptorTable { .. }
        | Op::FxState { .. }
        | Op::EstablishAccessReference { .. }
        | Op::EstablishReference { .. }
        | Op::ReleaseReference { .. }
        | Op::EstablishScalarArray { .. }
        | Op::EstablishActivationClaim { .. }
        | Op::ReleaseActivationClaim { .. }
        | Op::SplitActivationClaim { .. }
        | Op::MergeActivationClaim { .. }
        | Op::EstablishStructuralArray { .. }
        | Op::EstablishZeroedStructural { .. }
        | Op::EstablishStructuralLocal { .. }
        | Op::EstablishPrimitiveLocal { .. }
        | Op::PrimitiveScalarRead { .. }
        | Op::StructuralByteSequenceFieldLength { .. }
        | Op::StructuralByteSequenceFieldByteStore { .. }
        | Op::WriteOnlyPrimitiveStore { .. }
        | Op::ByteSequenceStore { .. }
        | Op::StructuralByteSequenceFieldStore { .. }
        | Op::StructuralByteViewFieldStore { .. }
        | Op::StructuralByteSequenceFieldRead { .. }
        | Op::StructuralScalarFieldStore { .. }
        | Op::MoveStructuralField { .. }
        | Op::StoreStructuralField { .. }
        | Op::EstablishScalarCase { .. }
        | Op::EstablishStructuralCase { .. }
        | Op::StructuralCaseMembership { .. }
        | Op::MoveStructuralValue { .. }
        | Op::DecomposeStructuralValue { .. }
        | Op::TransformContent { .. }
        | Op::StructuralLeafCopy { .. }
        | Op::StructuralCaseLeafCopy { .. }
        | Op::EstablishByteSequenceConcatenation { .. }
        | Op::EstablishByteSequenceLiteral { .. }
        | Op::ByteSequenceLength { .. }
        | Op::ByteSequenceRead { .. }
        | Op::ByteSequenceWrite { .. }
        | Op::ByteSequenceSubslice { .. }
        | Op::ByteSequencePredicate { .. }
        | Op::ByteSequenceEqual { .. }
        | Op::EstablishElementView { .. }
        | Op::EstablishMutableElementView { .. }
        | Op::ElementViewLength { .. }
        | Op::ElementViewRead { .. }
        | Op::ElementViewSubslice { .. }
        | Op::ElementViewFixedArray { .. }
        | Op::ElementViewWrite { .. }
        | Op::EstablishTrivialAffineLocal { .. }
        | Op::EstablishRecord { .. }
        | Op::SelectMachine { .. }
        | Op::CallMachine { .. }
        | Op::Call { .. }
        | Op::CallUnit { .. }
        | Op::CallStructuralScalar { .. }
        | Op::CallStructural { .. }
        | Op::CallStructuralWithScalarArguments { .. }
        | Op::BoundaryCall { .. }
        | Op::PortWrite { .. }
        | Op::RegisterAccess { .. }
        | Op::IeeeFloatConstant { .. }
        | Op::FloatResultPolicy { .. }
        | Op::IeeeFloatCompare { .. }
        | Op::ScalarRepresentationView { .. }
        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Op::ScalarStructuralField { .. }
        | Op::IntegerExactCast { .. }
        | Op::ExactIntegerShiftLeft { .. }
        | Op::ExactIntegerShiftRight { .. }
        | Op::ExactIntegerAdd { .. }
        | Op::ExactIntegerSubtract { .. }
        | Op::ExactIntegerMultiply { .. }
        | Op::ExactIntegerDivide { .. }
        | Op::ExactIntegerRemainder { .. }
        | Op::WrappingIntegerDivide { .. }
        | Op::WrappingIntegerRemainder { .. }
        | Op::SaturatingIntegerDivide { .. }
        | Op::SaturatingIntegerRemainder { .. }
        | Op::TrappingInteger { .. }
        | Op::AtomicAccess { .. }
        | Op::ScalarSelect { .. }
        | Op::ScalarClassify { .. }
        | Op::ScalarDeclassify { .. }
        | Op::ReclassifyStorage { .. }
        | Op::AtomicFence { .. } => return None,
    })
}

/// Deduplicates identical pure, check-free scalar expressions across the
/// dominator tree by forwarding dominated duplicates to the dominating value.
/// Bare constants stay block-local so live ranges do not stretch across loops.
#[cfg(test)]
pub(super) fn number_global_values(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let qualification_values = qualification_values_for_machine(machine.id, scalar_qualifications);
    let mut protected = LazyProtectedValues::new(&qualification_values);
    let mut snapshot = LazyMachineSnapshot::default();
    number_global_values_lazy(machine, tables, &mut protected, &mut snapshot);
}

pub(super) fn number_global_values_lazy(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    let mut const_operands: IdTable<ValueId, Option<GvnOperand>> =
        runtime_value_table(machine, tables, None);
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO {
                continue;
            }
            let literal = match operation.kind {
                OperationKind::BooleanConstant { value } => Some(GvnOperand::Bool(value)),
                OperationKind::IntegerConstant { value } => {
                    Some(GvnOperand::Int(result.scalar_type, value))
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let (Some(literal), Some(slot)) = (literal, const_operands.get_mut(result.id)) {
                *slot = Some(literal);
            }
        }
    }

    let mut aliases: IdTable<ValueId, Option<ValueId>> = runtime_value_table(machine, tables, None);
    let mut has_aliases = false;
    let mut seen = CseMap::default();
    let mut local_consts = CseMap::default();
    let mut inserted: Vec<(PureExprKey, QualifiedScalarType)> = Vec::new();

    let process_block = |block: &Block,
                         machine_ref: &TerminalMachine,
                         protected_cache: &mut LazyProtectedValues<'_>,
                         seen: &mut CseMap,
                         local_consts: &mut CseMap,
                         inserted: &mut Vec<(PureExprKey, QualifiedScalarType)>,
                         aliases: &mut IdTable<ValueId, Option<ValueId>>,
                         has_aliases: &mut bool| {
        local_consts.clear();
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO {
                continue;
            }
            let Some(key) = pure_expr_key(&operation.kind, |id| {
                let resolved = resolve_alias(id, aliases);
                const_operands
                    .get(resolved)
                    .copied()
                    .flatten()
                    .unwrap_or(GvnOperand::Value(resolved))
            }) else {
                continue;
            };
            let entry = (key, result.value_type());
            if key.is_constant() {
                if let Some(&earlier) = local_consts.get(&entry) {
                    if !protected_cache.get(machine_ref, tables).contains(result.id)
                        && let Some(slot) = aliases.get_mut(result.id)
                    {
                        *slot = Some(earlier);
                        *has_aliases = true;
                    }
                } else {
                    local_consts.insert(entry, result.id);
                }
            } else if let Some(&earlier) = seen.get(&entry) {
                if !protected_cache.get(machine_ref, tables).contains(result.id)
                    && let Some(slot) = aliases.get_mut(result.id)
                {
                    *slot = Some(earlier);
                    *has_aliases = true;
                }
            } else {
                seen.insert(entry, result.id);
                inserted.push(entry);
            }
        }
    };

    if let Ok(graph) = crate::Graph::new(machine.id, machine, tables) {
        let block_count = machine.blocks.len();
        let mut child_counts = vec![0usize; block_count];
        let mut dom_edges: Vec<(usize, BlockId)> = Vec::with_capacity(block_count);
        for block in &machine.blocks {
            if block.id == machine.entry {
                continue;
            }
            if let Ok(Some(idom)) = graph.immediate_dominator(block.id) {
                let parent_slot = block_index(idom);
                child_counts[parent_slot] += 1;
                dom_edges.push((parent_slot, block.id));
            }
        }
        let mut dom_child_offsets = Vec::with_capacity(block_count + 1);
        let mut total_children = 0usize;
        dom_child_offsets.push(0);
        for &count in &child_counts {
            total_children += count;
            dom_child_offsets.push(total_children);
        }
        let mut dom_child_blocks = vec![machine.entry; total_children];
        child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
        for (parent_slot, child_block) in dom_edges {
            let cursor = child_counts[parent_slot];
            dom_child_blocks[cursor] = child_block;
            child_counts[parent_slot] = cursor + 1;
        }
        enum Visit {
            Enter(BlockId),
            Leave(usize),
        }
        let mut stack = vec![Visit::Enter(machine.entry)];
        while let Some(step) = stack.pop() {
            match step {
                Visit::Enter(block_id) => {
                    let mark = inserted.len();
                    stack.push(Visit::Leave(mark));
                    let slot = block_index(block_id);
                    process_block(
                        &machine.blocks[slot],
                        machine,
                        protected_cache,
                        &mut seen,
                        &mut local_consts,
                        &mut inserted,
                        &mut aliases,
                        &mut has_aliases,
                    );
                    for &child in dom_child_blocks
                        [dom_child_offsets[slot]..dom_child_offsets[slot + 1]]
                        .iter()
                        .rev()
                    {
                        stack.push(Visit::Enter(child));
                    }
                }
                Visit::Leave(mark) => {
                    while inserted.len() > mark {
                        if let Some(entry) = inserted.pop() {
                            seen.remove(&entry);
                        }
                    }
                }
            }
        }
    } else {
        for block in &machine.blocks {
            seen.clear();
            inserted.clear();
            process_block(
                block,
                machine,
                protected_cache,
                &mut seen,
                &mut local_consts,
                &mut inserted,
                &mut aliases,
                &mut has_aliases,
            );
        }
    }
    apply_substitutions_lazy(machine, &aliases, has_aliases, snapshot);
}

pub(super) fn is_dead_eliminable_pure_scalar(kind: &OperationKind) -> bool {
    pure_expr_key(kind, GvnOperand::Value).is_some()
        && !matches!(
            kind,
            OperationKind::BooleanConstant { .. } | OperationKind::IntegerConstant { .. }
        )
}

/// Replaces unused pure, check-free, non-constant scalar ops with a zero
/// constant of the same type (to fixed point) in O(Ops) via a use-count
/// worklist, preserving `ValueId` and source sites.
#[cfg(test)]
pub(super) fn eliminate_dead_pure_scalars(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let qualification_values = qualification_values_for_machine(machine.id, scalar_qualifications);
    let mut protected = LazyProtectedValues::new(&qualification_values);
    let mut snapshot = LazyMachineSnapshot::default();
    eliminate_dead_pure_scalars_lazy(machine, tables, &mut protected, &mut snapshot);
}

pub(super) fn eliminate_dead_pure_scalars_lazy(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    let mut use_counts: IdTable<ValueId, u32> = runtime_value_table(machine, tables, 0u32);
    let mut eliminable_defs: IdTable<ValueId, Option<(usize, usize)>> =
        runtime_value_table(machine, tables, None);

    for (block_position, block) in machine.blocks.iter_mut().enumerate() {
        for (operation_position, operation) in block.operations.iter_mut().enumerate() {
            operation.kind.map_scalar_uses(&mut |id| {
                if let Some(count) = use_counts.get_mut(id) {
                    *count = count.saturating_add(1);
                }
                id
            });
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications == ScalarQualificationSetId::ZERO
                && result.secrecy.is_public()
                && is_dead_eliminable_pure_scalar(&operation.kind)
                && zero_constant(result.scalar_type).is_some()
                && let Some(slot) = eliminable_defs.get_mut(result.id)
            {
                *slot = Some((block_position, operation_position));
            }
        }
        block.terminator.visit_scalar_uses(&mut |id| {
            if let Some(count) = use_counts.get_mut(id) {
                *count = count.saturating_add(1);
            }
        });
    }

    let mut worklist = Vec::new();
    for (value_id, def_site) in eliminable_defs.iter() {
        if def_site.is_some() && use_counts.get(value_id).copied().unwrap_or(0) == 0 {
            worklist.push(value_id);
        }
    }
    if worklist.is_empty() {
        return;
    }
    let protected = protected_cache.get(machine, tables);
    worklist.retain(|&value_id| !protected.contains(value_id));
    if worklist.is_empty() {
        return;
    }
    for (id, count) in use_counts.iter_mut() {
        if protected.contains(id) {
            *count = count.saturating_add(1);
        }
    }

    snapshot.ensure_machine(machine);
    while let Some(value_id) = worklist.pop() {
        let Some((block_position, operation_position)) =
            eliminable_defs.get_mut(value_id).and_then(Option::take)
        else {
            continue;
        };
        let operation = &mut machine.blocks[block_position].operations[operation_position];
        let Some(result) = operation.result.scalar() else {
            continue;
        };
        let Some(replacement) = zero_constant(result.scalar_type) else {
            continue;
        };
        operation.kind.map_scalar_uses(&mut |operand_id| {
            if let Some(count) = use_counts.get_mut(operand_id)
                && *count > 0
            {
                *count -= 1;
                if *count == 0 && eliminable_defs.get(operand_id).copied().flatten().is_some() {
                    worklist.push(operand_id);
                }
            }
            operand_id
        });
        operation.kind = replacement;
    }
}
