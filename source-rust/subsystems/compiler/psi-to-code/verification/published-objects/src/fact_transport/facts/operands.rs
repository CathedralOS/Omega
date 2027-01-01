use super::{ExactOperationTokenRecord, entry_lengths, lengths};
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{MachineId, OperationId, ValueId};
use terminal_psi::{StructuralPathSegment, TerminalModule};

/// Equal SSA expressions may share a register. Keep their independent proof
/// identities, and only compare definitions whose original site was verified.
#[derive(Clone, Copy)]
pub(super) struct ExactDefinition {
    pub(super) operation: OperationId,
    pub(super) value: ValueId,
    pub(super) scalar_type: semantic_vocabulary::ClosedScalarType,
    pub(super) token: ExactOperationTokenRecord,
}

#[derive(Default)]
pub(super) struct OperandDefinitions {
    pub(super) arithmetic: Vec<ExactDefinition>, // Sorted by `(machine, value)` for O(log N) lookup.
    pub(super) hoisted: Vec<(MachineId, selected_instructions::VirtualRegisterId, ValueId)>, // Verified entry-block scratch/fragment registers.
    /// Only duplicate reads of unchanged fields may also substitute the later
    /// projection for the earlier one. Control-flow transfers stay directional.
    pub(super) repeated_fields: Vec<(MachineId, ValueId, ValueId)>,
    /// Typed SSA identities from a single edge, an initial field snapshot,
    /// a borrowed extent or an exact integer conversion.
    pub(super) forwarded: Vec<(MachineId, ValueId, ValueId)>, // Sorted `(machine, derived, canonical)` triples.
}

/// Pure scalar computations and primitive reads with no ownership events cannot
/// mutate any structural place, so a direct field retains its value across them.
/// Any store, borrow, establishment, call, or ownership event fails closed.
fn preserves_all_direct_fields(row: legalized_operations::native_geometry::NativeRow<'_>) -> bool {
    use LegalizedScalarInstructionKind as Kind;
    if !row.ownership.is_empty() {
        return false;
    }
    match row.kind().as_ref() {
        Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralScalarFieldRead { case: None, .. }
        | Kind::Constant(_)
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
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::SelectMachine { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. } => true,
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
        | Kind::AtomicFence { .. }
        | Kind::AtomicAccess { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::BorrowAt { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::ReleaseReference { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::StructuralScalarFieldRead { case: Some(_), .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::EstablishElementView { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        | Kind::Call(_)
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_) => false,
    }
}

/// In a run of primitive reads and pure scalar operations, the same direct
/// field retains its value. Indexed reads cannot alter that field, but do not
/// themselves establish an identity. End the run at any memory/structural
/// effect, call, or ownership event.
pub(super) fn collect_field_reads(
    machine: MachineId,
    instructions: legalized_operations::native_geometry::NativeRows<'_>,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let mut reads = Vec::new();
    let mut start = 0;
    for end in 0..=instructions.len() {
        if end < instructions.len() && preserves_all_direct_fields(instructions.at(end)) {
            continue;
        }
        let run = instructions.slice(start..end);
        start = end + 1;
        if run.len() < 2 {
            continue;
        }
        reads.clear();
        for (position, row) in run.iter().enumerate() {
            if let Some(LegalizedScalarInstructionKind::PrimitiveScalarRead {
                source,
                path,
                indices,
                storage_scalar,
            }) = row.structural()
                && indices.is_empty()
                && !path.is_empty()
                && path
                    .iter()
                    .all(|part| matches!(part, StructuralPathSegment::Field(_)))
                && let Some(result) = row.result
                && result.scalar_type.as_checking() == *storage_scalar
            {
                reads.push(((*source, path.as_ref(), None), position, result));
            } else if let Some(LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                source,
                case: None,
                field,
            }) = row.structural()
                && source.path.is_empty()
                && let Some(result) = row.result
            {
                reads.push((
                    (
                        source.place,
                        source.path.as_ref(),
                        Some((*field, source.access)),
                    ),
                    position,
                    result,
                ));
            }
        }
        reads.sort_unstable_by_key(|&(location, position, _)| (location, position));
        for same in reads.chunk_by(|left, right| left.0 == right.0) {
            let original = same[0].2;
            for &(_, _, read) in &same[1..] {
                if read.scalar_type == original.scalar_type {
                    forwarded.push((machine, read.value, original.value));
                }
            }
        }
    }
}

pub(super) fn whole_byte_length(
    row: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<(semantic_vocabulary::PlaceId, ValueId)> {
    entry_lengths::observed_length(row, false)
}

/// A whole-view length in the entry block dominates later observations.
/// Check the original descriptor and any eliminated loop transfers before
/// treating a reused register as evidence for a later operand.
pub(super) fn collect_parameter_lengths(
    module: &TerminalModule,
    function: &legalized_operations::native_geometry::NativeBody<'_>,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let Some(contract) = &function.structural else {
        return;
    };
    let parameters = contract
        .parameters
        .iter()
        .map(|row| &row.semantic)
        .filter(|parameter| {
            entry_lengths::fixed_shape(module, contract, parameter.place).is_some()
        });
    lengths::collect(module, function, parameters, forwarded);
}

pub(super) fn record_parameter_lengths(
    machine: MachineId,
    lengths: &[(semantic_vocabulary::PlaceId, ValueId)],
    reads: impl Iterator<Item = (semantic_vocabulary::PlaceId, ValueId)>,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    for (place, value) in reads {
        if let Ok(index) = lengths.binary_search_by_key(&place, |&(original, _)| original)
            && value != lengths[index].1
        {
            forwarded.push((machine, value, lengths[index].1));
        }
    }
}

/// A block parameter can share its incoming value only on a unique edge.
/// Entry arguments, case payloads and joins need separate correspondence.
/// Read all bindings in parallel. Never substitute transitively around a loop.
pub(super) fn collect_single_edge_inputs<'body>(
    function: &'body legalized_operations::LegalizedScalarFunction,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    use legalized_operations::{LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator};
    if !function
        .blocks
        .iter()
        .any(|block| !block.parameters.is_empty())
    {
        return;
    }
    let mut incoming = vec![(0usize, None); function.blocks.len()];
    let mut visit = |target, edge: Option<&'body LegalizedScalarSuccessor>| {
        if let Some(index) = function.block_index(target) {
            let slot = &mut incoming[index];
            slot.0 += 1;
            slot.1 = edge;
        }
    };
    for block in &function.blocks {
        match &block.terminator {
            Terminator::Jump { successor, .. } => visit(successor.target, Some(successor)),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit(when_true.target, Some(when_true));
                visit(when_false.target, Some(when_false));
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases.iter() {
                    visit(case.target, None);
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. } => {}
        }
    }
    for (block, info) in function.blocks.iter().zip(incoming) {
        let (1, Some(edge)) = info else {
            continue;
        };
        if block.id == function.entry_block || edge.bindings.len() != block.parameters.len() {
            continue;
        }
        for (parameter, binding) in block.parameters.iter().zip(&edge.bindings) {
            if parameter.value == binding.parameter
                && parameter.scalar_type.as_checking() == binding.scalar_type
                && !block
                    .parameters
                    .iter()
                    .any(|row| row.value == binding.argument)
            {
                forwarded.push((function.machine, parameter.value, binding.argument));
            }
        }
    }
}

pub(super) fn initial_field_snapshot(
    module: &TerminalModule,
    establish: legalized_operations::native_geometry::NativeRow<'_>,
    read: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<(ValueId, ValueId)> {
    let LegalizedScalarInstructionKind::EstablishRecord { result, fields, .. } =
        establish.structural()?
    else {
        return None;
    };
    let LegalizedScalarInstructionKind::PrimitiveScalarRead {
        storage_scalar,
        source,
        path,
        indices,
    } = read.structural()?
    else {
        return None;
    };
    let [StructuralPathSegment::Field(identity)] = path.as_ref() else {
        return None;
    };
    let output = read.result?;
    if result.place != *source
        || !indices.is_empty()
        || output.scalar_type.as_checking() != *storage_scalar
    {
        return None;
    }
    let declaration = module.structural_type(result.structural_type)?;
    let mut names = declaration
        .shape
        .direct_fields()?
        .iter()
        .filter(|field| field.identity == *identity);
    let field = names.next()?;
    if names.next().is_some()
        || field.relevance.is_erased()
        || field.field_type != terminal_psi::StructuralFieldType::Scalar(*storage_scalar)
    {
        return None;
    }
    let mut initializers = fields
        .iter()
        .filter(|initializer| initializer.field == field.id);
    let terminal_psi::RecordFieldValue::Scalar { value, .. } = initializers.next()?.value else {
        return None;
    };
    initializers
        .next()
        .is_none()
        .then_some((output.value, value))
}

/// Follows unique verified `(machine, derived, canonical)` forwarding edges.
/// Stops if a value has conflicting targets or hits the hop limit so callers
/// never equate unrelated values across ambiguous records.
pub(super) fn canonical_forwarded_value(
    definitions: &OperandDefinitions,
    machine: MachineId,
    mut value: ValueId,
) -> ValueId {
    for _ in 0..16 {
        let key = (machine, value);
        let position = definitions
            .forwarded
            .partition_point(|&(row_machine, from, _)| (row_machine, from) < key);
        let Some(&(row_machine, from, next)) = definitions.forwarded.get(position) else {
            break;
        };
        if row_machine != machine || from != value || next == value {
            break;
        }
        if definitions
            .forwarded
            .get(position + 1..)
            .into_iter()
            .flatten()
            .take_while(|&&(other_machine, other_from, _)| {
                other_machine == machine && other_from == value
            })
            .any(|&(_, _, other_next)| other_next != next)
        {
            break;
        }
        value = next;
    }
    value
}

pub(super) fn equivalent_definitions(
    definitions: &OperandDefinitions,
    integer_constants: &[(MachineId, ValueId, i128)],
    expected: &ExactOperationTokenRecord,
    actual: &ExactOperationTokenRecord,
) -> bool {
    let lookup_constant = |value: ValueId| -> Option<i128> {
        super::legalized_tokens::lookup_integer_constant(integer_constants, expected.machine, value)
    };
    let lookup = |value| {
        let definitions = &definitions.arithmetic;
        let key = (expected.machine, value);
        let start = definitions.partition_point(|row| (row.token.machine, row.value) < key);
        let entry = definitions.get(start)?;
        if (entry.token.machine, entry.value) != key
            || definitions
                .get(start + 1)
                .is_some_and(|row| (row.token.machine, row.value) == key)
        {
            return None;
        }
        Some(entry)
    };
    let same_leaf = |left, right| {
        if left == right
            || definitions
                .repeated_fields
                .binary_search(&(expected.machine, right, left))
                .is_ok()
            || definitions
                .forwarded
                .binary_search(&(expected.machine, left, right))
                .is_ok()
        {
            return true;
        }
        let left_root = canonical_forwarded_value(definitions, expected.machine, left);
        let right_root = canonical_forwarded_value(definitions, expected.machine, right);
        if left_root == right
            || (left_root != left && right_root != right && left_root == right_root)
        {
            return true;
        }
        if let (Some(left_const), Some(right_const)) =
            (lookup_constant(left), lookup_constant(right))
            && left_const == right_const
        {
            return true;
        }
        false
    };
    let same = |left, right| {
        if same_leaf(left, right) {
            return true;
        }
        let (Some(left_record), Some(right_record)) = (lookup(left), lookup(right)) else {
            return false;
        };
        if left_record.scalar_type != right_record.scalar_type
            || left_record.token.operator != right_record.token.operator
            || left_record.token.accepted_fact == right_record.token.accepted_fact
        {
            return false;
        }
        match (
            left_record.token.left_value,
            left_record.token.right_value,
            right_record.token.left_value,
            right_record.token.right_value,
        ) {
            (Some(al), Some(ar), Some(bl), Some(br)) => {
                (same_leaf(al, bl) && same_leaf(ar, br))
                    || (left_record.token.operator.is_commutative()
                        && same_leaf(al, br)
                        && same_leaf(ar, bl))
            }
            (Some(al), None, Some(bl), None) => same_leaf(al, bl),
            (None, None, None, None) => true,
            _ => false,
        }
    };
    match (
        expected.left_value,
        expected.right_value,
        actual.left_value,
        actual.right_value,
    ) {
        (Some(expected_left), Some(expected_right), Some(actual_left), Some(actual_right)) => {
            (same(expected_left, actual_left) && same(expected_right, actual_right))
                || (expected.operator.is_commutative()
                    && same(expected_left, actual_right)
                    && same(expected_right, actual_left))
        }
        _ => false,
    }
}
