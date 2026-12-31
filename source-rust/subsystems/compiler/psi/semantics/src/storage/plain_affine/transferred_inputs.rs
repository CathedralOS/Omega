// Diagnoses a second move from private owned storage via dominance when a
// failed loan replay hides the earlier move.

use super::body_view::{BodyView, PlainDominators};
use super::{Site, Unavailable, UnavailableReason, index};
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind};
use std::borrow::Cow;
use terminal_psi::machines::body_slab::{MachineBodySpan, OpTag, WaveBodySlab};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, TerminalMachine, TerminalModule,
};

type Position = (BlockId, usize);

#[derive(Clone)]
struct Move<'a> {
    at: Position,
    operation: OperationId,
    input: Cow<'a, StructuralArgument>,
    output: PlaceId,
}

const MOVE_BUCKET_EMPTY: u32 = u32::MAX;

/// Lazy intrusive `u32` bucket chain indexed by structural-place slot,
/// replacing `Vec<Vec<Move>>`. Allocates nothing when no moves exist and
/// tracks only slots that receive two or more moves (`multi_slots`).
struct MoveBuckets<T> {
    slot_count: usize, // Number of declared structural places; slots >= slot_count fail closed.
    heads: Vec<u32>, // Lazily sized to `slot_count` on first push; `MOVE_BUCKET_EMPTY` when empty.
    tails: Vec<u32>, // Tail node index per slot to preserve program-order append in O(1).
    nodes: Vec<(T, u32)>, // Intrusive singly linked list nodes `(item, next_node_idx)`.
    multi_slots: Vec<u32>, // Slots that received 2+ moves, pushed once on the 1->2 transition.
}

impl<T: Copy> MoveBuckets<T> {
    fn new(slot_count: usize) -> Self {
        Self {
            slot_count,
            heads: Vec::new(),
            tails: Vec::new(),
            nodes: Vec::new(),
            multi_slots: Vec::new(),
        }
    }

    fn push(&mut self, slot: usize, item: T) -> bool {
        if slot >= self.slot_count {
            return false;
        }
        if self.heads.is_empty() {
            self.heads.resize(self.slot_count, MOVE_BUCKET_EMPTY);
            self.tails.resize(self.slot_count, MOVE_BUCKET_EMPTY);
        }
        let Ok(node_idx) = u32::try_from(self.nodes.len()) else {
            return false;
        };
        if node_idx == MOVE_BUCKET_EMPTY {
            return false;
        }
        self.nodes.push((item, MOVE_BUCKET_EMPTY));
        let head = self.heads[slot];
        if head == MOVE_BUCKET_EMPTY {
            self.heads[slot] = node_idx;
            self.tails[slot] = node_idx;
        } else {
            let tail = self.tails[slot];
            if head == tail {
                self.multi_slots.push(slot as u32);
            }
            self.nodes[tail as usize].1 = node_idx;
            self.tails[slot] = node_idx;
        }
        true
    }

    fn collect_slot_into(&self, slot: usize, out: &mut Vec<T>) {
        out.clear();
        if self.heads.is_empty() || slot >= self.slot_count {
            return;
        }
        let mut cursor = self.heads[slot];
        while cursor != MOVE_BUCKET_EMPTY {
            let (item, next) = self.nodes[cursor as usize];
            out.push(item);
            cursor = next;
        }
    }
}

fn before(dominators: &PlainDominators, earlier: Position, later: Position) -> bool {
    if earlier.0 == later.0 {
        earlier.1 < later.1
    } else {
        dominators.dominates(earlier.0, later.0)
    }
}

/// A private home can be initialized before the first move. A later store or
/// an exposed address could put a new value there before the second move.
fn stays_moved(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    root: PlaceId,
    kind: StructuralPlaceKind,
    first: Position,
    dominators: &PlainDominators,
) -> bool {
    let definition = match kind {
        StructuralPlaceKind::OperationResult { producer, .. } => Some(producer),
        StructuralPlaceKind::Parameter { .. }
            if machine
                .signature_structural_parameter(root)
                .is_some_and(|arg| arg.access == StructuralAccess::Owned) =>
        {
            None
        }
        StructuralPlaceKind::BlockParameter { block, position }
            if dominators.dominates(block, first.0)
                && body
                    .block_slot(block)
                    .and_then(|slot| {
                        body.block_structural_parameters(slot)
                            .get(position as usize)
                    })
                    .is_some_and(|arg| {
                        arg.place == root && arg.access == StructuralAccess::Owned
                    }) =>
        {
            None
        }
        _ => return false,
    };
    let mut defined = definition.is_none();
    for block_slot in 0..body.block_count() {
        let block_id = body.block_id_at(block_slot);
        let op_count = body.block_op_count(block_slot);
        for position in 0..op_count {
            if body
                .op_structural_result_at(block_slot, position)
                .is_some_and(|result| result.place == root)
            {
                if defined
                    || Some(body.op_id_at(block_slot, position)) != definition
                    || !before(dominators, (block_id, position), first)
                {
                    return false;
                }
                defined = true;
            }
            let Ok(operation) = body.op_ref_at(block_slot, position) else {
                return false;
            };
            match &operation.kind {
                OperationKind::ScalarStructuralField { .. }
                | OperationKind::PrimitiveScalarRead { .. } => continue,
                OperationKind::MoveStructuralValue { source }
                    if source.access == StructuralAccess::Owned =>
                {
                    continue;
                }
                OperationKind::StoreStructuralField {
                    destination, value, ..
                } if *destination == root
                    && value.place != root
                    && before(dominators, (block_id, position), first) =>
                {
                    continue;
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
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. } => {}
            }
            if operation
                .kind
                .storage_uses_with_arguments(|arg| arg.access != StructuralAccess::Owned)
                .into_iter()
                .any(|(storage, _)| crate::storage::storage_use_root(storage) == Some(root))
            {
                return false;
            }
        }
        // An edge can lend the home to its destination or call. A read of
        // the sum tag or a cleanup action cannot give the home a new value.
        let borrows =
            |arg: &StructuralArgument| arg.place == root && arg.access != StructuralAccess::Owned;
        let Ok(term) = body.term_ref_at(block_slot) else {
            return false;
        };
        if term
            .successor_storage_transfers()
            .flat_map(|(_, arguments)| arguments)
            .any(borrows)
            || term
                .declared_invocation()
                .is_some_and(|(_, call)| call.structural_arguments.iter().any(borrows))
        {
            return false;
        }
    }
    defined
}

/// Find a second explicit move, optionally limited to the failing operation
/// or the move that supplied one of that operation's owned inputs.
pub fn transferred_input_at(
    module: &TerminalModule,
    machine: &TerminalMachine,
    requested: Option<OperationId>,
) -> Option<Unavailable> {
    transferred_input_at_body(
        module,
        machine,
        BodyView::Blocks(&machine.blocks),
        requested,
    )
}

/// Slab-backed twin of [`transferred_input_at`] reading directly from `(slab, span)`.
pub fn transferred_input_at_slab(
    module: &TerminalModule,
    machine: &TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    requested: Option<OperationId>,
) -> Option<Unavailable> {
    transferred_input_at_body(module, machine, BodyView::Slab { slab, span }, requested)
}

pub(super) fn transferred_input_at_body<'a>(
    module: &TerminalModule,
    machine: &'a TerminalMachine,
    body: BodyView<'a>,
    requested: Option<OperationId>,
) -> Option<Unavailable> {
    let consumer = match requested {
        Some(operation_id) => Some(body.operation_by_id(operation_id)?),
        None => None,
    };
    let mut moves_arena: Vec<Move<'a>> = Vec::new();
    let mut moves: MoveBuckets<u32> = MoveBuckets::new(machine.structural_places.len());
    let types = std::cell::LazyCell::new(|| {
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types)
    });
    for block_slot in 0..body.block_count() {
        let block_id = body.block_id_at(block_slot);
        let op_count = body.block_op_count(block_slot);
        for position in 0..op_count {
            let (op_id, result, source): (
                OperationId,
                &terminal_psi::StructuralOperationResult,
                Cow<'a, StructuralArgument>,
            ) = match body {
                BodyView::Blocks(blocks) => {
                    let operation = &blocks[block_slot].operations[position];
                    let OperationKind::MoveStructuralValue { source } = &operation.kind else {
                        continue;
                    };
                    let Some(result) = operation.result.as_structural() else {
                        continue;
                    };
                    (operation.id, result, Cow::Borrowed(source))
                }
                BodyView::Slab { slab, span } => {
                    let row = &slab.block_ops(&slab.blocks(span)[block_slot])[position];
                    if row.result_kind != 2 || row.op_tag() != Some(OpTag::MoveStructuralValue) {
                        continue;
                    }
                    let Some(result) = row.structural_result(slab) else {
                        continue;
                    };
                    let OperationKind::MoveStructuralValue { source } = row.decode_kind(slab)
                    else {
                        continue;
                    };
                    (row.header(slab).id, result, Cow::Owned(source))
                }
            };
            if source.access != StructuralAccess::Owned
                || source.path.iter().any(|step| {
                    !matches!(
                        step,
                        terminal_psi::StructuralPathSegment::Case(_)
                            | terminal_psi::StructuralPathSegment::Field(_)
                    )
                })
            {
                continue;
            }
            let root_type = machine.structural_place_type(source.place)?;
            let Some((_, ty)) =
                crate::canonical_static_projection(&*types, root_type, &source.path)
            else {
                continue;
            };
            if ty.id == result.structural_type && !ty.is_copyable() {
                let slot = index(source.place.get()).ok()?;
                let move_idx = u32::try_from(moves_arena.len()).ok()?;
                moves_arena.push(Move {
                    at: (block_id, position),
                    operation: op_id,
                    input: source,
                    output: result.place,
                });
                if !moves.push(slot, move_idx) {
                    return None;
                }
            }
        }
    }
    if moves.multi_slots.is_empty() {
        return None;
    }
    moves.multi_slots.sort_unstable();
    let dom = body.checked_dominators(machine.entry).ok()?;
    let mut uses: Vec<u32> = Vec::new();
    for &slot in &moves.multi_slots {
        moves.collect_slot_into(slot as usize, &mut uses);
        for &later_idx in &uses {
            let later = &moves_arena[later_idx as usize];
            if let Some(consumer_operation) = consumer.as_deref()
                && consumer_operation.id != later.operation
                && !consumer_operation
                    .kind
                    .structural_arguments()
                    .iter()
                    .any(|arg| {
                        arg.place == later.output
                            && arg.access == StructuralAccess::Owned
                            && body
                                .producing_operation(machine, arg.place)
                                .is_some_and(|(producer, _)| producer.id == later.operation)
                    })
            {
                continue;
            }
            let root = later.input.place;
            let kind = machine.structural_places.get(index(root.get()).ok()?)?.kind;
            if uses.iter().any(|&first_idx| {
                let first = &moves_arena[first_idx as usize];
                (first.input.path.starts_with(&later.input.path)
                    || later.input.path.starts_with(&first.input.path))
                    && before(&dom, first.at, later.at)
                    && stays_moved(machine, body, root, kind, first.at, &dom)
            }) {
                return Some(Unavailable {
                    site: Site::Operation(later.operation),
                    place: root,
                    reason: UnavailableReason::Use,
                });
            }
        }
    }
    None
}

#[cfg(test)]
mod move_buckets_tests {
    use super::MoveBuckets;

    #[test]
    fn move_buckets_lazy_order_multi_slots_and_fail_closed() {
        let mut buckets: MoveBuckets<u32> = MoveBuckets::new(6);
        assert!(buckets.heads.is_empty());
        assert!(buckets.multi_slots.is_empty());

        // Out-of-bounds slot fails closed without allocating.
        assert!(!buckets.push(6, 99));
        assert!(buckets.heads.is_empty());

        // Single moves do not enter multi_slots; 2nd+ moves enter exactly once.
        assert!(buckets.push(4, 10));
        assert!(buckets.push(1, 20));
        assert!(buckets.push(4, 11));
        assert!(buckets.push(1, 21));
        assert!(buckets.push(4, 12));
        assert!(buckets.push(3, 30));

        assert_eq!(buckets.multi_slots, vec![4, 1]);
        buckets.multi_slots.sort_unstable();
        assert_eq!(buckets.multi_slots, vec![1, 4]);

        let mut scratch = Vec::new();
        buckets.collect_slot_into(1, &mut scratch);
        assert_eq!(scratch, vec![20, 21]);
        buckets.collect_slot_into(4, &mut scratch);
        assert_eq!(scratch, vec![10, 11, 12]);
        buckets.collect_slot_into(3, &mut scratch);
        assert_eq!(scratch, vec![30]);
        buckets.collect_slot_into(0, &mut scratch);
        assert!(scratch.is_empty());
    }
}
