// Enforces canonical x87/MXCSR floating-point control restoration after fxrstor64 before ordinary checked code resumes.

use crate::refusal;
use crate::storage::places::InlineBitset;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, OperationId, PlaceId, StructuralPlaceKind,
};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    FxStateOperation, Operation, OperationKind, RegisterAccessEvent, StructuralPathSegment,
    StructuralStorageUse, TerminalMachine, Terminator,
};

type CanonicalImageKey = (
    PlaceId,
    Vec<CanonicalStructuralPathSegment<terminal_psi::TerminalIdentityIndex>>,
);

#[derive(Clone, Copy, PartialEq, Eq)]
enum ControlState {
    Canonical,
    Arbitrary(OperationId),
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    control: ControlState,
    /// Sorted set of resolved `(root, static_path)` locations on exclusive
    /// storage currently holding a canonical `fxsave64` image captured while
    /// `control == ControlState::Canonical` and unmodified since.
    canonical_images: Vec<CanonicalImageKey>,
}

impl State {
    fn entry() -> Self {
        Self {
            control: ControlState::Canonical,
            canonical_images: Vec::new(),
        }
    }

    fn reset_entry(&mut self) {
        self.control = ControlState::Canonical;
        self.canonical_images.clear();
    }

    /// Overwrites `self` from `other` in place, reusing `canonical_images`
    /// heap capacity instead of cloning a fresh `Vec` per CFG edge or pop.
    fn copy_from(&mut self, other: &Self) {
        self.control = other.control;
        self.canonical_images.clear();
        self.canonical_images
            .extend_from_slice(&other.canonical_images);
    }

    fn invalidate_root(&mut self, root: PlaceId) {
        self.canonical_images.retain(|(place, _)| *place != root);
    }

    fn mark_canonical(&mut self, key: CanonicalImageKey) {
        self.invalidate_root(key.0);
        if let Err(index) = self.canonical_images.binary_search(&key) {
            self.canonical_images.insert(index, key);
        }
    }

    fn is_canonical(&self, key: &CanonicalImageKey) -> bool {
        self.canonical_images.binary_search(key).is_ok()
    }

    fn join(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        if let ControlState::Arbitrary(operation) = incoming.control
            && self.control == ControlState::Canonical
        {
            self.control = ControlState::Arbitrary(operation);
            changed = true;
        }
        if !self.canonical_images.is_empty() {
            if incoming.canonical_images.is_empty() {
                self.canonical_images.clear();
                changed = true;
            } else {
                let before = self.canonical_images.len();
                let mut left_read = 0usize;
                let mut left_write = 0usize;
                let mut right_read = 0usize;
                let right = &incoming.canonical_images;
                while left_read < before && right_read < right.len() {
                    match self.canonical_images[left_read].cmp(&right[right_read]) {
                        std::cmp::Ordering::Equal => {
                            if left_write != left_read {
                                self.canonical_images.swap(left_write, left_read);
                            }
                            left_write += 1;
                            left_read += 1;
                            right_read += 1;
                        }
                        std::cmp::Ordering::Less => {
                            left_read += 1;
                        }
                        std::cmp::Ordering::Greater => {
                            right_read += 1;
                        }
                    }
                }
                if left_write != before {
                    self.canonical_images.truncate(left_write);
                    changed = true;
                }
            }
        }
        changed
    }
}

fn descriptor_place_is_immutable(
    machine: &TerminalMachine,
    place: PlaceId,
    producer: OperationId,
) -> bool {
    for operation in machine.operations() {
        if operation.id == producer {
            continue;
        }
        if operation
            .result
            .structural()
            .is_some_and(|result| result.place == place)
        {
            return false;
        }
        for (used, access) in operation.kind.storage_uses() {
            let pure_read =
                access.is_some_and(|access_mode| access_mode.reads_and_writes() == (true, false));
            if pure_read {
                continue;
            }
            let touches = match used {
                StructuralStorageUse::Place(used_place) => used_place == place,
                StructuralStorageUse::Projection(projection) => projection.root == place,
                StructuralStorageUse::Canonical { root, .. }
                | StructuralStorageUse::ObservedField { root, .. } => root == place,
                StructuralStorageUse::Element { .. } | StructuralStorageUse::Type(_) => false,
            };
            if touches {
                return false;
            }
        }
    }
    true
}

fn resolve_storage_location(
    machine: &TerminalMachine,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<CanonicalImageKey> {
    let mut current_place = place;
    let mut current_path: Vec<StructuralPathSegment> = path.to_vec();
    for _ in 0..16 {
        let Some((producer, _)) = machine.producing_operation(current_place) else {
            break;
        };
        if !descriptor_place_is_immutable(machine, current_place, producer.id) {
            break;
        }
        match &producer.kind {
            OperationKind::MoveStructuralValue { source } => {
                let mut next_path = source.path.to_vec();
                next_path.extend(current_path);
                current_place = source.place;
                current_path = next_path;
            }
            OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                let mut next_path = source.path.to_vec();
                if matches!(current_path.first(), Some(StructuralPathSegment::Referent)) {
                    next_path.extend_from_slice(&current_path[1..]);
                } else {
                    next_path.extend(current_path);
                }
                current_place = source.place;
                current_path = next_path;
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
            | OperationKind::AtomicFence { .. } => break,
        }
    }
    let static_path = current_path
        .iter()
        .map(|segment| match segment {
            StructuralPathSegment::Field(field) => {
                Some(CanonicalStructuralPathSegment::Field(*field))
            }
            StructuralPathSegment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
            StructuralPathSegment::FixedIndex(index) => {
                Some(CanonicalStructuralPathSegment::FixedIndex(*index))
            }
            StructuralPathSegment::Referent => Some(CanonicalStructuralPathSegment::Referent),
            StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((current_place, static_path))
}

fn resolve_root_place(machine: &TerminalMachine, place: PlaceId) -> PlaceId {
    let mut current = place;
    for _ in 0..16 {
        let Some((producer, _)) = machine.producing_operation(current) else {
            break;
        };
        if !descriptor_place_is_immutable(machine, current, producer.id) {
            break;
        }
        match &producer.kind {
            OperationKind::MoveStructuralValue { source }
            | OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                current = source.place;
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
            | OperationKind::AtomicFence { .. } => break,
        }
    }
    current
}

fn is_exclusive_root(
    machine: &TerminalMachine,
    places: &arena::FlatFnvMap<u64, usize>,
    place: PlaceId,
) -> bool {
    let row = places
        .get(place.get())
        .and_then(|&slot| machine.structural_places.get(slot));
    row.is_some_and(|row| match row.kind {
        StructuralPlaceKind::OperationResult { producer, .. } => {
            machine.operation(producer).is_some_and(|producer_op| {
                matches!(
                    producer_op.kind,
                    OperationKind::EstablishStructuralLocal {}
                        | OperationKind::EstablishZeroedStructural {}
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                )
            })
        }
        StructuralPlaceKind::Parameter { .. } => {
            terminal_psi::StructuralParameterDeclaration::find_by_place(
                &machine.structural_parameters,
                place,
            )
            .is_some_and(|param| {
                matches!(
                    param.access,
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
            })
        }
        StructuralPlaceKind::BlockParameter { .. }
        | StructuralPlaceKind::Result
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => false,
    })
}

fn operation_uses_floating_controls(operation: &Operation) -> bool {
    if operation.result.scalar_ref().is_some_and(|result| {
        matches!(
            result.scalar_type,
            semantic_vocabulary::ScalarType::IeeeFloat(_)
        )
    }) {
        return true;
    }
    matches!(
        operation.kind,
        OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
    )
}

fn invalidated_roots(machine: &TerminalMachine, operation: &Operation, out: &mut Vec<PlaceId>) {
    if let Some(result) = operation.result.structural() {
        out.push(result.place);
        out.push(resolve_root_place(machine, result.place));
    }
    for (used, access) in operation.kind.storage_uses() {
        let pure_read =
            access.is_some_and(|access_mode| access_mode.reads_and_writes() == (true, false));
        if pure_read {
            continue;
        }
        let root = match used {
            StructuralStorageUse::Place(place) => Some(place),
            StructuralStorageUse::Projection(projection) => Some(projection.root),
            StructuralStorageUse::Canonical { root, .. }
            | StructuralStorageUse::ObservedField { root, .. } => Some(root),
            StructuralStorageUse::Element { .. } | StructuralStorageUse::Type(_) => None,
        };
        if let Some(root) = root {
            out.push(root);
            out.push(resolve_root_place(machine, root));
        }
    }
}

const EMPTY_FX_SLOT: u32 = u32::MAX;

/// Reusable slab pool for per-block FX control states across CFG joins and
/// machines, avoiding per-pop and per-edge `Vec<CanonicalImageKey>` clones.
struct FxStatePool {
    slab: Vec<State>, // Reusable backing states; never shrunk across machines in a module.
    active_slots: usize, // High-water mark of slab slots allocated for the current machine.
    block_slot: Vec<u32>, // Dense block_idx -> slab slot (or EMPTY_FX_SLOT when unvisited).
    working: State,   // Scratch state for the block currently being transferred.
    worklist: Vec<usize>, // Pending block indices for forward dataflow iteration.
    in_worklist: InlineBitset, // Deduplicates worklist pushes in O(1).
    touched: Vec<PlaceId>, // Reusable scratch buffer for roots invalidated by one operation.
}

impl FxStatePool {
    fn new() -> Self {
        Self {
            slab: Vec::new(),
            active_slots: 0,
            block_slot: Vec::new(),
            working: State::entry(),
            worklist: Vec::new(),
            in_worklist: InlineBitset::new(),
            touched: Vec::new(),
        }
    }

    fn reset_for_machine(&mut self, block_count: usize) {
        self.active_slots = 0;
        self.block_slot.clear();
        self.block_slot.resize(block_count, EMPTY_FX_SLOT);
        self.worklist.clear();
        self.in_worklist.clear_dirty();
        self.touched.clear();
    }

    fn alloc_entry_slot(&mut self, block_index: usize) {
        let slot = self.next_slot();
        self.slab[slot].reset_entry();
        self.block_slot[block_index] = slot as u32;
    }

    fn next_slot(&mut self) -> usize {
        let slot = self.active_slots;
        self.active_slots += 1;
        if slot == self.slab.len() {
            self.slab.push(State::entry());
        }
        slot
    }

    fn push_worklist(&mut self, block_index: usize) {
        if self.in_worklist.insert(block_index) {
            self.worklist.push(block_index);
        }
    }

    fn pop_worklist(&mut self) -> Option<usize> {
        let block_index = self.worklist.pop()?;
        self.in_worklist.remove(block_index);
        Some(block_index)
    }

    fn load_working(&mut self, block_index: usize) -> bool {
        let slot = self.block_slot[block_index];
        if slot == EMPTY_FX_SLOT {
            return false;
        }
        self.working.copy_from(&self.slab[slot as usize]);
        true
    }

    fn propagate_working(&mut self, target: Option<usize>) {
        let Some(target) = target else {
            return;
        };
        let slot = self.block_slot[target];
        if slot == EMPTY_FX_SLOT {
            let new_slot = self.next_slot();
            self.slab[new_slot].copy_from(&self.working);
            self.block_slot[target] = new_slot as u32;
            self.push_worklist(target);
        } else if self.slab[slot as usize].join(&self.working) {
            self.push_worklist(target);
        }
    }
}

fn validate_machine(machine: &TerminalMachine, pool: &mut FxStatePool) -> Checked<()> {
    let has_fx_restore = machine.operations().any(|operation| {
        matches!(
            operation.kind,
            OperationKind::FxState {
                operation: FxStateOperation::Restore,
                ..
            }
        )
    });
    if !has_fx_restore {
        return Ok(());
    }

    let mut places = arena::FlatFnvMap::with_capacity(machine.structural_places.len());
    for (slot, place) in machine.structural_places.iter().enumerate() {
        places.insert(place.id.get(), slot);
    }
    let dense_blocks = machine
        .blocks
        .iter()
        .enumerate()
        .all(|(block_index, block)| block.id.get() == (block_index as u64) + 1);
    let sorted_blocks: Vec<(BlockId, usize)> = if dense_blocks {
        Vec::new()
    } else {
        let mut entries: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        // Stable sort preserves first-match semantics of `Iterator::position`.
        entries.sort_by_key(|&(id, _)| id);
        entries
    };
    let block_index = |id: BlockId| -> Option<usize> {
        if dense_blocks {
            let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
            return (slot < machine.blocks.len()).then_some(slot);
        }
        let position = sorted_blocks.partition_point(|&(block_id, _)| block_id < id);
        sorted_blocks
            .get(position)
            .filter(|&&(block_id, _)| block_id == id)
            .map(|&(_, slot)| slot)
    };
    let Some(entry_idx) = block_index(machine.entry) else {
        return Ok(());
    };

    pool.reset_for_machine(machine.blocks.len());
    pool.alloc_entry_slot(entry_idx);
    pool.push_worklist(entry_idx);

    while let Some(current_block_index) = pool.pop_worklist() {
        if !pool.load_working(current_block_index) {
            continue;
        }
        let block = &machine.blocks[current_block_index];
        let mut halted = false;
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::FxState {
                    operation: FxStateOperation::Save,
                    source,
                } => {
                    if !pool.working.canonical_images.is_empty() {
                        let root = resolve_root_place(machine, source.place);
                        pool.working.invalidate_root(source.place);
                        pool.working.invalidate_root(root);
                    }
                    if pool.working.control == ControlState::Canonical
                        && let Some(key) =
                            resolve_storage_location(machine, source.place, &source.path)
                        && is_exclusive_root(machine, &places, key.0)
                    {
                        pool.working.mark_canonical(key);
                    }
                }
                OperationKind::FxState {
                    operation: FxStateOperation::Restore,
                    source,
                } => {
                    if !pool.working.canonical_images.is_empty()
                        && let Some(key) =
                            resolve_storage_location(machine, source.place, &source.path)
                        && pool.working.is_canonical(&key)
                    {
                        pool.working.control = ControlState::Canonical;
                    } else {
                        pool.working.control = ControlState::Arbitrary(operation.id);
                    }
                }
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::ProcessorHalt,
                    ..
                } => {
                    halted = true;
                    break;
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
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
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
                | OperationKind::AtomicFence { .. } => {
                    if let ControlState::Arbitrary(_) = pool.working.control
                        && operation_uses_floating_controls(operation)
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            machine.id,
                            Construct::Operation(operation.id),
                            "fxrstor64 restored arbitrary FPU/SSE control state without re-establishing canonical controls before ordinary checked code resumes",
                        ));
                    }
                    if !pool.working.canonical_images.is_empty() {
                        pool.touched.clear();
                        invalidated_roots(machine, operation, &mut pool.touched);
                        for &place in &pool.touched {
                            pool.working.invalidate_root(place);
                        }
                    }
                }
            }
        }
        if halted {
            continue;
        }
        match &block.terminator {
            Terminator::Return { edge, .. }
            | Terminator::ReturnUnit { edge, .. }
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. } => {
                if let ControlState::Arbitrary(_) = pool.working.control {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "fxrstor64 restored arbitrary FPU/SSE control state without re-establishing canonical controls before ordinary checked code resumes",
                    ));
                }
            }
            Terminator::PrivilegeExit { .. }
            | Terminator::Crash { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. } => {}
            Terminator::Jump { target, .. } => {
                pool.propagate_working(block_index(*target));
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                pool.propagate_working(block_index(when_true.target));
                pool.propagate_working(block_index(when_false.target));
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    pool.propagate_working(block_index(case.target));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    let mut pool = FxStatePool::new();
    for machine in &elaboration.module.machines {
        validate_machine(machine, &mut pool)?;
    }
    Ok(())
}
