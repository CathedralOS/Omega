// Unified zero-copy view over materialized `&[Block]` bodies and flat
// `(&WaveBodySlab, MachineBodySpan)` wave slabs for `plain_affine`.
//
// Keeps all ownership, liveness, claim, fence, dominance, and index-relation
// algorithms single-sourced while allowing slab callers to avoid materializing
// `Block`/`Operation`/`Terminator` trees and skip decoding pure-scalar rows.

use super::Error;
use crate::control_graph::{ControlGraphError, DominanceInterval, dominance_forest_csr};
use crate::descriptor_results::{
    DescriptorGraphError, DescriptorInvocationTarget, DescriptorMachine, DescriptorSlotKind,
    GenericCallInputs, terminal_flow,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, EdgeId, MachineId, OperationId, PlaceId, StructuralCaseId,
    StructuralPlaceKind, StructuralTypeId,
};
use std::borrow::Cow;
use std::ops::Deref;
use terminal_psi::machines::body_slab::{
    MachineBodySpan, OpRow, OpTag, ResultFields, TermRow, TermTag, WaveBodySlab,
};
use terminal_psi::{
    Block, Operation, OperationKind, RecordFieldInitializer, RecordFieldValue, StructuralAccess,
    StructuralArgument, StructuralOperationResult, StructuralParameterDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalAffineCleanupAction, TerminalMachine,
    TerminalModule, Terminator, ValueDeclaration,
};

#[derive(Clone, Copy)]
pub(super) enum BodyView<'a> {
    Blocks(&'a [Block]),
    Slab {
        slab: &'a WaveBodySlab,
        span: MachineBodySpan,
    },
}

#[derive(Clone, Copy)]
pub(super) enum ModuleBodies<'a> {
    Blocks,
    Slab {
        slab: &'a WaveBodySlab,
        spans: &'a [MachineBodySpan],
    },
}

impl<'a> ModuleBodies<'a> {
    #[inline]
    pub(super) fn for_slot(self, module: &'a TerminalModule, slot: usize) -> Option<BodyView<'a>> {
        match self {
            Self::Blocks => module
                .machines
                .get(slot)
                .map(|machine| BodyView::Blocks(&machine.blocks)),
            Self::Slab { slab, spans } => spans
                .get(slot)
                .copied()
                .map(|span| BodyView::Slab { slab, span }),
        }
    }

    pub(super) fn for_machine_id(
        self,
        module: &'a TerminalModule,
        identity: MachineId,
    ) -> Option<(&'a TerminalMachine, BodyView<'a>)> {
        let slot = module.machine_position(identity)?;
        Some((&module.machines[slot], self.for_slot(module, slot)?))
    }
}

pub(super) enum OpRef<'a> {
    Borrowed(&'a Operation),
    Owned(Operation),
}

impl Deref for OpRef<'_> {
    type Target = Operation;

    #[inline]
    fn deref(&self) -> &Operation {
        match self {
            Self::Borrowed(operation) => operation,
            Self::Owned(operation) => operation,
        }
    }
}

pub(super) enum TermRef<'a> {
    Borrowed(&'a Terminator),
    Owned(Terminator),
}

impl Deref for TermRef<'_> {
    type Target = Terminator;

    #[inline]
    fn deref(&self) -> &Terminator {
        match self {
            Self::Borrowed(terminator) => terminator,
            Self::Owned(terminator) => terminator,
        }
    }
}

/// Exact dominator tree built directly over `BodyView` using the shared
/// Cooper-Harvey-Kennedy CSR solver, matching `control_graph::checked_dominators`.
pub(super) struct PlainDominators {
    positions: Box<[(BlockId, usize)]>,
    nodes: Box<[DominanceInterval]>,
}

impl PlainDominators {
    #[inline]
    fn position(&self, block: BlockId) -> Option<usize> {
        self.positions
            .binary_search_by_key(&block, |(id, _)| *id)
            .ok()
            .map(|slot| self.positions[slot].1)
    }

    #[inline]
    pub(super) fn dominates(&self, definition: BlockId, use_block: BlockId) -> bool {
        let (Some(definition), Some(use_block)) =
            (self.position(definition), self.position(use_block))
        else {
            return false;
        };
        self.nodes
            .get(definition)
            .zip(self.nodes.get(use_block))
            .is_some_and(|(definition_node, use_node)| definition_node.dominates(use_node))
    }
}

/// Slab-capable mirror of `arrival_storage::StoragePredecessors` for borrowed
/// block-parameter liveness without reading `TerminalMachine::blocks`.
pub(super) struct BodyStoragePredecessors<'a> {
    machine: &'a TerminalMachine,
    body: BodyView<'a>,
    incoming: Box<[(BlockId, usize)]>,
}

impl<'a> BodyStoragePredecessors<'a> {
    pub(super) fn new(machine: &'a TerminalMachine, body: BodyView<'a>) -> Result<Self, Error> {
        let mut incoming: Vec<(BlockId, usize)> = Vec::new();
        for source in 0..body.block_count() {
            body.visit_successor_targets_at(source, |target| {
                incoming.push((target, source));
            })?;
        }
        if incoming.len() > 1 {
            if !incoming.is_sorted() {
                incoming.sort_unstable();
            }
            incoming.dedup();
        }
        Ok(Self {
            machine,
            body,
            incoming: incoming.into_boxed_slice(),
        })
    }

    fn incoming_range(&self, block: BlockId) -> std::ops::Range<usize> {
        let start = self.incoming.partition_point(|&(target, _)| target < block);
        let end = start + self.incoming[start..].partition_point(|&(target, _)| target == block);
        start..end
    }

    fn root_before_edge(
        &self,
        block: BlockId,
        source_slot: usize,
        place: PlaceId,
    ) -> Result<Option<PlaceId>, Error> {
        let Some(position) = self
            .machine
            .structural_places
            .iter()
            .find_map(|row| match row.kind {
                StructuralPlaceKind::BlockParameter {
                    block: owner,
                    position,
                } if row.id == place && owner == block => Some(position),
                _ => None,
            })
        else {
            return Ok(Some(place));
        };
        let term = self.body.term_ref_at(source_slot)?;
        let mut forwarded: Option<(PlaceId, Vec<terminal_psi::StructuralPathSegment>)> = None;
        for (_, target, arguments) in term.successor_edge_transfers() {
            if target != block {
                continue;
            }
            let Some(argument) = arguments.get(position as usize) else {
                return Ok(None);
            };
            if let Some((earlier_root, earlier_path)) = &forwarded {
                if *earlier_root != argument.place || earlier_path.as_slice() != argument.path {
                    return Ok(None);
                }
            } else {
                forwarded = Some((argument.place, argument.path.to_vec()));
            }
        }
        Ok(forwarded.and_then(|(root, path)| path.is_empty().then_some(root)))
    }

    pub(super) fn captured_roots(
        &self,
        block: BlockId,
        root: PlaceId,
    ) -> Result<Vec<PlaceId>, Error> {
        if self.incoming_range(block).is_empty() {
            return Ok(vec![root]);
        }
        let mut behind: Vec<(BlockId, PlaceId)> = Vec::new();
        let mut pending = vec![(block, root)];
        while let Some((current_block, current_root)) = pending.pop() {
            let entry = (current_block, current_root);
            if behind.contains(&entry) {
                continue;
            }
            behind.push(entry);
            for &(_, source_slot) in &self.incoming[self.incoming_range(current_block)] {
                let predecessor_id = self.body.block_id_at(source_slot);
                if let Some(before) =
                    self.root_before_edge(current_block, source_slot, current_root)?
                {
                    pending.push((predecessor_id, before));
                }
            }
        }
        let mut roots: Vec<PlaceId> = behind.into_iter().map(|(_, place)| place).collect();
        if roots.len() > 1 && !roots.windows(2).all(|pair| pair[0] < pair[1]) {
            roots.sort_unstable();
            roots.dedup();
        }
        Ok(roots)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OpExternalReachTag {
    Plain,
    DirectMachine,
    Boundary,
    InstructionService,
    ComputedCall,
}

/// Exhaustive tag-level mirror of `OperationKind::external_reach` so slab scans
/// classify fence reach without decoding any `OperationKind`.
pub(super) fn op_tag_external_reach(tag: OpTag) -> OpExternalReachTag {
    match tag {
        OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments => OpExternalReachTag::DirectMachine,
        OpTag::BoundaryCall => OpExternalReachTag::Boundary,
        OpTag::CallMachine => OpExternalReachTag::ComputedCall,
        OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::GlobalDescriptorTable
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarDeclassify => OpExternalReachTag::InstructionService,
        OpTag::CpuSupports
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::ReclassifyStorage
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::SelectMachine
        | OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::ScalarRepresentationView
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::ScalarStructuralField
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerBitOp
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::TrappingInteger
        | OpTag::AtomicAccess
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify => OpExternalReachTag::Plain,
    }
}

/// Exhaustive tag-level classifier for call operations (including boundary and
/// dynamic calls).
#[inline]
pub(super) fn op_tag_is_call(tag: OpTag) -> bool {
    matches!(
        op_tag_external_reach(tag),
        OpExternalReachTag::DirectMachine
            | OpExternalReachTag::Boundary
            | OpExternalReachTag::ComputedCall
    )
}

/// Exhaustive tag-level classifier for structural-returning calls checked during
/// claim initialization.
#[inline]
pub(super) fn op_tag_is_structural_call_result(tag: OpTag) -> bool {
    matches!(
        tag,
        OpTag::CallStructural
            | OpTag::CallStructuralWithScalarArguments
            | OpTag::CallMachine
            | OpTag::BoundaryCall
    )
}

/// Exhaustive tag-level classifier for operations whose verified result claims
/// introduce fresh caller-local identities during `claims::Flow::new`.
#[inline]
pub(super) fn op_tag_declares_fresh_verified_claims(tag: OpTag) -> bool {
    matches!(
        tag,
        OpTag::CallStructural
            | OpTag::CallStructuralWithScalarArguments
            | OpTag::CallMachine
            | OpTag::BoundaryCall
            | OpTag::MoveStructuralField
            | OpTag::EstablishRecord
            | OpTag::EstablishStructuralCase
    )
}

/// Exhaustive tag-level classifier for operations that can carry erased scalar
/// arguments (`module_invocation` or `callable_invocation`).
#[inline]
pub(super) fn op_tag_can_have_erased_arguments(tag: OpTag) -> bool {
    matches!(
        op_tag_external_reach(tag),
        OpExternalReachTag::DirectMachine | OpExternalReachTag::ComputedCall
    )
}

/// Exhaustive tag-level classifier for pure scalar operations that touch zero
/// structural storage, have `Reach::Plain`, and perform zero ownership or
/// claim transitions in `walk_into` when `result_kind != 2`, there is no
/// suspension crossing, and claim tracking is absent.
pub(super) fn op_tag_is_plain_affine_scalar_noop(tag: OpTag) -> bool {
    match tag {
        OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerBitOp
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::TrappingInteger
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify
        | OpTag::CpuSupports
        | OpTag::ReadScalarApplication
        | OpTag::MachineAddress
        | OpTag::SelectMachine => true,
        OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::EstablishNativeCodeLayout
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::ReclassifyStorage
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarRepresentationView
        | OpTag::ScalarStructuralField
        | OpTag::AtomicAccess => false,
    }
}

/// Exhaustive tag-level filter for operations inspected by `IndexRelations`.
pub(super) fn op_tag_for_index_relations(tag: OpTag) -> bool {
    match tag {
        OpTag::IntegerConstant
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::ByteSequenceLength
        | OpTag::ElementViewLength
        | OpTag::FixedArrayLength
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ByteSequenceSubslice
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray => true,
        OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerBitOp
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::TrappingInteger
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify
        | OpTag::AtomicAccess
        | OpTag::CpuSupports
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::ReclassifyStorage
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::ElementViewRead
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::SelectMachine
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarRepresentationView
        | OpTag::ScalarStructuralField => false,
    }
}

/// Exhaustive tag-level filter for operations that need inspection during
/// `walk/walk.rs` pre-scan even without a structural result.
pub(super) fn op_tag_needs_prescan_without_structural_result(tag: OpTag) -> bool {
    match tag {
        OpTag::ReleaseReference
        | OpTag::EstablishRecord
        | OpTag::EstablishStructuralCase
        | OpTag::MoveStructuralField
        | OpTag::DecomposeStructuralValue
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::CallMachine
        | OpTag::BoundaryCall => true,
        OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerBitOp
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::TrappingInteger
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify
        | OpTag::AtomicAccess
        | OpTag::CpuSupports
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::ReclassifyStorage
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::SelectMachine
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarRepresentationView
        | OpTag::ScalarStructuralField => false,
    }
}

/// Checks whether a `TermRow` definitely carries zero cleanup actions so
/// `verify_schedule` can skip decoding pure-scalar return blocks when the
/// canonical cleanup schedule is empty.
#[inline]
pub(super) fn term_row_has_zero_cleanup(row: &TermRow) -> Option<bool> {
    match row.term_tag()? {
        TermTag::Return | TermTag::ReturnUnit => Some(row.aux_b == 0),
        TermTag::EliminateEmpty | TermTag::Crash | TermTag::PrivilegeExit => Some(true),
        TermTag::InvokeNoNormal
        | TermTag::ExternalCompletion
        | TermTag::Jump
        | TermTag::Conditional
        | TermTag::StructuralCase
        | TermTag::ReturnStructural => Some(false),
    }
}

impl<'a> BodyView<'a> {
    #[inline]
    pub(super) fn block_count(self) -> usize {
        match self {
            Self::Blocks(blocks) => blocks.len(),
            Self::Slab { span, .. } => span.blocks_len as usize,
        }
    }

    #[inline]
    pub(super) fn is_empty(self) -> bool {
        self.block_count() == 0
    }

    #[inline]
    pub(super) fn block_id_at(self, slot: usize) -> BlockId {
        match self {
            Self::Blocks(blocks) => blocks[slot].id,
            Self::Slab { slab, span } => slab.block_fields(span, slot).id,
        }
    }

    #[inline]
    pub(super) fn block_structural_parameters(
        self,
        slot: usize,
    ) -> &'a [StructuralParameterDeclaration] {
        match self {
            Self::Blocks(blocks) => &blocks[slot].structural_parameters,
            Self::Slab { slab, span } => slab.block_fields(span, slot).structural_parameters,
        }
    }

    #[inline]
    pub(super) fn block_parameters(self, slot: usize) -> &'a [ValueDeclaration] {
        match self {
            Self::Blocks(blocks) => &blocks[slot].parameters,
            Self::Slab { slab, span } => slab.block_fields(span, slot).parameters,
        }
    }

    #[inline]
    pub(super) fn block_erased_scalar_formals(self, slot: usize) -> &'a [ValueDeclaration] {
        match self {
            Self::Blocks(blocks) => &blocks[slot].erased_scalar_formals,
            Self::Slab { slab, span } => slab.block_fields(span, slot).erased_scalar_formals,
        }
    }

    #[inline]
    pub(super) fn block_op_count(self, slot: usize) -> usize {
        match self {
            Self::Blocks(blocks) => blocks[slot].operations.len(),
            Self::Slab { slab, span } => slab.block_ops(&slab.blocks(span)[slot]).len(),
        }
    }

    /// Dense O(1) slot lookup matching `machine.blocks.get(index(id)?).filter(|b| b.id == id)`.
    #[inline]
    pub(super) fn block_at_identity(self, target: BlockId) -> Option<usize> {
        let slot = usize::try_from(target.get().checked_sub(1)?).ok()?;
        (slot < self.block_count() && self.block_id_at(slot) == target).then_some(slot)
    }

    /// General slot lookup matching `TerminalMachine::block_slot`.
    pub(super) fn block_slot(self, target: BlockId) -> Option<usize> {
        if let Some(slot) = self.block_at_identity(target) {
            return Some(slot);
        }
        (0..self.block_count()).find(|&slot| self.block_id_at(slot) == target)
    }

    /// Binary search by `BlockId` matching `machine.blocks.binary_search_by_key(&target, |b| b.id)`.
    pub(super) fn block_at_binary_search(self, target: BlockId) -> Option<usize> {
        match self {
            Self::Blocks(blocks) => blocks.binary_search_by_key(&target, |block| block.id).ok(),
            Self::Slab { slab, span } => {
                let count = span.blocks_len as usize;
                let mut low = 0usize;
                let mut high = count;
                while low < high {
                    let mid = low + (high - low) / 2;
                    let mid_id = slab.block_fields(span, mid).id;
                    match mid_id.cmp(&target) {
                        std::cmp::Ordering::Less => low = mid + 1,
                        std::cmp::Ordering::Greater => high = mid,
                        std::cmp::Ordering::Equal => return Some(mid),
                    }
                }
                None
            }
        }
    }

    #[inline]
    pub(super) fn has_any_block_structural_parameters(self) -> bool {
        (0..self.block_count()).any(|slot| !self.block_structural_parameters(slot).is_empty())
    }

    /// Mirrors `TerminalMachine::structural_parameter` without touching `machine.blocks`.
    pub(super) fn structural_parameter(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
    ) -> Option<&'a StructuralParameterDeclaration> {
        let declaration = machine.structural_place(place)?;
        match declaration.kind {
            StructuralPlaceKind::Parameter { position, .. } => machine
                .structural_parameters
                .get(usize::try_from(position).ok()?)
                .filter(|parameter| parameter.place == place)
                .or_else(|| {
                    machine
                        .structural_parameters
                        .iter()
                        .find(|parameter| parameter.place == place)
                }),
            StructuralPlaceKind::BlockParameter { block, position } => {
                let slot = self.block_slot(block)?;
                let params = self.block_structural_parameters(slot);
                params
                    .get(usize::try_from(position).ok()?)
                    .filter(|parameter| parameter.place == place)
                    .or_else(|| params.iter().find(|parameter| parameter.place == place))
            }
            _ => None,
        }
    }

    #[inline]
    pub(super) fn op_id_at(self, block_slot: usize, op_index: usize) -> OperationId {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].operations[op_index].id,
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                row.header(slab).id
            }
        }
    }

    pub(super) fn operation_id_at(
        self,
        position: crate::descriptor_lifetimes::DescriptorPosition,
    ) -> Option<OperationId> {
        let slot = self.block_slot(position.0)?;
        let op_index = usize::try_from(position.1).ok()?;
        (op_index < self.block_op_count(slot)).then(|| self.op_id_at(slot, op_index))
    }

    #[inline]
    pub(super) fn op_structural_result_at(
        self,
        block_slot: usize,
        op_index: usize,
    ) -> Option<&'a StructuralOperationResult> {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].operations[op_index]
                .result
                .as_structural(),
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                row.structural_result(slab)
            }
        }
    }

    #[inline]
    pub(super) fn op_scalar_result_at(
        self,
        block_slot: usize,
        op_index: usize,
    ) -> Option<ValueDeclaration> {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].operations[op_index].result.as_scalar(),
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                if row.result_kind != 1 {
                    return None;
                }
                match row.header(slab).result {
                    ResultFields::Scalar(value) => Some(value),
                    ResultFields::Unit | ResultFields::Structural(_) => None,
                }
            }
        }
    }

    #[inline]
    pub(super) fn op_ref_at(self, block_slot: usize, op_index: usize) -> Result<OpRef<'a>, Error> {
        match self {
            Self::Blocks(blocks) => Ok(OpRef::Borrowed(&blocks[block_slot].operations[op_index])),
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                if row.op_tag().is_none() {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                }
                Ok(OpRef::Owned(row.decode_operation(slab)))
            }
        }
    }

    #[inline]
    pub(super) fn slab_op_row(
        self,
        block_slot: usize,
        op_index: usize,
    ) -> Option<(&'a WaveBodySlab, &'a OpRow)> {
        match self {
            Self::Blocks(_) => None,
            Self::Slab { slab, span } => Some((
                slab,
                &slab.block_ops(&slab.blocks(span)[block_slot])[op_index],
            )),
        }
    }

    #[inline]
    pub(super) fn slab_term_row(
        self,
        block_slot: usize,
    ) -> Option<(&'a WaveBodySlab, &'a TermRow)> {
        match self {
            Self::Blocks(_) => None,
            Self::Slab { slab, span } => {
                Some((slab, slab.terminator(&slab.blocks(span)[block_slot])))
            }
        }
    }

    #[inline]
    pub(super) fn term_ref_at(self, block_slot: usize) -> Result<TermRef<'a>, Error> {
        match self {
            Self::Blocks(blocks) => Ok(TermRef::Borrowed(&blocks[block_slot].terminator)),
            Self::Slab { slab, span } => {
                let row = slab.terminator(&slab.blocks(span)[block_slot]);
                if row.term_tag().is_none() {
                    return Err(Error::malformed("corrupt wave slab terminator tag"));
                }
                Ok(TermRef::Owned(row.decode_terminator(slab)))
            }
        }
    }

    #[inline]
    pub(super) fn visit_successor_targets_at(
        self,
        block_slot: usize,
        mut visit: impl FnMut(BlockId),
    ) -> Result<(), Error> {
        match self {
            Self::Blocks(blocks) => {
                for target in blocks[block_slot].terminator.successor_target_iter() {
                    visit(target);
                }
                Ok(())
            }
            Self::Slab { slab, span } => {
                let row = slab.terminator(&slab.blocks(span)[block_slot]);
                if row.term_tag().is_none() {
                    return Err(Error::malformed("corrupt wave slab terminator tag"));
                }
                row.visit_successor_targets(slab, visit);
                Ok(())
            }
        }
    }

    #[inline]
    pub(super) fn visit_terminator_storage_roots_at(
        self,
        block_slot: usize,
        mut visit: impl FnMut(PlaceId),
    ) -> Result<(), Error> {
        match self {
            Self::Blocks(blocks) => {
                blocks[block_slot]
                    .terminator
                    .visit_execution_storage_uses_with_arguments(
                        |_| true,
                        |projection| visit(projection.root),
                    );
                Ok(())
            }
            Self::Slab { slab, span } => {
                let row = slab.terminator(&slab.blocks(span)[block_slot]);
                if row.term_tag().is_none() {
                    return Err(Error::malformed("corrupt wave slab terminator tag"));
                }
                row.visit_execution_storage_roots(slab, visit);
                Ok(())
            }
        }
    }

    #[inline]
    pub(super) fn visit_op_storage_roots_at(
        self,
        block_slot: usize,
        op_index: usize,
        mut visit: impl FnMut(PlaceId),
    ) -> Result<(), Error> {
        match self {
            Self::Blocks(blocks) => {
                blocks[block_slot].operations[op_index]
                    .kind
                    .visit_storage_uses_with_arguments(
                        |_| true,
                        |storage, _| {
                            if let Some(root) = crate::storage::storage_use_root(storage) {
                                visit(root);
                            }
                        },
                    );
                Ok(())
            }
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                if row.op_tag().is_none() {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                }
                row.visit_storage_root_uses(slab, visit);
                Ok(())
            }
        }
    }

    #[inline]
    pub(super) fn op_call_arguments_at(
        self,
        block_slot: usize,
        op_index: usize,
    ) -> &'a [StructuralArgument] {
        match self {
            Self::Blocks(blocks) => terminal_psi::call_structural_arguments(
                &blocks[block_slot].operations[op_index].kind,
            ),
            Self::Slab { slab, span } => {
                let row = &slab.block_ops(&slab.blocks(span)[block_slot])[op_index];
                row.call_arguments(slab)
            }
        }
    }

    pub(super) fn has_owned_cleanup(self) -> bool {
        match self {
            Self::Blocks(blocks) => blocks
                .iter()
                .flat_map(|block| block.terminator.cleanup_rosters())
                .any(|(_, actions)| {
                    actions
                        .iter()
                        .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
                }),
            Self::Slab { slab, span } => {
                let mut found = false;
                for block_row in slab.blocks(span) {
                    let term_row = slab.terminator(block_row);
                    if term_row.term_tag().is_some() {
                        term_row.visit_cleanup_callees(slab, |_| {
                            found = true;
                        });
                        if found {
                            return true;
                        }
                    }
                }
                false
            }
        }
    }

    /// Mirrors `TerminalMachine::operation` without touching `machine.blocks`.
    pub(super) fn operation_by_id(self, id: OperationId) -> Option<OpRef<'a>> {
        match self {
            Self::Blocks(blocks) => {
                for block in blocks {
                    if let Some(operation) = block.operations.iter().find(|op| op.id == id) {
                        return Some(OpRef::Borrowed(operation));
                    }
                }
                None
            }
            Self::Slab { slab, span } => {
                for block_row in slab.blocks(span) {
                    for op_row in slab.block_ops(block_row) {
                        if op_row.header(slab).id == id {
                            op_row.op_tag()?;
                            return Some(OpRef::Owned(op_row.decode_operation(slab)));
                        }
                    }
                }
                None
            }
        }
    }

    /// Mirrors `TerminalMachine::producing_operation` without touching `machine.blocks`.
    pub(super) fn producing_operation(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
    ) -> Option<(OpRef<'a>, StructuralTypeId)> {
        let declaration = machine.structural_place(place)?;
        let (producer, structural_type) = declaration.kind.as_operation_result()?;
        let operation = self.operation_by_id(producer)?;
        Some((operation, structural_type))
    }

    /// Mirrors `TerminalMachine::direct_partial_initializer` without touching `machine.blocks`.
    pub(super) fn direct_partial_initializer(
        self,
        block: BlockId,
        position: usize,
        source: &StructuralArgument,
    ) -> Option<(Option<StructuralCaseId>, Cow<'a, [RecordFieldInitializer]>)> {
        if source.access != StructuralAccess::Owned || !source.path.is_empty() {
            return None;
        }
        let prior = position.checked_sub(1)?;
        let block_slot = self.block_slot(block)?;
        if prior >= self.block_op_count(block_slot) {
            return None;
        }
        match self {
            Self::Blocks(blocks) => {
                let operation = blocks[block_slot].operations.get(prior)?;
                if operation.result.structural().map(|result| result.place) != Some(source.place) {
                    return None;
                }
                let (case, fields) = match &operation.kind {
                    OperationKind::EstablishRecord { fields } => (None, fields.as_slice()),
                    OperationKind::EstablishStructuralCase {
                        result_case,
                        fields,
                    } => (Some(*result_case), fields.as_slice()),
                    _ => return None,
                };
                fields
                    .iter()
                    .any(|field| field.value == RecordFieldValue::Uninitialized)
                    .then_some((case, Cow::Borrowed(fields)))
            }
            Self::Slab { slab, span } => {
                let op_row = &slab.block_ops(&slab.blocks(span)[block_slot])[prior];
                let tag = op_row.op_tag()?;
                if !matches!(tag, OpTag::EstablishRecord | OpTag::EstablishStructuralCase) {
                    return None;
                }
                if op_row.structural_result(slab).map(|result| result.place) != Some(source.place) {
                    return None;
                }
                let (case, fields) = match op_row.decode_kind(slab) {
                    OperationKind::EstablishRecord { fields } => (None, fields),
                    OperationKind::EstablishStructuralCase {
                        result_case,
                        fields,
                    } => (Some(result_case), fields),
                    _ => return None,
                };
                fields
                    .iter()
                    .any(|field| field.value == RecordFieldValue::Uninitialized)
                    .then_some((case, Cow::Owned(fields)))
            }
        }
    }

    /// Mirrors `control_graph::checked_dominators` over `BodyView` using flat
    /// CSR edges and `control_graph::dominance_forest_csr`.
    pub(super) fn checked_dominators(
        self,
        entry: BlockId,
    ) -> Result<PlainDominators, ControlGraphError> {
        let block_count = self.block_count();
        let mut block_ids = Vec::with_capacity(block_count);
        let mut dense = true;
        for slot in 0..block_count {
            let id = self.block_id_at(slot);
            if id.get() as usize != slot + 1 {
                dense = false;
            }
            block_ids.push(id);
        }
        let sorted_ids: Vec<(BlockId, usize)> = if dense {
            Vec::new()
        } else {
            let mut pairs: Vec<(BlockId, usize)> = block_ids
                .iter()
                .enumerate()
                .map(|(slot, &id)| (id, slot))
                .collect();
            pairs.sort_unstable_by_key(|&(id, _)| id);
            if let Some(duplicate) = pairs.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(ControlGraphError::DuplicateBlock(duplicate[0].0));
            }
            pairs
        };
        let lookup = |target: BlockId| -> Option<usize> {
            if dense {
                usize::try_from(target.get().checked_sub(1)?)
                    .ok()
                    .filter(|&slot| slot < block_count)
            } else {
                sorted_ids
                    .binary_search_by_key(&target, |&(id, _)| id)
                    .ok()
                    .map(|idx| sorted_ids[idx].1)
            }
        };
        let entry_index = lookup(entry).ok_or(ControlGraphError::MissingEntry(entry))?;
        let mut target_offsets = Vec::with_capacity(block_count + 1);
        let mut target_slots = Vec::with_capacity(block_count.saturating_mul(2));
        target_offsets.push(0usize);
        for slot in 0..block_count {
            let mut unknown = None;
            if self
                .visit_successor_targets_at(slot, |target| {
                    if unknown.is_none() {
                        match lookup(target) {
                            Some(target_slot) => target_slots.push(target_slot),
                            None => unknown = Some(target),
                        }
                    }
                })
                .is_err()
            {
                return Err(ControlGraphError::UnknownTarget(entry));
            }
            if let Some(missing) = unknown {
                return Err(ControlGraphError::UnknownTarget(missing));
            }
            target_offsets.push(target_slots.len());
        }
        let mut visit_state = vec![0u8; block_count];
        let mut finished = Vec::with_capacity(block_count);
        let mut stack: Vec<(usize, usize)> = Vec::with_capacity(block_count);
        visit_state[entry_index] = 1;
        stack.push((entry_index, target_offsets[entry_index]));
        while let Some((node, cursor)) = stack.last_mut() {
            let current = *node;
            let end = target_offsets[current + 1];
            if *cursor < end {
                let succ = target_slots[*cursor];
                *cursor += 1;
                if visit_state[succ] == 0 {
                    visit_state[succ] = 1;
                    stack.push((succ, target_offsets[succ]));
                }
            } else {
                visit_state[current] = 2;
                finished.push(current);
                stack.pop();
            }
        }
        if finished.len() < block_count
            && let Some((slot, _)) = visit_state
                .iter()
                .enumerate()
                .find(|(_, state)| **state == 0)
        {
            return Err(ControlGraphError::UnreachableBlock(block_ids[slot]));
        }
        let reached = finished.len();
        let mut rpo_of_slot = vec![usize::MAX; block_count];
        let mut positions = Vec::with_capacity(reached);
        for (rpo, &slot) in finished.iter().rev().enumerate() {
            rpo_of_slot[slot] = rpo;
            positions.push((block_ids[slot], rpo));
        }
        if positions.len() > 1 && !positions.is_sorted_by_key(|&(id, _)| id) {
            positions.sort_unstable_by_key(|&(id, _)| id);
        }
        let mut pred_counts = vec![0usize; reached];
        for &slot in finished.iter().rev() {
            for &succ in &target_slots[target_offsets[slot]..target_offsets[slot + 1]] {
                let succ_rpo = rpo_of_slot[succ];
                if succ_rpo != usize::MAX {
                    pred_counts[succ_rpo] += 1;
                }
            }
        }
        let mut pred_offsets = Vec::with_capacity(reached + 1);
        let mut total_preds = 0usize;
        pred_offsets.push(0usize);
        for &count in &pred_counts {
            total_preds += count;
            pred_offsets.push(total_preds);
        }
        let mut pred_nodes = vec![0usize; total_preds];
        let mut cursors = pred_offsets[..reached].to_vec();
        for (rpo, &slot) in finished.iter().rev().enumerate() {
            for &succ in &target_slots[target_offsets[slot]..target_offsets[slot + 1]] {
                let succ_rpo = rpo_of_slot[succ];
                if succ_rpo != usize::MAX {
                    pred_nodes[cursors[succ_rpo]] = rpo;
                    cursors[succ_rpo] += 1;
                }
            }
        }
        let ordered: Vec<usize> = (0..reached).collect();
        let mut roots = vec![false; reached];
        if reached > 0 {
            roots[0] = true;
        }
        let nodes = dominance_forest_csr(&pred_offsets, &pred_nodes, &ordered, &roots)
            .ok_or(ControlGraphError::MissingEntry(entry))?;
        Ok(PlainDominators {
            positions: positions.into_boxed_slice(),
            nodes: nodes.into_boxed_slice(),
        })
    }
}

/// Checks whether a `mutability_upgrade` operation's source satisfies the
/// destination descriptor shape without reading `TerminalMachine::blocks` on
/// slab bodies.
pub(super) fn mutability_upgrade_source_body<'a>(
    body: BodyView<'_>,
    machine: &TerminalMachine,
    types: &'a [StructuralTypeDeclaration],
    source: &StructuralArgument,
    destination: &StructuralTypeShape,
) -> Option<&'a StructuralTypeDeclaration> {
    if matches!(body, BodyView::Blocks(_)) {
        return crate::mutability_upgrade_source(machine, types, source, destination);
    }
    if source.access != StructuralAccess::SharedBorrow {
        return None;
    }
    let root = machine.structural_place_type(source.place)?;
    let input = crate::runtime_structural_path_tip(types.iter(), root, &source.path)?;
    if !input.shape.is_canonical_view_descriptor() {
        return crate::mutability_upgrade_source(machine, types, source, destination);
    }
    let declaration = machine.structural_place(source.place)?;
    match declaration.kind {
        StructuralPlaceKind::Parameter { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::Result => {
            crate::mutability_upgrade_source(machine, types, source, destination)
        }
        StructuralPlaceKind::BlockParameter { .. }
        | StructuralPlaceKind::OperationResult { .. } => {
            let root_access = match declaration.kind {
                StructuralPlaceKind::BlockParameter { .. } => {
                    body.structural_parameter(machine, source.place)?.access
                }
                StructuralPlaceKind::OperationResult { .. } => {
                    let (op, _) = body.producing_operation(machine, source.place)?;
                    op.result.as_structural()?;
                    StructuralAccess::Owned
                }
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::Result => return None,
            };
            let permission = projected_view_authority(types, root, root_access, &source.path);
            crate::references::reference_views::mutability_upgrade_shapes_match(
                &input.shape,
                permission,
                destination,
            )
            .then_some(input)
        }
    }
}

fn projected_view_authority(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    mut access: StructuralAccess,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<StructuralAccess> {
    let _selected = crate::runtime_structural_path_tip(types.iter(), root, path)?;
    for segment in path {
        if matches!(segment, terminal_psi::StructuralPathSegment::Referent)
            && access == StructuralAccess::Owned
        {
            access = StructuralAccess::MutableBorrow;
        }
    }
    Some(access)
}

/// Checks whether any machine body in `(slab, spans)` contains `BorrowAt`,
/// matching `storage::native_borrows::tracks_native_addresses` with zero decode.
pub(super) fn tracks_native_addresses_slab(slab: &WaveBodySlab, spans: &[MachineBodySpan]) -> bool {
    spans.iter().any(|&span| {
        slab.ops(span)
            .iter()
            .any(|row| row.op_tag() == Some(OpTag::BorrowAt))
    })
}

/// Builds a `BorrowedStorage` descriptor closure directly from `(slab, spans)`
/// via `terminal_flow::adapt_slab`, matching `terminal_borrowed_storage_graph_from`
/// without reading `TerminalMachine::blocks`.
pub(super) fn adapt_borrowed_storage_closure_slab(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    selected_calls: &[(BoundaryMachineId, MachineId)],
    generic_calls: GenericCallInputs<'_>,
) -> Result<Vec<DescriptorMachine>, DescriptorGraphError> {
    let machine_slots = crate::module_analyses::MachineSlots::new(module)?;
    let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    let tracks_native = tracks_native_addresses_slab(slab, spans);
    let mut roster: Vec<&TerminalMachine> = module.machines.iter().collect();
    if roster.len() > 1 && !roster.is_sorted_by_key(|machine| machine.id) {
        roster.sort_unstable_by_key(|machine| machine.id);
    }
    let machine_count = module.machines.len();
    let mut visited = vec![false; machine_count];
    let mut pending: Vec<MachineId> = roots.into_iter().collect();
    let mut adapted: Vec<(usize, DescriptorMachine)> = Vec::new();
    let mut missing: Option<MachineId> = None;
    while let Some(id) = pending.pop() {
        let Some(slot) = machine_slots.slot(id) else {
            missing = Some(missing.map_or(id, |old| old.min(id)));
            continue;
        };
        if visited[slot] {
            continue;
        }
        visited[slot] = true;
        let Some(&span) = spans.get(slot) else {
            return Err(DescriptorGraphError::MissingOrAmbiguousMachine(id));
        };
        let row = terminal_flow::adapt_slab_with_callee_spans(
            tracks_native,
            module,
            &roster,
            &module.machines[slot],
            slab,
            span,
            spans,
            terminal_flow::RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
            selected_calls,
            None,
            generic_calls,
            &zeroed_cases,
            Some(&machine_slots),
            None,
            None,
        )?;
        for (_, call) in row.known_invocations() {
            match &call.target {
                DescriptorInvocationTarget::Machine(callee)
                | DescriptorInvocationTarget::PrepareWorker { worker: callee, .. } => {
                    pending.push(*callee);
                }
                DescriptorInvocationTarget::Public {
                    effects_machine,
                    realizations,
                    ..
                } => {
                    if let Some(callee) = effects_machine {
                        pending.push(*callee);
                    }
                    pending.extend(realizations.iter().copied());
                }
                DescriptorInvocationTarget::Provider {
                    write_effect:
                        crate::descriptor_results::ProviderWriteEffect::CheckedProvider(callee),
                    ..
                } => {
                    pending.push(*callee);
                }
                DescriptorInvocationTarget::Provider { .. } => {}
            }
        }
        adapted.push((slot, row));
    }
    if let Some(id) = missing {
        return Err(DescriptorGraphError::MissingOrAmbiguousMachine(id));
    }
    if adapted.len() > 1 && !adapted.is_sorted_by_key(|(slot, _)| *slot) {
        adapted.sort_unstable_by_key(|(slot, _)| *slot);
    }
    Ok(adapted.into_iter().map(|(_, row)| row).collect())
}

/// Checks whether a `TermRow` encodes `Terminator::ReturnStructural`, returning
/// its edge ID without decoding non-matching terminators.
pub(super) fn return_structural_edge(
    body: BodyView<'_>,
    block_slot: usize,
) -> Result<Option<EdgeId>, Error> {
    match body {
        BodyView::Blocks(blocks) => match &blocks[block_slot].terminator {
            Terminator::ReturnStructural { edge, .. } => Ok(Some(*edge)),
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. } => Ok(None),
        },
        BodyView::Slab { slab, span } => {
            let term_row = slab.terminator(&slab.blocks(span)[block_slot]);
            let Some(tag) = term_row.term_tag() else {
                return Err(Error::malformed("corrupt wave slab terminator tag"));
            };
            if tag != TermTag::ReturnStructural {
                return Ok(None);
            }
            match term_row.decode_terminator(slab) {
                Terminator::ReturnStructural { edge, .. } => Ok(Some(edge)),
                _ => Err(Error::malformed("corrupt wave slab terminator tag")),
            }
        }
    }
}
