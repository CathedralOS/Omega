// Retained-loan dependency collection and parent-home window propagation.

use super::*;

/// A new permission depends on the descriptor that supplied its backing.
pub(super) fn retained_loan_source(
    kind: &terminal_psi::OperationKind,
) -> Option<&StructuralArgument> {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::ReclassifyStorage { source }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. } => Some(source),
        _ => None,
    }
}

/// Exhaustive tag-level mirror of [`retained_loan_source`] so slab scans skip
/// decoding unrelated operation rows.
pub(super) fn is_retained_loan_source_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::EstablishReference
        | OpTag::EstablishAccessReference
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::UpgradeMutability
        | OpTag::ReclassifyStorage
        | OpTag::ByteSequenceSubslice
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray => true,
        OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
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
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::ElementViewLength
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
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify => false,
    }
}

/// Exhaustive tag-level mirror of `operation.declared_invocation().is_some() ||
/// operation.kind.callable_invocation().is_some()`.
pub(super) fn is_invocation_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::CallMachine => true,
        OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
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
        | OpTag::PortWrite
        | OpTag::RegisterAccess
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
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify => false,
    }
}

/// Exhaustive tag-level filter for `required_contents` indexed structural stores.
pub(super) fn is_indexed_store_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::StoreStructuralField | OpTag::StructuralByteViewFieldStore => true,
        OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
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
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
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
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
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
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify => false,
    }
}

pub(super) fn add_dependencies(
    type_index: &StructuralTypeIndex<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    acyclic: bool,
    birth: DescriptorPosition,
    lifetime: &crate::descriptor_lifetimes::DescriptorLifetime,
    source: &StructuralArgument,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
) -> Result<Vec<DescriptorLocation>, String> {
    if lifetime.authorized.is_empty()
        && lifetime.demanded.is_empty()
        && lifetime.surviving.is_empty()
    {
        return Ok(Vec::new());
    }
    let same_block_max = if acyclic {
        let mut max_ord = birth.1;
        let mut all_same_block = true;
        for &(block, ord) in lifetime
            .authorized
            .keys()
            .chain(lifetime.demanded.keys())
            .chain(lifetime.surviving.keys())
        {
            if block != birth.0 {
                all_same_block = false;
                break;
            }
            if ord > max_ord {
                max_ord = ord;
            }
        }
        all_same_block.then_some((birth.0, max_ord))
    } else {
        None
    };
    let source_type = prepared
        .place_types
        .get(&source.place)
        .copied()
        .ok_or("reference parent lost its source type")?;
    // A runtime element selector has no static slot, but every parent
    // descriptor the reference can borrow from lies inside the storage before
    // that selector. Ordering against all of them is a superset of the real
    // ancestry, so it can only add end-ordering constraints, never drop one.
    let static_prefix = source
        .path
        .iter()
        .position(|segment| segment.runtime_index().is_some())
        .unwrap_or(source.path.len());
    let mut captured = type_index
        .descriptor_location(
            source.place,
            source_type,
            &source.path[..static_prefix],
            None,
        )
        .ok_or("reference parent has no exact captured path")?;
    let parents = if let Some(crossing) = captured.path.iter().position(|segment| {
        matches!(
            segment,
            crate::descriptor_lifetimes::DescriptorPathSegment::Referent
        )
    }) {
        captured.path.truncate(crossing);
        vec![captured]
    } else {
        // A borrow of a generic value retains any loans in its unknown
        // contents together. The opaque coordinate orders releases without
        // inventing an addressable descriptor leaf inside the value.
        DescriptorSlotKind::BorrowedStorage
            .owned_inventory_indexed(type_index, source.place, source_type)
            .ok_or("reference parent has no finite descriptor inventory")?
            .into_observations()
            .filter(|parent| captured.contains(parent))
            .collect()
    };
    for parent in &parents {
        let homes = descriptor_continuation_locations_indexed(
            flow,
            predecessors,
            same_block_max,
            birth,
            parent,
        );
        record_parent_homes(
            predecessors,
            lifetime,
            ParentHomes::FlatMap(&homes),
            None,
            dependencies,
            live,
            |_| true,
        );
    }
    Ok(parents)
}

/// Return whether any child position lacked a parent home to order against.
pub(super) fn record_parent_homes(
    predecessors: &FlowPredecessors<'_>,
    child: &crate::descriptor_lifetimes::DescriptorLifetime,
    homes: ParentHomes<'_>,
    surviving_homes: Option<ParentHomes<'_>>,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
    keep_position: impl Fn(DescriptorPosition) -> bool,
) -> bool {
    let mut missing_home = false;
    let mut parents_at = |at: DescriptorPosition| {
        let parents = homes
            .get(at)
            .or_else(|| surviving_homes.and_then(|surviving| surviving.get(at)));
        missing_home |= parents.is_none();
        parents
    };
    // An opaque or provider result can keep an input borrowed without granting
    // access to it. Keep that input alive while the result still needs it.
    for (&at, demanded) in &child.demanded {
        if !keep_position(at) {
            continue;
        }
        if !demanded.is_empty()
            && !child
                .authorized
                .get(&at)
                .is_some_and(|names| demanded.is_subset(names))
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            parents.for_each(|parent| target.push(parent.clone()));
        }
    }
    // A live child loan that has no direct must-authorized slot at `at` (for
    // example, a retained call lifetime whose `authorized` map is empty, or a
    // borrow surviving inside one arm of a branch-joined sum) still forbids
    // releasing its parent loan at `at`.
    for &at in &child.live {
        if !keep_position(at) {
            continue;
        }
        if !child.authorized.get(&at).is_some_and(|set| !set.is_empty())
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            parents.for_each(|parent| target.push(parent.clone()));
        }
    }
    let mut record = |at: DescriptorPosition, children: &FlatIdSet<DescriptorLocation>| {
        if !keep_position(at) {
            return;
        }
        // A narrowed window carries its parent's authority. Its own moved
        // or copied homes can therefore occur in both continuations.
        // Another home of this child is never a parent to release after it.
        if let Some(parents) = parents_at(at) {
            let target = dependencies.entry_mut(at, predecessors);
            parents.for_each(|parent| {
                if !children.contains(parent) {
                    for child in children {
                        target.push((child.clone(), parent.clone()));
                    }
                }
            });
        }
    };
    for (&at, children) in &child.authorized {
        record(at, children);
    }
    for (&at, children) in &child.surviving {
        if !child.authorized.get(&at).is_some_and(|set| !set.is_empty()) {
            record(at, children);
        }
    }
    missing_home
}
