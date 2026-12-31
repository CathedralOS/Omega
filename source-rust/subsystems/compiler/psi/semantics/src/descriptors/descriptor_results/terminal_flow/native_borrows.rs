// Classifies captured storage sources, collects residence rules, and lowers
// native-address borrows and mutability upgrades into descriptor originations.

use super::*;
use crate::descriptors::descriptor_lifetimes::{
    StructuralTypeIndex, descriptor_location, descriptor_location_type,
};
use terminal_psi::{element_view_establish_pair_pattern, find_structural_type};

/// Unified zero-cost type lookup across a raw structural-type slice and a
/// pre-built [`StructuralTypeIndex`], sharing capture classification,
/// native-address borrow derivation, and mutability-upgrade lowering cleanly.
trait StructuralTypeLookup<'t>: Copy {
    fn find_type(self, type_id: StructuralTypeId) -> Option<&'t StructuralTypeDeclaration>;

    fn resolve_location(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorLocation>;

    fn resolve_location_type(
        self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<StructuralTypeId>;

    fn is_plain_owned_shape(self, type_id: StructuralTypeId) -> bool;

    fn is_descriptor_type(self, type_id: StructuralTypeId) -> bool;

    fn is_access_projection_type(self, type_id: StructuralTypeId) -> bool;

    fn runtime_path_tip(
        self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<&'t StructuralTypeDeclaration>;

    fn has_primitive_projection(
        self,
        prefix_type: StructuralTypeId,
        suffix: &[StructuralPathSegment],
    ) -> bool;

    fn contents_query(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorContentsQuery>;
}

impl<'t> StructuralTypeLookup<'t> for &'t [StructuralTypeDeclaration] {
    #[inline]
    fn find_type(self, type_id: StructuralTypeId) -> Option<&'t StructuralTypeDeclaration> {
        find_structural_type(self, type_id)
    }

    #[inline]
    fn resolve_location(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorLocation> {
        descriptor_location(self, source, root_type, path, None)
    }

    #[inline]
    fn resolve_location_type(
        self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<StructuralTypeId> {
        descriptor_location_type(self, root_type, path)
    }

    #[inline]
    fn is_plain_owned_shape(self, type_id: StructuralTypeId) -> bool {
        plain_owned_shape(self.iter(), type_id)
    }

    #[inline]
    fn is_descriptor_type(self, type_id: StructuralTypeId) -> bool {
        is_descriptor(self.iter(), type_id)
    }

    #[inline]
    fn is_access_projection_type(self, type_id: StructuralTypeId) -> bool {
        crate::access::access_view_plans::is_access_projection_shape(self, type_id)
    }

    #[inline]
    fn runtime_path_tip(
        self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<&'t StructuralTypeDeclaration> {
        crate::runtime_structural_path_tip(self.iter(), root_type, path)
    }

    #[inline]
    fn has_primitive_projection(
        self,
        prefix_type: StructuralTypeId,
        suffix: &[StructuralPathSegment],
    ) -> bool {
        crate::primitive_projection_type(self.iter(), prefix_type, suffix).is_some()
    }

    #[inline]
    fn contents_query(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorContentsQuery> {
        descriptor_contents_query(self, source, root_type, path, None)
    }
}

impl<'t> StructuralTypeLookup<'t> for &'t StructuralTypeIndex<'t> {
    #[inline]
    fn find_type(self, type_id: StructuralTypeId) -> Option<&'t StructuralTypeDeclaration> {
        self.find(type_id)
    }

    #[inline]
    fn resolve_location(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorLocation> {
        self.descriptor_location(source, root_type, path, None)
    }

    #[inline]
    fn resolve_location_type(
        self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<StructuralTypeId> {
        self.descriptor_location_type(root_type, path)
    }

    #[inline]
    fn is_plain_owned_shape(self, type_id: StructuralTypeId) -> bool {
        plain_owned_shape_indexed(self, type_id)
    }

    #[inline]
    fn is_descriptor_type(self, type_id: StructuralTypeId) -> bool {
        self.is_descriptor(type_id)
    }

    #[inline]
    fn is_access_projection_type(self, type_id: StructuralTypeId) -> bool {
        crate::access::access_view_plans::is_access_projection_shape_indexed(self, type_id)
    }

    #[inline]
    fn runtime_path_tip(
        self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<&'t StructuralTypeDeclaration> {
        crate::runtime_structural_path_tip(self, root_type, path)
    }

    #[inline]
    fn has_primitive_projection(
        self,
        prefix_type: StructuralTypeId,
        suffix: &[StructuralPathSegment],
    ) -> bool {
        crate::primitive_projection_type(self, prefix_type, suffix).is_some()
    }

    #[inline]
    fn contents_query(
        self,
        source: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<DescriptorContentsQuery> {
        super::super::contents::descriptor_contents_query_indexed(
            self, source, root_type, path, None,
        )
    }
}

fn record_residence_capture(
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    position: DescriptorPosition,
    source: &StructuralArgument,
    destination_place: PlaceId,
    rules: &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
) -> Option<()> {
    let (location, _, backing) = captured_storage_source_indexed(
        types,
        source.place,
        &source.path,
        machine.structural_place_type(source.place)?,
        position,
    )?;
    if backing == CapturedBacking::StorageAddress {
        let destination = DescriptorLocation::whole(destination_place);
        rules.insert_capture(position, location, destination);
    }
    Some(())
}

#[allow(clippy::too_many_arguments)]
fn record_residence_borrow_at(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    position: DescriptorPosition,
    address: ValueId,
    destination_place: PlaceId,
    address_index: &std::cell::OnceCell<crate::storage::native_borrows::MachineAddressIndex>,
    return_sources: &mut crate::storage::native_borrows::ReturnSources,
    rules: &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
) -> Option<()> {
    let destination = DescriptorLocation::whole(destination_place);
    let machine_index = address_index
        .get_or_init(|| crate::storage::native_borrows::MachineAddressIndex::new(machine));
    for (at, source) in crate::storage::native_borrows::address_origin_indexed(
        module,
        types,
        None,
        machine_index,
        return_sources,
        address,
    )
    .observed_sources()
    {
        let (location, _, backing) = captured_storage_source_indexed(
            types,
            source.place,
            &source.path,
            machine.structural_place_type(source.place)?,
            at,
        )?;
        if backing == CapturedBacking::StorageAddress {
            rules
                .observations
                .push((position, at, location, destination.clone()));
        }
    }
    Some(())
}

pub(crate) fn residence_rules(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> Option<crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules> {
    let mut rules = crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules::default();
    let address_index = std::cell::OnceCell::new();
    let mut return_sources = crate::storage::native_borrows::ReturnSources::default();
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let position = (block.id, u32::try_from(ordinal).ok()?);
            match &operation.kind {
                element_view_establish_pair_pattern!(source, ..)
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::EstablishReference { source, .. } => {
                    record_residence_capture(
                        types,
                        machine,
                        position,
                        source,
                        operation.result.structural()?.place,
                        &mut rules,
                    )?;
                }
                OperationKind::BorrowAt { address, .. } => {
                    record_residence_borrow_at(
                        module,
                        types,
                        machine,
                        position,
                        *address,
                        operation.result.structural()?.place,
                        &address_index,
                        &mut return_sources,
                        &mut rules,
                    )?;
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
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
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
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. } => {}
            }
        }
    }
    Some(rules)
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn residence_rules_slab(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Option<crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules> {
    let mut rules = crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules::default();
    let address_index = std::cell::OnceCell::new();
    let mut return_sources = crate::storage::native_borrows::ReturnSources::default();
    for (block_position, block_row) in slab.blocks(span).iter().enumerate() {
        let block_id = slab.block_fields(span, block_position).id;
        for (ordinal, operation_row) in slab.block_ops(block_row).iter().enumerate() {
            let position = (block_id, u32::try_from(ordinal).ok()?);
            match operation_row.op_tag()? {
                OpTag::EstablishElementView
                | OpTag::EstablishMutableElementView
                | OpTag::EstablishAccessReference
                | OpTag::EstablishReference => {
                    let destination_place = operation_row.structural_result(slab)?.place;
                    let (element_view_establish_pair_pattern!(source, ..)
                    | OperationKind::EstablishAccessReference { source, .. }
                    | OperationKind::EstablishReference { source, .. }) =
                        operation_row.decode_kind(slab)
                    else {
                        return None;
                    };
                    record_residence_capture(
                        types,
                        machine,
                        position,
                        &source,
                        destination_place,
                        &mut rules,
                    )?;
                }
                OpTag::BorrowAt => {
                    let destination_place = operation_row.structural_result(slab)?.place;
                    let OperationKind::BorrowAt { address, .. } = operation_row.decode_kind(slab)
                    else {
                        return None;
                    };
                    record_residence_borrow_at(
                        module,
                        types,
                        machine,
                        position,
                        address,
                        destination_place,
                        &address_index,
                        &mut return_sources,
                        &mut rules,
                    )?;
                }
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
                | OpTag::UpgradeMutability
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
                | OpTag::ByteSequenceSubslice
                | OpTag::ByteSequencePredicate
                | OpTag::ByteSequenceEqual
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
                | OpTag::ScalarDeclassify
                | OpTag::ReclassifyStorage => {}
            }
        }
    }
    Some(rules)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapturedBacking {
    StorageAddress,    // Direct address of inline/owned storage (or fixed-array window).
    DescriptorPayload, // Backing reached through a descriptor's payload rather than its home slot.
    AccessInterpretation, // Backing reached through an access-projection type.
    ByteWindow,        // Indexed window into a byte sequence.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CapturePurpose {
    Address, // Native address or reference establishment: runtime-indexed arrays must be plain owned shapes.
    Loan, // Ordinary borrow/loan: also allows runtime-indexed `FixedArray`s whose elements carry descriptors.
}

fn classify_captured_storage_source<'t, L: StructuralTypeLookup<'t>>(
    lookup: L,
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
    purpose: CapturePurpose,
) -> Option<(DescriptorLocation, Option<Projection>, CapturedBacking)> {
    let prefix_length = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        .unwrap_or(path.len());
    // A recast of a literal fixed-array window lends the array's storage
    // and starts at the window; the window is the capture's projection.
    if prefix_length == path.len()
        && let Some((window @ StructuralPathSegment::FixedRange { .. }, array)) = path.split_last()
    {
        let location = lookup.resolve_location(source, root_type, array)?;
        let array_type = lookup.resolve_location_type(root_type, &location.path)?;
        if !lookup.is_plain_owned_shape(array_type)
            || !matches!(
                lookup.find_type(array_type)?.shape,
                StructuralTypeShape::FixedArray { .. }
            )
        {
            return None;
        }
        return Some((
            location,
            Some(Projection::new(std::slice::from_ref(window)).at(position)),
            CapturedBacking::StorageAddress,
        ));
    }
    let location = lookup.resolve_location(source, root_type, &path[..prefix_length])?;
    if prefix_length == path.len() {
        return Some((location, None, CapturedBacking::StorageAddress));
    }
    let prefix_type = lookup.resolve_location_type(root_type, &location.path)?;
    let suffix = &path[prefix_length..];
    let prefix_shape = &lookup.find_type(prefix_type)?.shape;
    let capture = if matches!(prefix_shape, StructuralTypeShape::ByteSequence(_)) {
        CapturedBacking::ByteWindow
    } else if lookup.is_plain_owned_shape(prefix_type)
        || (purpose == CapturePurpose::Loan
            && matches!(prefix_shape, StructuralTypeShape::FixedArray { .. }))
    {
        // Borrowing an array element captures its storage and selector even when
        // the element holds descriptors. That does not make the array plain
        // owned storage for native addresses or reference establishment.
        CapturedBacking::StorageAddress
    } else if lookup.is_descriptor_type(prefix_type) {
        CapturedBacking::DescriptorPayload
    } else if lookup.is_access_projection_type(prefix_type) {
        CapturedBacking::AccessInterpretation
    } else {
        return None;
    };
    if matches!(capture, CapturedBacking::ByteWindow)
        && suffix.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return None;
    }
    if lookup.runtime_path_tip(prefix_type, suffix).is_none()
        && !lookup.has_primitive_projection(prefix_type, suffix)
    {
        return None;
    }
    Some((
        location,
        Some(Projection::new(suffix).at(position)),
        capture,
    ))
}

pub(crate) fn captured_storage_source_indexed(
    types: &StructuralTypeIndex<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
) -> Option<(DescriptorLocation, Option<Projection>, CapturedBacking)> {
    classify_captured_storage_source(
        types,
        source,
        path,
        root_type,
        position,
        CapturePurpose::Address,
    )
}

pub(crate) fn borrowed_source_projection(
    types: &StructuralTypeIndex<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
) -> Option<(DescriptorLocation, Option<Projection>)> {
    let (location, projection, _) = classify_captured_storage_source(
        types,
        source,
        path,
        root_type,
        position,
        CapturePurpose::Loan,
    )?;
    Some((location, projection))
}

impl DescriptorMachine {
    fn native_observation_with<'t, L: StructuralTypeLookup<'t>>(
        &self,
        lookup: L,
        at: DescriptorPosition,
        source: &StructuralArgument,
    ) -> Option<NativeAddressObservation> {
        let root = *self.place_types.get(&source.place)?;
        let (location, projection, capture) = classify_captured_storage_source(
            lookup,
            source.place,
            &source.path,
            root,
            at,
            CapturePurpose::Address,
        )?;
        Some(NativeAddressObservation {
            at,
            location,
            projection,
            storage_address: capture == CapturedBacking::StorageAddress,
            pointee: lookup
                .runtime_path_tip(root, &source.path)
                .map(|row| row.id),
        })
    }

    fn native_address_actual_with<'a, 't, L: StructuralTypeLookup<'t>>(
        &self,
        lookup: L,
        parameter: ValueId,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<NativeAddressActual> {
        Some(NativeAddressActual {
            parameter,
            exact,
            parameters,
            opaque,
            sources: sources
                .into_iter()
                .map(|(at, source)| self.native_observation_with(lookup, at, source))
                .collect::<Option<Vec<_>>>()?,
        })
    }

    fn native_address_borrow_with<'a, 't, L: StructuralTypeLookup<'t>>(
        &mut self,
        lookup: L,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        let destination = DescriptorLocation::whole(result.place);
        let referent = match &lookup.find_type(result.structural_type)?.shape {
            StructuralTypeShape::Reference { referent, .. } => Some(*referent),
            shape if shape.native_slice_access().is_some() => None,
            _ => return None,
        };
        let mut known = false;
        let mut needs_native_formation = false;
        let mut reads = Vec::new();
        for (at, source) in sources {
            known = true;
            let mut observed = self.native_observation_with(lookup, at, source)?;
            let enclosing = !exact || referent.is_none() || observed.pointee != referent;
            needs_native_formation |= enclosing;
            if enclosing {
                observed.projection = Some(
                    observed
                        .projection
                        .unwrap_or_else(|| Projection::new(&[]))
                        .into_native_enclosing_storage(),
                );
            }
            reads.push(observed);
        }
        if known {
            step.native_borrow = Some(std::sync::Arc::new((destination.clone(), reads)));
        }
        self.originations
            .retain_key(&position, |(location, _)| location != &destination);
        if !known || opaque || needs_native_formation || !parameters.is_empty() {
            self.originations.push(
                position,
                (
                    destination,
                    DescriptorCallOrigin::NativeAddress {
                        opaque,
                        exact_parameters: exact,
                        parameters,
                        machine: self.id,
                        operation,
                        place: result.place,
                        carrier: result.structural_type,
                        projection: Projection::new(&[]),
                    },
                ),
            );
        }
        Some(())
    }

    fn mutability_upgrade_with<'t, L: StructuralTypeLookup<'t>>(
        &mut self,
        lookup: L,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        let query = lookup.contents_query(
            source.place,
            *self.place_types.get(&source.place)?,
            &source.path,
        )?;
        let source = query.observation();
        let destination = DescriptorLocation::whole(result.place);
        step.replace_value_inputs([source.clone()]);
        step.derivations.push((source.clone(), destination.clone()));
        self.originations
            .retain_key(&position, |(location, _)| location != &destination);
        self.contents_queries
            .insert((position, source.clone(), destination.clone()), query);
        self.projections
            .insert((position, source, destination), Projection::upgraded());
        Some(())
    }

    /// A known address follows the storage that produced it. A native address
    /// whose backing the caller asserts has its own formation identity.
    pub fn native_address_borrow<'a>(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        self.native_address_borrow_with(
            types, position, step, operation, result, sources, exact, parameters, opaque,
        )
    }

    /// A mutability upgrade derives a new exclusive loan of the same referent.
    /// The receiver's reference retains its bound and its actual input provenance.
    pub fn mutability_upgrade(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        self.mutability_upgrade_with(types, position, step, source, result)
    }

    pub(crate) fn native_address_actual_indexed<'a>(
        &self,
        types: &StructuralTypeIndex<'_>,
        _position: DescriptorPosition,
        parameter: ValueId,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<NativeAddressActual> {
        self.native_address_actual_with(types, parameter, sources, exact, parameters, opaque)
    }

    pub fn native_address_borrow_indexed<'a>(
        &mut self,
        types: &StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        self.native_address_borrow_with(
            types, position, step, operation, result, sources, exact, parameters, opaque,
        )
    }

    pub fn mutability_upgrade_indexed(
        &mut self,
        types: &StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        self.mutability_upgrade_with(types, position, step, source, result)
    }
}
