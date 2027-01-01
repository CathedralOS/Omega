// Resolves constant-index view reads and writes to their underlying inline array cell or canonical incoming view cell.
use super::super::reads::read_selectors::{fixed_index, selector_literal};
use super::super::{
    BlockId, Checked, Construct, DescriptorAnalysis, Lineage, MachineTables, Operation,
    OperationKind, Segment, Shape, Storage, StructuralPathSegment, StructuralTypeShape, ValueId,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::DescriptorPosition;
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

pub(in crate::storage::places) struct ViewAccess {
    pub(in crate::storage::places) descriptor: Lineage,
    pub(in crate::storage::places) selected: Lineage,
    pub(in crate::storage::places) stored_value: Option<ValueId>, // `Some` for writes, `None` for reads.
    pub(in crate::storage::places) wide_byte_access: bool, // True for multi-byte (`u32`/`u64`) byte-sequence reads that cannot collapse to one `u8` cell.
}

impl<'a> Storage<'a> {
    /// A view operation stores the descriptor path, selector and element path
    /// separately. Reconstruct the same cell a contract selects at the call.
    pub(in crate::storage::places) fn indexed_view_access(
        &self,
        operation: &Operation,
    ) -> Checked<Option<ViewAccess>> {
        let concerns = Construct::Operation(operation.id);
        let field_source;
        let (source, index, obligation, element_path, stored_value) = match &operation.kind {
            OperationKind::ByteSequenceRead {
                source,
                index,
                obligation,
                ..
            } => (source, *index, *obligation, &[][..], None),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                obligation,
                ..
            } => {
                field_source = self.byte_field_argument(*source, path, *field, concerns)?;
                (&field_source, *index, *obligation, &[][..], None)
            }
            OperationKind::ElementViewRead {
                source,
                index,
                obligation,
                path,
                ..
            } => (source, *index, *obligation, path.as_slice(), None),
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                obligation,
                ..
            } => (destination, *index, *obligation, &[][..], Some(*value)),
            OperationKind::ElementViewWrite {
                destination,
                index,
                value,
                obligation,
                path,
                ..
            } => (
                destination,
                *index,
                *obligation,
                path.as_slice(),
                Some(*value),
            ),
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
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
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
            | OperationKind::AtomicFence { .. } => return Ok(None),
        };
        let descriptor = self.argument(source, concerns)?;
        // A selector needs no further field resolution. A trailing fixed range
        // still needs the full path check for its required presentation.
        let selected = if element_path.is_empty()
            && !matches!(
                source.path.last(),
                Some(StructuralPathSegment::FixedRange { .. })
            ) {
            let cell = descriptor.beneath(&[Segment::RuntimeIndex { selector: index }]);
            self.shape(&cell, concerns)?;
            cell
        } else {
            let mut path = Vec::with_capacity(source.path.len() + 1 + element_path.len());
            path.extend_from_slice(&source.path);
            path.push(StructuralPathSegment::RuntimeIndex { index, obligation });
            path.extend_from_slice(element_path);
            self.stored_at(source.place, &path, concerns)?
        };
        let wide_byte_access = match &operation.kind {
            OperationKind::ByteSequenceRead { .. } => {
                operation.result.scalar_ref().is_some_and(|result| {
                    !matches!(
                        result.scalar_type,
                        semantic_vocabulary::ScalarType::Integer(integer)
                            if integer.bits() == Some(8)
                    )
                })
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
            | OperationKind::AtomicFence { .. } => false,
        };
        Ok(Some(ViewAccess {
            descriptor,
            selected,
            stored_value,
            wide_byte_access,
        }))
    }

    pub(in crate::storage::places) fn captured_array_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        view: &Lineage,
        index: u64,
        point: (BlockId, usize),
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Machine;
        let Some(row) = self.projection_type(view, concerns) else {
            return Ok(None);
        };
        let view_type = &self.declaration(row, concerns)?.shape;
        if !view_type.is_view_descriptor() {
            return Ok(None);
        }
        let Some((_, origin)) = self.single_view_origin(references, view, point) else {
            return Ok(None);
        };
        self.array_cell_from_origin(view_type, &origin, index)
    }

    fn single_view_origin(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        view: &Lineage,
        point: (BlockId, usize),
    ) -> Option<(DescriptorPosition, DescriptorSourceOrigin)> {
        let location = view.descriptor_location()?;
        let at = self.descriptor_position(point)?;
        let mut origins = references.symbolic_source_origins(self.machine, at, &location)?;
        if origins.len() != 1 {
            return None;
        }
        Some((at, origins.pop()?))
    }

    fn array_cell_from_origin(
        &self,
        view_type: &StructuralTypeShape,
        origin: &DescriptorSourceOrigin,
        index: u64,
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Machine;
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, projection }) =
            origin
        else {
            return Ok(None);
        };
        let selected = projection.then(&Projection::new(&[StructuralPathSegment::FixedIndex(
            index,
        )]));
        let Some((cell, element)) = self.fixed_array_cell(*source, &selected, concerns)? else {
            return Ok(None);
        };
        let same_element = match view_type {
            StructuralTypeShape::ElementView {
                element: viewed, ..
            } => *viewed == element,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                super::byte_views::is_plain_byte_element(self.declaration(element, concerns)?)
            }
        };
        Ok(same_element.then_some(cell))
    }

    /// Resolve a runtime-indexed access through a zero-offset view of a local
    /// fixed array: if index 0 lands on `FixedIndex(0)` of the array (no
    /// non-zero subslice offset) with matching element type, the runtime
    /// selector addresses `RuntimeIndex { selector }` of that exact array.
    fn array_runtime_cell_from_origin(
        &self,
        view_type: &StructuralTypeShape,
        origin: &DescriptorSourceOrigin,
        selector: ValueId,
    ) -> Checked<Option<Lineage>> {
        let Some(mut zero_cell) = self.array_cell_from_origin(view_type, origin, 0)? else {
            return Ok(None);
        };
        if zero_cell.segments.last() != Some(&Segment::FixedIndex(0)) {
            return Ok(None);
        }
        *zero_cell.segments.last_mut().expect("non-empty segments") =
            Segment::RuntimeIndex { selector };
        Ok(Some(zero_cell))
    }

    /// Resolve an indexed access directly through a single un-subsliced
    /// incoming view descriptor (no local wrapper, no subslice window, no alias
    /// join). Because every later overlapping mutation through any derived
    /// subslice, alias, or call logs on this same canonical incoming view, cell-
    /// level `FixedIndex` and `RuntimeIndex` tracking stays sound.
    fn captured_incoming_view_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        view: &Lineage,
        index_segment: Segment,
        point: (BlockId, usize),
        at: DescriptorPosition,
        origin: &DescriptorSourceOrigin,
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Machine;
        // An exact descriptor with one incoming origin already identifies
        // its payload. Only a backing argument needs region expansion.
        let incoming = match origin {
            DescriptorSourceOrigin::IncomingSlot(_) => self.incoming_view_backing(origin, concerns),
            DescriptorSourceOrigin::IncomingContents { query, projection }
                if *projection == Projection::new(&[]) && query.exact_location().is_some() =>
            {
                self.incoming_view_backing(origin, concerns)
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) if *projection == Projection::new(&[])
                && self
                    .root_type(*source, concerns)
                    .ok()
                    .and_then(|row| self.declaration(row, concerns).ok())
                    .is_some_and(|declaration| declaration.shape.is_view_descriptor()) =>
            {
                let Ok(mut backings) = self.payload_backings(references, view, at, concerns) else {
                    return Ok(None);
                };
                if backings.len() != 1 {
                    return Ok(None);
                }
                let Some(super::view_payloads::PayloadBacking::IncomingView(place)) =
                    backings.pop()
                else {
                    return Ok(None);
                };
                Ok(place)
            }
            DescriptorSourceOrigin::OwnerBacking(_)
            | DescriptorSourceOrigin::Provider(_)
            | DescriptorSourceOrigin::Backing(_)
            | DescriptorSourceOrigin::IncomingContents { .. } => return Ok(None),
        };
        let Ok(mut incoming) = incoming else {
            return Ok(None);
        };
        let descriptor_backing = self.backing(references, view, point.0, point.1, concerns)?;
        let exact_forwarded_block_param = view.segments.is_empty()
            && incoming.segments.is_empty()
            && matches!(
                self.root_kind(view.root, concerns)?,
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
            )
            && matches!(
                self.root_kind(incoming.root, concerns)?,
                semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
            )
            && descriptor_backing.single_place() == Some(view);
        if descriptor_backing.single_place() != Some(&incoming) && !exact_forwarded_block_param {
            return Ok(None);
        }
        incoming.segments.push(index_segment);
        Ok(Some(incoming))
    }

    /// Canonicalizes an element projection (`FixedIndex` or `RuntimeIndex`) on
    /// a view-typed `BlockParameter` whose sole symbolic origin at `point` is
    /// an exact, un-subsliced incoming view parameter. Descriptor-level paths
    /// (`[]`, `[Extent]`) stay on the block parameter so descriptor extent and
    /// loan identity remain local to the block parameter.
    pub(in crate::storage::places) fn forwarded_incoming_view_element(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Lineage>> {
        let Some((first @ (Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }), tail)) =
            place.segments.split_first()
        else {
            return Ok(None);
        };
        if !matches!(
            self.root_kind(place.root, concerns)?,
            semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
        ) {
            return Ok(None);
        }
        let view = Lineage {
            root: place.root,
            segments: Vec::new(),
        };
        let is_view = match self.shape(&view, concerns)? {
            Shape::View => true,
            Shape::Typed(row) => self.declaration(row, concerns)?.shape.is_view_descriptor(),
            Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::Payload(_) => {
                false
            }
        };
        if !is_view {
            return Ok(None);
        }
        let Some((at, origin)) = self.single_view_origin(references, &view, point) else {
            return Ok(None);
        };
        let Some(mut cell) =
            self.captured_incoming_view_cell(references, &view, *first, point, at, &origin)?
        else {
            return Ok(None);
        };
        cell.segments.extend_from_slice(tail);
        Ok(Some(cell))
    }

    pub(in crate::storage::places) fn captured_access_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        access: &ViewAccess,
        point: (BlockId, usize),
    ) -> Checked<Option<Lineage>> {
        let Some((Segment::RuntimeIndex { selector }, tail)) = access
            .selected
            .segments
            .get(access.descriptor.segments.len()..)
            .and_then(|path| path.split_first())
        else {
            return Ok(None);
        };
        let literal_index = selector_literal(self, tables, *selector).and_then(fixed_index);
        let view = &access.descriptor;
        let concerns = Construct::Machine;
        let view_type = match self.shape(view, concerns)? {
            Shape::View => None,
            Shape::Typed(row) => {
                let shape = &self.declaration(row, concerns)?.shape;
                if !shape.is_view_descriptor() {
                    return Ok(None);
                }
                Some(shape)
            }
            Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::Payload(_) => {
                return Ok(None);
            }
        };
        let Some((at, origin)) = self.single_view_origin(references, view, point) else {
            return Ok(None);
        };
        let cell = match literal_index {
            Some(index) => {
                if let Some(shape) = view_type
                    && let Some(cell) = self.array_cell_from_origin(shape, &origin, index)?
                {
                    Some(cell)
                } else {
                    self.captured_incoming_view_cell(
                        references,
                        view,
                        Segment::FixedIndex(index),
                        point,
                        at,
                        &origin,
                    )?
                }
            }
            None => {
                if let Some(shape) = view_type
                    && let Some(cell) =
                        self.array_runtime_cell_from_origin(shape, &origin, *selector)?
                {
                    Some(cell)
                } else {
                    self.captured_incoming_view_cell(
                        references,
                        view,
                        Segment::RuntimeIndex {
                            selector: *selector,
                        },
                        point,
                        at,
                        &origin,
                    )?
                }
            }
        };
        Ok(cell.map(|mut cell| {
            cell.segments.extend_from_slice(tail);
            cell
        }))
    }
}
