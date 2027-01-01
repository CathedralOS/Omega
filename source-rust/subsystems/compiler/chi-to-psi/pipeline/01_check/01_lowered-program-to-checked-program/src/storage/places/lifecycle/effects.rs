// Classifies operation and terminator storage reads/writes, judges initialization and active sum-case payload access, and validates dispatch rosters.

use super::super::*;

impl<'a> Storage<'a> {
    /// The places an operation reads whole or by one leaf.
    pub(in crate::storage::places) fn operation_uses(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        if let Some(leaf) = self.read_leaf(operation)? {
            return Ok(vec![leaf]);
        }
        if let Some(source) = self.moved_source(operation)? {
            return Ok(vec![source]);
        }
        match &operation.kind {
            OperationKind::AtomicAccess { place, path, .. } => {
                // Even a store selects the atomic operation on a shared receiver.
                if !self.storage_access(*place, path, concerns, StructuralAccess::SharedBorrow)? {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "an atomic operation requires a readable receiver",
                    ));
                }
                Ok(vec![self.stored_at(*place, path, concerns)?])
            }
            OperationKind::StructuralLeafCopy { source, path } => {
                Ok(vec![self.observed(*source, path, concerns)?])
            }
            OperationKind::DecomposeStructuralValue { subject }
            | OperationKind::FixedArrayLength { source: subject } => {
                Ok(vec![self.observed_argument(subject, concerns)?])
            }
            OperationKind::UpgradeMutability { source }
            | OperationKind::ReclassifyStorage { source }
            | OperationKind::EstablishReference { source, .. }
            | OperationKind::EstablishAccessReference { source, .. } => {
                Ok(vec![self.argument(source, concerns)?])
            }
            OperationKind::ReleaseReference { source, path } => {
                Ok(vec![self.stored_at(*source, path, concerns)?])
            }
            // structural_access.md: "The source must be readable and
            // established on every incoming path."
            OperationKind::StructuralCaseMembership { source, path, .. } => {
                Ok(vec![self.observed(*source, path, concerns)?])
            }
            kind @ (OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishStructuralCase { .. })
                if kind.constructor_arguments().next().is_some() =>
            {
                kind.constructor_arguments()
                    .map(|argument| self.observed_argument(argument, concerns))
                    .collect()
            }
            OperationKind::StoreStructuralField { value, .. } => {
                Ok(vec![self.observed_argument(value, concerns)?])
            }
            // The stored descriptor is read whole from its own root.
            OperationKind::StructuralByteViewFieldStore { source, .. } => {
                Ok(vec![self.stored_at(*source, &[], concerns)?])
            }
            // A byte is read through the view's descriptor, so the projected
            // descriptor is read where its byte is.
            OperationKind::ByteSequenceRead { source, .. }
            | OperationKind::ByteSequenceWrite {
                destination: source,
                ..
            } => Ok(vec![self.argument(source, concerns)?]),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            } => Ok(vec![self.argument(
                &self.byte_field_argument(*source, path, *field, concerns)?,
                concerns,
            )?]),
            OperationKind::PackedIntegerBinary { left, right, .. }
            | OperationKind::PackedFloatBinary { left, right, .. } => Ok(vec![
                self.observed_argument(left, concerns)?,
                self.observed_argument(right, concerns)?,
            ]),
            OperationKind::PackedIntegerTernary {
                a: first,
                b: second,
                c: third,
                ..
            }
            | OperationKind::PackedFloatTernary {
                a: first,
                b: second,
                c: third,
                ..
            } => Ok(vec![
                self.observed_argument(first, concerns)?,
                self.observed_argument(second, concerns)?,
                self.observed_argument(third, concerns)?,
            ]),
            OperationKind::PackedIntegerUnary { source, .. }
            | OperationKind::PackedFloatUnary { source, .. } => {
                Ok(vec![self.observed_argument(source, concerns)?])
            }
            // Predicate and equality reads keep each operand's exact field
            // path, rather than treating its containing root as the view.
            OperationKind::ByteSequenceEqual { .. }
            | OperationKind::ByteSequencePredicate { .. } => self
                .byte_observation_operands(operation)?
                .into_iter()
                .flatten()
                .map(|operand| {
                    self.argument(&self.byte_operand_argument(operand, concerns)?, concerns)
                })
                .collect(),
            OperationKind::StructuralCaseLeafCopy { source, path } => {
                Ok(vec![self.canonical_observed(*source, path, concerns)?])
            }
            // A call's record arguments; every other operation reads no
            // storage, by the lowered form's own accessor.
            kind @ OperationKind::CpuSupports { .. }
            | kind @ OperationKind::ActivateTaskRegister { .. }
            | kind @ OperationKind::ReadTaskRegister { .. }
            | kind @ OperationKind::ReloadSegmentDescriptors { .. }
            | kind @ OperationKind::ReadSegmentSelector { .. }
            | kind @ OperationKind::ReadScalarApplication { .. }
            | kind @ OperationKind::EstablishNativeCodeLayout { .. }
            | kind @ OperationKind::MachineAddress { .. }
            | kind @ OperationKind::BorrowAt { .. }
            | kind @ OperationKind::StorageAddress { .. }
            | kind @ OperationKind::StorageAlignment { .. }
            | kind @ OperationKind::GlobalDescriptorTable { .. }
            | kind @ OperationKind::FxState { .. }
            | kind @ OperationKind::EstablishScalarArray { .. }
            | kind @ OperationKind::EstablishActivationClaim { .. }
            | kind @ OperationKind::ReleaseActivationClaim { .. }
            | kind @ OperationKind::SplitActivationClaim { .. }
            | kind @ OperationKind::MergeActivationClaim { .. }
            | kind @ OperationKind::EstablishStructuralArray { .. }
            | kind @ OperationKind::EstablishZeroedStructural { .. }
            | kind @ OperationKind::EstablishStructuralLocal { .. }
            | kind @ OperationKind::EstablishPrimitiveLocal { .. }
            | kind @ OperationKind::PrimitiveScalarRead { .. }
            | kind @ OperationKind::StructuralByteSequenceFieldLength { .. }
            | kind @ OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | kind @ OperationKind::WriteOnlyPrimitiveStore { .. }
            | kind @ OperationKind::ByteSequenceStore { .. }
            | kind @ OperationKind::StructuralByteSequenceFieldStore { .. }
            | kind @ OperationKind::StructuralScalarFieldStore { .. }
            | kind @ OperationKind::MoveStructuralField { .. }
            | kind @ OperationKind::EstablishScalarCase { .. }
            | kind @ OperationKind::EstablishStructuralCase { .. }
            | kind @ OperationKind::MoveStructuralValue { .. }
            | kind @ OperationKind::TransformContent { .. }
            | kind @ OperationKind::EstablishByteSequenceConcatenation { .. }
            | kind @ OperationKind::EstablishByteSequenceLiteral { .. }
            | kind @ OperationKind::ByteSequenceLength { .. }
            | kind @ OperationKind::ByteSequenceSubslice { .. }
            | kind @ OperationKind::EstablishElementView { .. }
            | kind @ OperationKind::EstablishMutableElementView { .. }
            | kind @ OperationKind::ElementViewLength { .. }
            | kind @ OperationKind::ElementViewRead { .. }
            | kind @ OperationKind::ElementViewSubslice { .. }
            | kind @ OperationKind::ElementViewFixedArray { .. }
            | kind @ OperationKind::ElementViewWrite { .. }
            | kind @ OperationKind::EstablishTrivialAffineLocal { .. }
            | kind @ OperationKind::EstablishRecord { .. }
            | kind @ OperationKind::SelectMachine { .. }
            | kind @ OperationKind::CallMachine { .. }
            | kind @ OperationKind::Call { .. }
            | kind @ OperationKind::CallUnit { .. }
            | kind @ OperationKind::CallStructuralScalar { .. }
            | kind @ OperationKind::CallStructural { .. }
            | kind @ OperationKind::CallStructuralWithScalarArguments { .. }
            | kind @ OperationKind::BoundaryCall { .. }
            | kind @ OperationKind::PortWrite { .. }
            | kind @ OperationKind::RegisterAccess { .. }
            | kind @ OperationKind::IntegerConstant { .. }
            | kind @ OperationKind::BooleanConstant { .. }
            | kind @ OperationKind::IeeeFloatConstant { .. }
            | kind @ OperationKind::FloatResultPolicy { .. }
            | kind @ OperationKind::IeeeFloatCompare { .. }
            | kind @ OperationKind::ScalarRepresentationView { .. }
            | kind @ OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | kind @ OperationKind::ScalarStructuralField { .. }
            | kind @ OperationKind::BooleanNot { .. }
            | kind @ OperationKind::BooleanEqual { .. }
            | kind @ OperationKind::IntegerEqual { .. }
            | kind @ OperationKind::IntegerLessThan { .. }
            | kind @ OperationKind::IntegerLessOrEqual { .. }
            | kind @ OperationKind::IntegerBitwiseNot { .. }
            | kind @ OperationKind::IntegerBitOp { .. }
            | kind @ OperationKind::IntegerWiden { .. }
            | kind @ OperationKind::IntegerExactCast { .. }
            | kind @ OperationKind::IntegerBitwiseAnd { .. }
            | kind @ OperationKind::IntegerBitwiseOr { .. }
            | kind @ OperationKind::IntegerBitwiseXor { .. }
            | kind @ OperationKind::WrappingIntegerShiftLeft { .. }
            | kind @ OperationKind::WrappingIntegerShiftRight { .. }
            | kind @ OperationKind::ExactIntegerShiftLeft { .. }
            | kind @ OperationKind::ExactIntegerShiftRight { .. }
            | kind @ OperationKind::ExactIntegerAdd { .. }
            | kind @ OperationKind::ExactIntegerSubtract { .. }
            | kind @ OperationKind::ExactIntegerMultiply { .. }
            | kind @ OperationKind::ExactIntegerDivide { .. }
            | kind @ OperationKind::ExactIntegerRemainder { .. }
            | kind @ OperationKind::WrappingIntegerDivide { .. }
            | kind @ OperationKind::WrappingIntegerRemainder { .. }
            | kind @ OperationKind::SaturatingIntegerDivide { .. }
            | kind @ OperationKind::SaturatingIntegerRemainder { .. }
            | kind @ OperationKind::WrappingIntegerAdd { .. }
            | kind @ OperationKind::SaturatingIntegerAdd { .. }
            | kind @ OperationKind::WrappingIntegerSubtract { .. }
            | kind @ OperationKind::SaturatingIntegerSubtract { .. }
            | kind @ OperationKind::WrappingIntegerMultiply { .. }
            | kind @ OperationKind::SaturatingIntegerMultiply { .. }
            | kind @ OperationKind::TrappingInteger { .. }
            | kind @ OperationKind::ScalarSelect { .. }
            | kind @ OperationKind::ScalarClassify { .. }
            | kind @ OperationKind::ScalarDeclassify { .. }
            | kind @ OperationKind::AtomicFence { .. } => kind
                .structural_arguments()
                .iter()
                .map(|argument| self.argument(argument, concerns))
                .collect(),
        }
    }

    /// Both owned transport and an exclusive storage window read exactly the
    /// region they vacate. The same source drives the read check and write log.
    pub(in crate::storage::places) fn moved_source(
        &self,
        operation: &Operation,
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        match &operation.kind {
            OperationKind::MoveStructuralValue { source } => {
                self.observed_argument(source, concerns).map(Some)
            }
            OperationKind::ReclassifyStorage { source }
                if source.access == StructuralAccess::Owned =>
            {
                self.observed_argument(source, concerns).map(Some)
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => {
                self.require_readable(*source, path, concerns)?;
                self.projected_storage(*source, path, *field, concerns)
                    .map(Some)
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
            | OperationKind::AtomicFence { .. } => Ok(None),
        }
    }

    pub(in crate::storage::places) fn projected_storage(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        concerns: Construct,
    ) -> Checked<Lineage> {
        let mut selected = self.stored_at(root, path, concerns)?;
        if let Some(field) = field {
            selected.segments.push(Segment::Field(field));
            self.shape(&selected, concerns)?;
        }
        Ok(selected)
    }

    /// The explicit field destination, used to state that field's invariant.
    /// This is not an inventory of call effects or owned consumption.
    pub(in crate::storage::places) fn field_destination(
        &self,
        operation: &Operation,
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        let (destination, path, field) = match &operation.kind {
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => (destination, path, Some(*field)),
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                ..
            }
            | OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            } => (destination, path, *field),
            OperationKind::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => (destination, path, None),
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
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::MoveStructuralField { .. }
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
            | OperationKind::AtomicFence { .. } => return Ok(None),
        };
        self.projected_storage(*destination, path, field, concerns)
            .map(Some)
    }

    /// Every storage change uses the already derived write log, including
    /// call writes and scalar homes. Owned operands also relinquish their
    /// storage; a live shared loan forbids that move just as it forbids a write.
    pub(in crate::storage::places) fn operation_changes(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<StorageEffect>> {
        let concerns = Construct::Operation(operation.id);
        let payloads = self.call_payload_arguments(operation)?;
        let may_upgrade = payloads
            .iter()
            .any(|(access, _, _)| *access == StructuralAccess::SharedBorrow)
            && self.native_write_ceiling(operation, concerns)?.0;
        let is_call = operation.kind.declared_invocation().is_some()
            || operation.kind.callable_invocation().is_some();
        let lenders = if is_call {
            operation
                .kind
                .structural_arguments()
                .iter()
                .map(|argument| Ok((argument.access, self.argument(argument, concerns)?)))
                .collect::<Checked<Vec<_>>>()?
        } else {
            Vec::new()
        };
        // Only the write-only arguments of this call lend the destination.
        let write_only = |destination: &Lineage| {
            let mut covering = lenders.iter().filter(|(_, place)| {
                place.root == destination.root && destination.segments.starts_with(&place.segments)
            });
            covering.clone().next().is_some()
                && covering.all(|(access, _)| *access == StructuralAccess::WriteOnlyBorrow)
        };
        let mut changes = Vec::new();
        for row in self.operation_writes(operation.id)? {
            if matches!(
                row.stored,
                Stored::MayChange(MutationSource::RetainedMutableLoan)
            ) {
                // Reaching-value invalidation when a retained mutable loan
                // ends is authorized by that loan itself, not a conflicting
                // external write to the borrowed backing.
                continue;
            }
            if matches!(row.stored, Stored::MayChange(MutationSource::SharedAtomic)) {
                changes.push(StorageEffect::CallWrite {
                    place: row.destination.clone(),
                    backing: row.backing.clone(),
                    access: CallWriteAccess::SharedAtomic,
                });
                continue;
            }
            if matches!(
                row.stored,
                Stored::MayChange(MutationSource::NativeAddress(_))
            ) {
                changes.push(StorageEffect::NativeWrite(
                    row.destination.clone(),
                    row.backing.clone(),
                ));
                continue;
            }
            if let Some((_, payload, payload_path)) =
                payloads.iter().find(|(access, payload, _)| {
                    *access != StructuralAccess::SharedBorrow
                        && row.destination.root == payload.root
                        && row.destination.segments.starts_with(&payload.segments)
                })
            {
                let path =
                    self.payload_effect_path(&row.destination, payload, payload_path, concerns)?;
                changes.push(StorageEffect::Payload {
                    place: row.destination.clone(),
                    path,
                });
            } else if is_call
                && matches!(
                    row.stored,
                    Stored::Established | Stored::IdentityTransfer(_)
                )
            {
                changes.push(StorageEffect::CallWrite {
                    place: row.destination.clone(),
                    backing: row.backing.clone(),
                    access: if may_upgrade
                        && payloads.iter().any(|(access, place, _)| {
                            *access == StructuralAccess::SharedBorrow && place == &row.destination
                        }) {
                        CallWriteAccess::BorrowUpgrade
                    } else if write_only(&row.destination) {
                        CallWriteAccess::WriteOnly
                    } else {
                        CallWriteAccess::Ordinary
                    },
                });
            } else {
                changes.push(StorageEffect::Storage(row.destination.clone()));
            }
        }
        // A provider field has no original guest address in the reaching-write
        // log. The store still touches its declared destination for loan checking.
        if changes.is_empty()
            && matches!(
                operation.kind,
                OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
            )
            && let Some(destination) = self.field_destination(operation)?
        {
            changes.push(StorageEffect::Storage(destination));
        }
        if let OperationKind::ByteSequenceWrite { destination, .. } = &operation.kind {
            // The payload changes even though the descriptor has no store
            // row. Retained loans protect that backing against this write.
            changes.push(StorageEffect::Payload {
                place: self.argument(destination, concerns)?,
                path: destination.path.to_vec(),
            });
        }
        if let OperationKind::ReleaseActivationClaim { source, .. } = &operation.kind {
            // Releasing a claim returns its bytes to activation storage.
            // Retained loans of those bytes must end first
            // (resources/activation_storage.md, "Custody").
            changes.push(StorageEffect::Payload {
                place: self.argument(source, concerns)?,
                path: source.path.to_vec(),
            });
        }
        for argument in operation
            .kind
            .constructor_arguments()
            .chain(operation.kind.structural_arguments())
            .filter(|argument| argument.access == terminal_psi::StructuralAccess::Owned)
        {
            changes.push(StorageEffect::Storage(self.argument(argument, concerns)?));
        }
        if let OperationKind::DecomposeStructuralValue { subject } = &operation.kind {
            changes.push(StorageEffect::Storage(self.argument(subject, concerns)?));
        }
        if let OperationKind::StoreStructuralField { value, .. } = &operation.kind
            && value.access == terminal_psi::StructuralAccess::Owned
        {
            changes.push(StorageEffect::Storage(self.argument(value, concerns)?));
        }
        Ok(changes)
    }

    fn payload_effect_path(
        &self,
        destination: &Lineage,
        payload: &Lineage,
        payload_path: &[StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<Vec<StructuralPathSegment>> {
        if destination.segments.is_empty() {
            return Ok(Vec::new());
        }
        if destination.segments.len() == payload.segments.len() {
            return Ok(payload_path.to_vec());
        }
        if let Some(location) = destination.descriptor_location()
            && let Some(path) = self
                .type_index
                .descriptor_path(self.root_type(destination.root, concerns)?, &location.path)
        {
            return Ok(path);
        }
        let mut full_path = payload_path.to_vec();
        let tail = &destination.segments[payload.segments.len()..];
        let mut current = payload.clone();
        for segment in tail {
            match segment {
                Segment::AnyElement => {
                    full_path.push(StructuralPathSegment::AllElements);
                    current.segments.push(*segment);
                }
                Segment::Referent
                | Segment::Field(_)
                | Segment::Case(_)
                | Segment::FixedIndex(_)
                | Segment::FixedRange { .. }
                | Segment::RepresentationView { .. } => {
                    let Shape::Typed(tip_type) = self.shape(&current, concerns)? else {
                        return Err(self
                            .foreign(concerns, "payload effect lost its canonical storage path"));
                    };
                    let step = self
                        .type_index
                        .descriptor_path(tip_type, std::slice::from_ref(segment))
                        .ok_or_else(|| {
                            self.foreign(concerns, "payload effect lost its canonical storage path")
                        })?;
                    full_path.extend(step);
                    current.segments.push(*segment);
                }
                Segment::RuntimeIndex { .. } | Segment::Extent | Segment::UnknownContents => {
                    return Err(
                        self.foreign(concerns, "payload effect lost its canonical storage path")
                    );
                }
            }
        }
        Ok(full_path)
    }

    /// What a block's terminator reads and changes, judged against retained
    /// loans as an operation's effects are. A dispatch or an empty-domain
    /// observation reads its subject; an owned transfer on an edge or a
    /// return relinquishes its storage; a borrowed argument is read, and an
    /// exclusive one may also be changed by the callee. Cleanup actions are
    /// judged on their own rosters.
    pub(in crate::storage::places) fn terminator_effects(
        &self,
        block: &Block,
    ) -> Checked<(Vec<Lineage>, Vec<Lineage>)> {
        let mut reads = Vec::new();
        let mut changes = Vec::new();
        if let Terminator::StructuralCase { source, path, .. } = &block.terminator {
            reads.push(self.stored_at(*source, path, Construct::Block(block.id))?);
        }
        let mut transfer = |argument: &StructuralArgument, concerns: Construct| -> Checked<()> {
            let place = self.argument(argument, concerns)?;
            match argument.access {
                StructuralAccess::Owned => changes.push(place),
                StructuralAccess::SharedBorrow => reads.push(place),
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    reads.push(place.clone());
                    changes.push(place);
                }
            }
            Ok(())
        };
        for (edge, arguments) in block.terminator.successor_storage_transfers() {
            for argument in arguments {
                transfer(argument, Construct::Edge(edge))?;
            }
        }
        match &block.terminator {
            Terminator::EliminateEmpty { edge, source, path } => {
                reads.push(self.stored_at(*source, path, Construct::Edge(*edge))?);
            }
            Terminator::ReturnStructural { edge, source, .. } => transfer(
                &StructuralArgument::whole(*source, StructuralAccess::Owned),
                Construct::Edge(*edge),
            )?,
            Terminator::InvokeNoNormal {
                edge,
                structural_arguments,
                ..
            }
            | Terminator::ExternalCompletion {
                edge,
                structural_arguments,
                ..
            } => {
                for argument in structural_arguments {
                    transfer(argument, Construct::Edge(*edge))?;
                }
            }
            Terminator::PrivilegeExit {
                edge,
                restored_registers: Some(argument),
                ..
            } => {
                transfer(argument, Construct::Edge(*edge))?;
            }
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit {
                restored_registers: None,
                ..
            } => {}
        }
        Ok((reads, changes))
    }

    pub(in crate::storage::places) fn call_payload_arguments(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<(StructuralAccess, Lineage, Vec<StructuralPathSegment>)>> {
        let concerns = Construct::Operation(operation.id);
        let formals = if let Some(call) = operation.declared_invocation() {
            self.module
                .invocation_structural_parameters(call.callee, call.required_contract)
        } else if let Some(call) = operation.kind.callable_invocation() {
            self.module
                .execution
                .callables
                .contract(call.contract)
                .map(|contract| contract.structural_parameters.as_slice())
        } else {
            return Ok(Vec::new());
        }
        .ok_or_else(|| self.foreign(concerns, "call effects have no exact retained formals"))?;
        let arguments = operation.kind.structural_arguments();
        if formals.len() != arguments.len() {
            return Err(self.foreign(concerns, "call effects differ from their retained formals"));
        }
        let mut payloads = Vec::new();
        for (argument, formal) in arguments.iter().zip(formals) {
            if argument.access != formal.access {
                return Err(self.foreign(
                    concerns,
                    "call effect access differs from its retained formal",
                ));
            }
            if argument.access != StructuralAccess::Owned
                && matches!(
                    self.borrowed_resource(formal),
                    loans::BorrowedResource::ViewPayload
                )
            {
                payloads.push((
                    argument.access,
                    self.argument(argument, concerns)?,
                    argument.path.to_vec(),
                ));
            }
        }
        Ok(payloads)
    }

    pub(in crate::storage::places) fn operation_read_effects(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<StorageEffect>> {
        let concerns = Construct::Operation(operation.id);
        // Address observation competes with live exclusive loans at the
        // selected path, but does not read the contents or retain a loan.
        if let OperationKind::StorageAddress { source }
        | OperationKind::StorageAlignment { source } = &operation.kind
        {
            return Ok(vec![StorageEffect::Storage(
                self.argument(source, concerns)?,
            )]);
        }
        let payloads = self.call_payload_arguments(operation)?;
        // A write-only argument lends storage the callee cannot observe.
        let mut unread = if operation.kind.declared_invocation().is_some()
            || operation.kind.callable_invocation().is_some()
        {
            operation
                .kind
                .structural_arguments()
                .iter()
                .filter(|argument| argument.access == StructuralAccess::WriteOnlyBorrow)
                .map(|argument| self.argument(argument, concerns))
                .collect::<Checked<Vec<_>>>()?
        } else {
            Vec::new()
        };
        let indexed_paths = if let OperationKind::ByteSequenceRead { source, .. } = &operation.kind
        {
            vec![source.path.to_vec()]
        } else if let OperationKind::StructuralByteSequenceFieldRead {
            source,
            path,
            field,
            ..
        } = &operation.kind
        {
            vec![
                self.byte_field_argument(*source, path, *field, concerns)?
                    .path
                    .to_vec(),
            ]
        } else if matches!(
            operation.kind,
            OperationKind::ByteSequenceEqual { .. } | OperationKind::ByteSequencePredicate { .. }
        ) {
            self.byte_observation_operands(operation)?
                .into_iter()
                .flatten()
                .map(|operand| Ok(self.byte_operand_argument(operand, concerns)?.path.to_vec()))
                .collect::<Checked<Vec<_>>>()?
        } else {
            Vec::new()
        };
        let mut effects = Vec::new();
        for (slot, place) in self.operation_uses(operation)?.into_iter().enumerate() {
            // Strip each write-only argument at most once so a second readable
            // occurrence of the same place still reports a read effect.
            if let Some(at) = unread.iter().position(|unread| unread == &place) {
                unread.swap_remove(at);
                continue;
            }
            if let Some(path) = indexed_paths.get(slot) {
                effects.push(StorageEffect::Payload {
                    place,
                    path: path.clone(),
                });
            } else if let Some((_, _, payload_path)) =
                payloads.iter().find(|(_, payload, _)| payload == &place)
            {
                effects.push(StorageEffect::Payload {
                    place,
                    path: payload_path.clone(),
                });
            } else {
                effects.push(StorageEffect::Storage(place));
            }
        }
        Ok(effects)
    }

    /// The two structural judgments of one operation or terminator, in
    /// order: initialization, then payload access.
    ///
    /// Initialization: every leaf at or beneath each place in `used` is
    /// supplied on every path to the point `up_to` of `block`. A dispatch
    /// reads the tag and the payload fields its successors receive.
    ///
    /// Payload access: for every `Case` step on the path of a place in
    /// `named`, the sum the step is applied to is established as that case
    /// on every path to the point. A payload overlays the sum's storage, so
    /// naming one is sound only there (structural_access.md: "Each `Case`
    /// step requires source admission to establish the selected case for
    /// the same root and prefix at the read's observation epoch."). The
    /// case comes from a dispatch edge, the true edge of a membership test,
    /// or the construction that every reaching write is.
    ///
    /// A sum that keeps the case it held at a storage boundary holds the
    /// case that boundary's name of it stands for. The structure cannot say
    /// whether that name is true; what is known of it can, so the access is
    /// returned resting on each such name, and the caller proves it true at
    /// the point (`CaseGoal`).
    #[cfg(test)]
    pub(in crate::storage::places) fn judged(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        used: &[Lineage],
        named: &[Lineage],
        (block, up_to): (BlockId, usize),
        how: Touching<'_>,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Checked<Vec<ValueId>>> {
        let mut reaching_pool = ReachingPool::default();
        self.judged_with_pool(
            references,
            tables,
            used,
            named,
            (block, up_to),
            how,
            point,
            &mut reaching_pool,
            None,
            concerns,
        )
    }

    pub(in crate::storage::places) fn judged_with_pool(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        used: &[Lineage],
        named: &[Lineage],
        (block, up_to): (BlockId, usize),
        how: Touching<'_>,
        point: ProgramPoint,
        reaching_pool: &mut ReachingPool,
        mut solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
    ) -> Checked<Checked<Vec<ValueId>>> {
        let opened_inputs = match concerns {
            Construct::Operation(operation) if !used.is_empty() => u32::try_from(up_to)
                .ok()
                .map(|ordinal| {
                    references.local_opened_inputs(self.machine, (block, ordinal), operation)
                })
                .unwrap_or_default(),
            Construct::Machine
            | Construct::Block(_)
            | Construct::Operation(_)
            | Construct::Edge(_)
            | Construct::Value(_)
            | Construct::Place(_)
            | Construct::Obligation(_)
            | Construct::Invocation(_) => Vec::new(),
        };
        let mut captured = Vec::new();
        if !opened_inputs.is_empty() {
            for place in used {
                let home = place
                    .descriptor_location()
                    .and_then(|input| opened_inputs.iter().find(|(operand, _)| *operand == input));
                let Some((_, home)) = home else {
                    captured.push(place.clone());
                    continue;
                };
                let root = self.root_type(home.root, concerns)?;
                let path = self
                    .type_index
                    .descriptor_path(root, &home.path)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "the checked local callback input lost its storage path",
                        )
                    })?;
                let Some((Segment::Referent, carrier)) = place.segments.split_last() else {
                    captured.push(place.clone());
                    continue;
                };
                if path.iter().any(|part| {
                    !matches!(
                        part,
                        StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
                    )
                }) {
                    captured.push(place.clone());
                    continue;
                }
                // Reading through a locally stored reference requires both
                // its live descriptor and the original borrowed storage.
                captured.push(Lineage {
                    root: place.root,
                    segments: carrier.to_vec(),
                });
                captured.push(self.stored_at(home.root, &path, concerns)?);
            }
        }
        let used = if captured.is_empty() { used } else { &captured };
        let initialized = |references: &mut DescriptorAnalysis<'a>,
                           reaching_pool: &mut ReachingPool,
                           solved_init: Option<&mut SolvedInitialization>,
                           leaf: &Lineage,
                           mode| {
            let mut budget =
                reaching_pool.checkout(self.graph.block_count(), self.boundaries.reaching_budget);
            budget.initialization = mode;
            budget.used = Some(point);
            let result = self
                .reaching_with_solved(
                    references,
                    tables,
                    Asked::Contents(leaf),
                    (block, up_to),
                    &mut budget,
                    solved_init,
                    concerns,
                )
                .map(|reached| reached != Reached::Unestablished);
            reaching_pool.recycle(budget);
            result
        };
        for (index, place) in used.iter().enumerate() {
            let missing = if index == 0 && matches!(how, Touching::Dispatch(_)) {
                !initialized(
                    references,
                    reaching_pool,
                    solved_init.as_deref_mut(),
                    place,
                    Initialization::Discriminant,
                )?
            } else {
                let mut state = (
                    &mut *references,
                    &mut *reaching_pool,
                    solved_init.as_deref_mut(),
                );
                self.any_leaf(
                    place,
                    concerns,
                    &mut state,
                    |(references, reaching_pool, solved_init), array| {
                        self.cleanup_writes.is_empty()
                            && initialized(
                                references,
                                reaching_pool,
                                solved_init.as_deref_mut(),
                                array,
                                Initialization::WholeArray,
                            )
                            .unwrap_or(false)
                    },
                    |(references, reaching_pool, solved_init), leaf| {
                        Ok(!initialized(
                            references,
                            reaching_pool,
                            solved_init.as_deref_mut(),
                            leaf,
                            Initialization::Leaf,
                        )?)
                    },
                )?
            };
            if missing {
                return Ok(Err(refusal(
                    RefusalReason::Unestablished,
                    self.machine,
                    concerns,
                    "storage is used on a path on which nothing was stored into it",
                )));
            }
        }
        let mut resting = Vec::new();
        for place in named {
            for (length, segment) in place.segments.iter().enumerate() {
                let Segment::Case(case) = segment else {
                    continue;
                };
                let sum = Lineage {
                    root: place.root,
                    segments: place.segments[..length].to_vec(),
                };
                // Cleanup on a StructuralCase arm edge runs after that edge
                // has selected its case.
                if let ProgramPoint::BeforeCleanup { edge, .. }
                | ProgramPoint::AfterCleanup { edge, .. }
                | ProgramPoint::Edge(edge) = point
                    && let Terminator::StructuralCase {
                        source,
                        path,
                        cases,
                    } = &self.block(block)?.terminator
                    && cases
                        .iter()
                        .any(|arm| arm.edge == edge && arm.case == *case)
                    && self.stored_at(*source, path, concerns)? == sum
                {
                    continue;
                }
                let mut observation = Held {
                    point: Some(point),
                    storage: self,
                    references,
                    tables,
                    place: &sum,
                    block,
                    up_to,
                    concerns,
                    recast_bounds: None,
                };
                match observation.case_at(&sum, *case)? {
                    Some(CaseAnswer::Holds(true)) => {}
                    Some(CaseAnswer::Named(name)) => {
                        if !resting.contains(&name) {
                            resting.push(name);
                        }
                    }
                    Some(CaseAnswer::Holds(false))
                        if matches!(
                            self.root_kind(sum.root, concerns)?,
                            StructuralPlaceKind::OperationResult { .. }
                                | StructuralPlaceKind::TrivialAffineLocal { .. }
                        ) && !sum.segments.contains(&Segment::Referent) =>
                    {
                        // Dispatch consumed the owned alternative. An
                        // absent case proof alone cannot establish this.
                        return Ok(Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "cannot prove selected case for payload access: the selected case has no such payload",
                        )));
                    }
                    Some(CaseAnswer::Holds(false)) | None => {
                        return Ok(Err(unproved_payload_case(self.machine, concerns)));
                    }
                }
            }
        }
        Ok(Ok(resting))
    }

    /// Judge whether `place` is established as `case` at `(block, up_to)` for
    /// an `IrrefutableCase` `let` pattern obligation.
    /// Returns `Ok(Ok(None))` when structure alone establishes the case,
    /// `Ok(Ok(Some(name)))` when `name == true` must be proved from live facts,
    /// or `Ok(Err(_))` when the case is ruled out or unestablished.
    pub(crate) fn judge_irrefutable_case(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        place: ExactPlaceId,
        case: StructuralCaseId,
        (block, up_to): (BlockId, usize),
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Checked<Option<ValueId>>> {
        let sum = crate::storage::places::lineage(self.machine, &tables.places, place)?;
        let mut observation = Held {
            point: Some(point),
            storage: self,
            references,
            tables,
            place: &sum,
            block,
            up_to,
            concerns,
            recast_bounds: None,
        };
        let unproved_case = || {
            Ok(Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                self.machine,
                concerns,
                "the active case is different or unknown at this binding",
            )))
        };
        let Some(answer) = observation.case_at(&sum, case)? else {
            return unproved_case();
        };
        match answer {
            CaseAnswer::Holds(true) => Ok(Ok(None)),
            CaseAnswer::Named(name) => Ok(Ok(Some(name))),
            CaseAnswer::Holds(false) => unproved_case(),
        }
    }

    /// Whether a dispatch lists every declared case of the sum it observes
    /// exactly once, each with scalar payload fields of that case matching
    /// its arm block's parameters. A declared case with no edge is the
    /// program's error (patterns.md: "Every dispatch must cover the admitted
    /// subject."); anything else wrong with the roster is a module that does
    /// not describe a dispatch.
    pub(in crate::storage::places) fn roster(
        &self,
        subject: &Lineage,
        edges: &[terminal_psi::StructuralCaseSuccessorEdge],
        concerns: Construct,
    ) -> Checked<Checked<()>> {
        let Shape::Typed(sum) = self.shape(subject, concerns)? else {
            return Err(self.foreign(concerns, "a dispatch on storage that is no sum"));
        };
        let terminal_psi::sum_or_mixed_shape_pattern!(cases) =
            &self.declaration(sum, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a dispatch on storage that is no sum"));
        };
        let mut listed = InlineBitset::new();
        for edge in edges {
            let position = cases
                .iter()
                .position(|case| case.id == edge.case)
                .ok_or_else(|| self.foreign(concerns, "a dispatch lists a case of another sum"))?;
            if !listed.insert(position) {
                return Err(self.foreign(concerns, "a dispatch lists a case twice"));
            }
            // An arm that never names the subject again leaves it to its
            // case's edge, which discards it after the payload is bound
            // (control_flow.md: "Selected payload fields become scalar
            // parameters on that case's edge before cleanup."). A discard
            // runs no code and reads nothing, so the place model judges
            // nothing in it, as on any other edge. That the edge's actions
            // are the ones ownership requires, and that none runs a cleanup
            // machine, is the affine judgment's
            // (`terminal_semantics::plain_affine::verify`).
            let parameters = &self.block(edge.target)?.parameters;
            if parameters.len() != edge.payload_fields.len() {
                return Err(self.foreign(
                    concerns,
                    "a dispatch edge and its arm's block disagree on the payload",
                ));
            }
            for (position, (field, parameter)) in
                edge.payload_fields.iter().zip(parameters).enumerate()
            {
                let declared = cases[position_of(cases, edge.case)]
                    .fields
                    .iter()
                    .find(|declared| declared.id == *field);
                let scalar = declared.and_then(|declared| declared.field_type.as_scalar());
                if scalar != Some(parameter.scalar_type)
                    || edge.payload_fields[..position].contains(field)
                {
                    return Err(self.foreign(
                        concerns,
                        "a dispatch edge binds something that is no scalar payload field of its case",
                    ));
                }
            }
        }
        if !listed.all_set(cases.len()) {
            return Ok(Err(refusal(
                RefusalReason::Unestablished,
                self.machine,
                concerns,
                "a dispatch lists no edge for a declared case",
            )));
        }
        Ok(Ok(()))
    }
}
