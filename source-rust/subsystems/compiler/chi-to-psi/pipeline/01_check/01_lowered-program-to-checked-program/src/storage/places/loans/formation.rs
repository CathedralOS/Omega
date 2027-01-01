// Recovers the captured place, access, backing region, and lender from a
// reference- or view-producing operation (including raw native-address borrows)
// before matching its `Loan` obligation row.

use super::super::{DescriptorAnalysis, Lineage, Shape};
use super::*;
use terminal_psi::{OperationKind, StructuralTypeShape};

pub(super) struct Formation {
    pub(super) captured: terminal_check_tables::ExactPlaceId,
    pub(super) access: ReferenceAccess,
    pub(super) lineage: LoanRegion,
    pub(super) expected_lender: Option<Lender>,
    pub(super) parent: Option<ReferenceAccess>,
    pub(super) from: Option<terminal_semantics::descriptor_results::DescriptorContentsQuery>,
    pub(super) permitted: bool,
}

impl<'a> Storage<'a> {
    pub(super) fn loan_formation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &terminal_psi::Operation,
        result: &terminal_psi::StructuralOperationResult,
        at: DescriptorPosition,
        concerns: Construct,
    ) -> Checked<Formation> {
        if let OperationKind::BorrowAt {
            address,
            element_count,
        } = operation.kind
        {
            return self.raw_address_formation(
                references,
                tables,
                result,
                address,
                element_count,
                at.0,
                concerns,
            );
        }
        let upgrades_shared = matches!(operation.kind, OperationKind::UpgradeMutability { .. });
        let upgraded;
        let (source, declared, reference_referent, access_reference) = match &operation.kind {
            OperationKind::EstablishReference { source, storage } => {
                let StructuralTypeShape::Reference { referent, access } =
                    self.declaration(result.structural_type, concerns)?.shape
                else {
                    return Err(
                        self.foreign(concerns, "reference formation produces another constructor")
                    );
                };
                (source, access, Some((referent, storage.as_ref())), None)
            }
            OperationKind::EstablishAccessReference { source, resident } => {
                let StructuralTypeShape::Reference { referent, access } =
                    self.declaration(result.structural_type, concerns)?.shape
                else {
                    return Err(
                        self.foreign(concerns, "reference formation produces another constructor")
                    );
                };
                (source, access, Some((referent, None)), Some(*resident))
            }
            OperationKind::UpgradeMutability { source } => {
                let destination = &self.declaration(result.structural_type, concerns)?.shape;
                let input = terminal_semantics::mutability_upgrade_source(
                    self.lowered,
                    self.types,
                    source,
                    destination,
                )
                .ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "mutability upgrade must preserve the shared referent or view geometry",
                    )
                })?;
                // A sized descriptor lends its referent. A view already spans
                // its exact window; the ordinary view-payload loan retains it.
                let mut actual = source.clone();
                let referent = match input.shape {
                    StructuralTypeShape::Reference { referent, .. } => {
                        actual
                            .path
                            .push(terminal_psi::StructuralPathSegment::Referent);
                        Some((referent, None))
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => None,
                };
                actual.access = StructuralAccess::MutableBorrow;
                upgraded = actual;
                (&upgraded, StructuralAccess::MutableBorrow, referent, None)
            }
            OperationKind::EstablishElementView { source, .. }
            | OperationKind::EstablishMutableElementView { source, .. } => {
                self.array_view_formation(operation)?;
                (source, source.access, None, None)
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
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => {
                return Err(self.foreign(concerns, "operation has no borrowed storage operand"));
            }
        };
        if source.access != declared {
            return Err(self.foreign(concerns, "reference formation changes its source access"));
        }
        let access = reference_access(source.access)
            .ok_or_else(|| self.foreign(concerns, "reference formation has no borrowed access"))?;
        let raw = self.argument(source, concerns)?;
        let resource = if reference_referent.is_none()
            && match self.shape(&raw, concerns)? {
                Shape::View => true,
                Shape::Typed(_) => terminal_semantics::descriptor_results::is_borrowed_view_source(
                    self.lowered,
                    self.type_index,
                    source,
                ),
                Shape::ArrayWindow { .. }
                | Shape::Scalar(_)
                | Shape::Atomic(_)
                | Shape::Payload(_) => false,
            } {
            BorrowedResource::ViewPayload
        } else {
            BorrowedResource::Storage
        };
        if let Some((referent, storage)) = reference_referent {
            let expected = self.declaration(referent, concerns)?;
            let compatible = if let Some(resident) = access_reference {
                match self.shape(&raw, concerns)? {
                    Shape::Typed(actual) => match resident {
                        Some(resident) => terminal_semantics::resident_reference_plan(
                            self.module,
                            actual,
                            result.structural_type,
                            source.access,
                            resident,
                        )
                        .map(|_| true)
                        .map_err(|reason| self.foreign(concerns, reason))?,
                        None => terminal_semantics::access_reference_correspondence(
                            self.module,
                            actual,
                            result.structural_type,
                            source.access,
                        )
                        .map(|_| true)
                        .map_err(|reason| self.access_correspondence_refusal(concerns, &reason))?,
                    },
                    Shape::ArrayWindow { .. }
                    | Shape::Scalar(_)
                    | Shape::Atomic(_)
                    | Shape::View
                    | Shape::Payload(_) => false,
                }
            } else if let Some(storage) = storage {
                terminal_semantics::validate_reference_view_source(
                    self.module,
                    self.lowered,
                    source.place,
                )
                .map_err(|reason| self.reference_view_refusal(concerns, reason))?;
                if storage.window_end.is_some() {
                    terminal_semantics::reference_byte_window_layouts(
                        self.module,
                        self.root_type(source.place, concerns)?,
                        &source.path,
                        result.structural_type,
                    )
                    .map_err(|reason| self.reference_view_refusal(concerns, reason))?;
                    storage.stored_scalar.is_none()
                } else {
                    let offset = tables.values.get(storage.byte_offset).ok_or_else(|| {
                        self.foreign(concerns, "reference view lost its offset value")
                    })?;
                    let terminal_check_tables::values::ValueOrigin::Operation(producer) =
                        offset.origin
                    else {
                        return Err(self.foreign(
                            concerns,
                            "reference view offset without captured geometry evidence",
                        ));
                    };
                    let (block, after) =
                        self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                    let producer = after
                        .checked_sub(1)
                        .and_then(|position| {
                            self.lowered
                                .blocks
                                .get(index(block.get()))?
                                .operations
                                .get(position)
                        })
                        .ok_or_else(|| {
                            self.foreign(concerns, "reference view offset has no producer")
                        })?;
                    if offset.scalar_type
                        != producer
                            .result
                            .as_scalar()
                            .map(|row| row.scalar_type)
                            .ok_or_else(|| {
                                self.foreign(
                                    concerns,
                                    "reference view offset has no scalar producer",
                                )
                            })?
                        || !terminal_semantics::reference_view_offset_is_zero(
                            producer,
                            storage.byte_offset,
                        )
                    {
                        return Err(self.foreign(
                            concerns,
                            "reference view offset without captured geometry evidence",
                        ));
                    }
                    if let Some(properties) = self.layout_properties {
                        terminal_semantics::reference_formation_view_compatible_with_properties(
                            self.module,
                            self.type_index,
                            properties,
                            self.lowered,
                            operation,
                            self.root_type(source.place, concerns)?,
                            &source.path,
                        )
                    } else {
                        terminal_semantics::reference_formation_view_compatible(
                            self.module,
                            self.lowered,
                            operation,
                            self.root_type(source.place, concerns)?,
                            &source.path,
                        )
                    }
                    .map_err(|reason| self.reference_view_refusal(concerns, reason))?
                }
            } else {
                match self.shape(&raw, concerns)? {
                    Shape::Scalar(scalar) => {
                        expected.shape == StructuralTypeShape::PrimitiveScalar(scalar)
                    }
                    Shape::Atomic(cell) => expected.shape == StructuralTypeShape::AtomicCell(cell),
                    Shape::Typed(actual) => {
                        actual == referent
                            || terminal_semantics::shared_direct_byte_descriptor_source(
                                self.module,
                                self.lowered,
                                source,
                                result.structural_type,
                            ) == Some(true)
                    }
                    Shape::View | Shape::ArrayWindow { .. } | Shape::Payload(_) => false,
                }
            };
            if !compatible {
                // A window recast names its bytes explicitly, so a window that
                // does not fit the target is the author's error (recasts.md).
                // One borrowed element grants no access to its siblings: a
                // wider target names the window it covers instead.
                match source.path.last() {
                    Some(terminal_psi::StructuralPathSegment::FixedRange { .. })
                        if storage.is_some() =>
                    {
                        return Err(crate::refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "the recast window does not match its target's size or proved alignment",
                        ));
                    }
                    Some(terminal_psi::StructuralPathSegment::FixedIndex(_))
                        if storage.is_some() =>
                    {
                        return Err(crate::refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "a recast of one array element views only that element; name the window the target covers, such as `@items[i..j] as @T`",
                        ));
                    }
                    _ if storage.is_some() => {
                        return Err(crate::refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "source and target types are not representation-compatible",
                        ));
                    }
                    Some(
                        terminal_psi::StructuralPathSegment::AllElements
                        | terminal_psi::StructuralPathSegment::Case(..)
                        | terminal_psi::StructuralPathSegment::Field(..)
                        | terminal_psi::StructuralPathSegment::FixedIndex(..)
                        | terminal_psi::StructuralPathSegment::FixedRange { .. }
                        | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                        | terminal_psi::StructuralPathSegment::RepresentationView { .. }
                        | terminal_psi::StructuralPathSegment::Referent,
                    )
                    | None => {}
                }
                return Err(self.foreign(
                    concerns,
                    "reference formation changes its captured referent type",
                ));
            }
        }
        let captured = self.interned(tables, &raw, concerns)?.ok_or_else(|| {
            self.foreign(concerns, "reference formation has no captured place row")
        })?;
        let (expected_lender, parent, from, permitted) = self.source_lender(
            &raw,
            &source.path,
            if upgrades_shared {
                ReferenceAccess::Shared
            } else {
                access
            },
            resource,
            concerns,
        )?;
        let mut lineage =
            self.borrow_backing(references, &raw, &source.path, resource, at, concerns)?;
        if let OperationKind::EstablishReference {
            storage: Some(view),
            ..
        } = &operation.kind
            && view.window_end.is_some()
            && lineage.is_pure_storage()
            && let Some(array) = lineage.storage()
        {
            // Only a captured result within the original lender can narrow
            // its footprint. A descriptor with no resolved address leaves
            // the original loan on the enclosing storage.
            let referent = Lineage {
                root: result.place,
                segments: vec![terminal_check_tables::bindings::Segment::Referent],
            };
            if let Some(captured) = self.optional_backing(
                references,
                &referent,
                at.0,
                at.1 as usize + 1,
                concerns,
                false,
            )? && captured.single_window().is_some()
                && array.contains_reborrow(&captured)
            {
                lineage = LoanRegion::storage_only(captured);
            }
        }
        Ok(Formation {
            captured,
            access,
            lineage,
            expected_lender,
            parent,
            from,
            permitted,
        })
    }

    /// When a newly established element view place is only measured for length
    /// (with pure scalar endpoint ops) and immediately narrowed by one subslice
    /// in the same block, with no other descriptor flow uses anywhere in the
    /// machine, return that subslice's `(start, end, position)`.
    pub(super) fn immediate_subslice(
        &self,
        place: PlaceId,
        at: DescriptorPosition,
        flow: &terminal_semantics::descriptor_lifetimes::PreparedFlow,
    ) -> Checked<
        Option<(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::ValueId,
            u32,
        )>,
    > {
        let block = self.block(at.0)?;
        let start_index = (at.1 as usize).saturating_add(1);
        let mut length_positions = Vec::new();
        for (offset, operation) in block.operations.iter().enumerate().skip(start_index) {
            match &operation.kind {
                OperationKind::ElementViewLength { source }
                | OperationKind::ByteSequenceLength { source }
                    if source.place == place && source.path.is_empty() =>
                {
                    length_positions.push((at.0, crate::position(offset, self.machine)?));
                    continue;
                }
                OperationKind::ElementViewSubslice {
                    source, start, end, ..
                }
                | OperationKind::ByteSequenceSubslice {
                    source, start, end, ..
                } if source.place == place && source.path.is_empty() => {
                    let sub_pos = crate::position(offset, self.machine)?;
                    let sub_at = (at.0, sub_pos);
                    let step_uses_place = |step: &DescriptorFlowStep| {
                        step.observed_inputs().any(|loc| loc.root == place)
                            || step
                                .derivations
                                .iter()
                                .any(|(source_location, _)| source_location.root == place)
                            || step
                                .authority_derivations
                                .iter()
                                .any(|(source_location, _)| source_location.root == place)
                            || step
                                .value_transfers
                                .iter()
                                .any(|(source_location, _)| source_location.root == place)
                            || step
                                .byte_write
                                .as_ref()
                                .is_some_and(|query| query.root == place)
                            || step
                                .invocation_addresses
                                .iter()
                                .any(|loc| loc.root == place)
                    };
                    let used_elsewhere = flow.iter().any(|(&flow_position, step)| {
                        if flow_position == at
                            || flow_position == sub_at
                            || length_positions.contains(&flow_position)
                        {
                            return false;
                        }
                        if self
                            .block(flow_position.0)
                            .ok()
                            .and_then(|flow_block| {
                                flow_block.operations.get(flow_position.1 as usize)
                            })
                            .is_some_and(|flow_operation| {
                                matches!(
                                    &flow_operation.kind,
                                    OperationKind::ReleaseReference { source, path }
                                        if *source == place && path.is_empty()
                                )
                            })
                        {
                            return false;
                        }
                        step_uses_place(step)
                            || step.successors.iter().any(|edge| {
                                edge.effects.iter().any(|(_, eff)| step_uses_place(eff))
                            })
                    }) || self.lowered.blocks.iter().any(|candidate_block| {
                        candidate_block
                            .terminator
                            .successor_block_arguments()
                            .into_iter()
                            .flatten()
                            .any(|arg| arg.place == place)
                    });
                    if used_elsewhere {
                        return Ok(None);
                    }
                    return Ok(Some((*start, *end, sub_pos)));
                }
                terminal_psi::integer_arithmetic_operations!()
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. } => {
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
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    fn raw_address_formation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        result: &terminal_psi::StructuralOperationResult,
        address: semantic_vocabulary::ValueId,
        element_count: Option<semantic_vocabulary::ValueId>,
        block: semantic_vocabulary::BlockId,
        concerns: Construct,
    ) -> Checked<Formation> {
        let shape = &self.declaration(result.structural_type, concerns)?.shape;
        let (declared, referent) = match (element_count, shape) {
            (None, StructuralTypeShape::Reference { access, referent }) => {
                (*access, Some(*referent))
            }
            (Some(_), shape) => (
                shape.native_slice_access().ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "native slice formation must produce a borrowed slice",
                    )
                })?,
                None,
            ),
            _ => {
                return Err(self.foreign(
                    concerns,
                    "native address formation must produce a reference",
                ));
            }
        };
        let access = match declared {
            StructuralAccess::SharedBorrow => ReferenceAccess::Shared,
            StructuralAccess::MutableBorrow => ReferenceAccess::Mutable,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => {
                return Err(self.foreign(
                    concerns,
                    "native address formation requires shared or mutable access",
                ));
            }
        };
        let scalar_integer = |value| {
            tables
                .values
                .get(value)
                .and_then(|row| row.scalar_type.as_integer())
        };
        let unsigned_count =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a supported integer type");
        let operands_valid = match element_count {
            Some(count) => {
                scalar_integer(address) == Some(unsigned_count)
                    && scalar_integer(count) == Some(unsigned_count)
            }
            None => scalar_integer(address).is_some_and(|integer| integer.is_address()),
        };
        if !operands_valid {
            return Err(self.foreign(
                concerns,
                "native borrow has invalid address or count operands",
            ));
        }
        let descriptor = self.stored_at(result.place, &[], concerns)?;
        let captured = self
            .interned(tables, &descriptor, concerns)?
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "native address formation has no captured result row",
                )
            })?;
        let backing = self.native_address_backing(
            references,
            address,
            block,
            &descriptor,
            referent,
            concerns,
        )?;
        Ok(Formation {
            captured,
            access,
            lineage: LoanRegion::storage_only(backing),
            expected_lender: Some(Lender::NativeAddress),
            parent: None,
            from: None,
            permitted: true,
        })
    }
    pub(in crate::storage::places) fn local_native_slice_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        origin: &terminal_semantics::descriptor_results::DescriptorCallOrigin,
        concerns: Construct,
    ) -> Checked<Option<Backing>> {
        use terminal_semantics::descriptor_results::DescriptorCallOrigin;
        let DescriptorCallOrigin::NativeAddress {
            machine,
            operation,
            place,
            carrier,
            projection,
            ..
        } = origin
        else {
            return Ok(None);
        };
        if *machine != self.machine
            || self
                .declaration(*carrier, concerns)?
                .shape
                .native_slice_access()
                .is_none()
        {
            return Ok(None);
        }
        let (block, after) =
            self.graph
                .locate(terminal_check_tables::ProgramPoint::AfterOperation(
                    *operation,
                ))?;
        let formation = after
            .checked_sub(1)
            .and_then(|before| self.block(block).ok()?.operations.get(before))
            .filter(|formation| formation.id == *operation)
            .ok_or_else(|| self.foreign(concerns, "native slice lost its formation"))?;
        let OperationKind::BorrowAt {
            address,
            element_count: Some(_),
        } = formation.kind
        else {
            return Err(self.foreign(concerns, "view payload has no native slice formation"));
        };
        if !formation
            .result
            .structural()
            .is_some_and(|result| result.place == *place && result.structural_type == *carrier)
        {
            return Err(self.foreign(concerns, "native slice formation changed its descriptor"));
        }
        let descriptor = self.stored_at(*place, &[], concerns)?;
        self.native_address_backing(references, address, block, &descriptor, None, concerns)
            .map(|backing| Some(backing.with_window_projection(projection.clone())))
    }

    fn native_address_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        address: semantic_vocabulary::ValueId,
        block: semantic_vocabulary::BlockId,
        descriptor: &Lineage,
        referent: Option<semantic_vocabulary::StructuralTypeId>,
        concerns: Construct,
    ) -> Checked<Backing> {
        let origin = terminal_semantics::storage::native_borrows::address_origin(
            self.module,
            self.lowered,
            address,
        );
        if origin.expired {
            let detail = if origin.only_expired_storage() {
                "a native borrow cannot use storage owned by a machine that already returned"
            } else {
                "a native address may refer to storage owned by a machine that already returned"
            };
            return Err(crate::refusal(
                RefusalReason::Violation,
                self.machine,
                concerns,
                detail,
            ));
        }
        if terminal_semantics::storage::native_borrows::receives_expired_address(
            self.module,
            self.lowered,
            block,
            &origin,
        ) {
            return Err(crate::refusal(
                RefusalReason::Violation,
                self.machine,
                concerns,
                "a caller supplies this native borrow with storage owned by a machine that already returned",
            ));
        }
        let mut sources = Vec::new();
        let mut exact = origin.exact && origin.sources.len() == 1;
        for (at, source) in origin.observed_sources() {
            exact &= terminal_semantics::runtime_structural_path_tip(
                self.type_index,
                self.root_type(source.place, concerns)?,
                &source.path,
            )
            .is_some_and(|ty| Some(ty.id) == referent);
            let place = self.argument(source, concerns)?;
            let region = self.storage_loan_region(references, &place, at, concerns)?;
            if let Some(backing) = region.storage() {
                let captured = if referent.is_none() && origin.exact && origin.sources.len() == 1 {
                    backing.clone().capture_native_source(&place, &source.path)
                } else {
                    backing.clone()
                };
                sources.push(captured);
            } else if region.has_provider() {
                sources.push(Backing::direct(place));
            } else {
                return Err(self.foreign(
                    concerns,
                    "native address source is an immutable byte payload",
                ));
            }
        }
        Ok(Backing::native_address(address, descriptor, sources, exact))
    }

    fn access_correspondence_refusal(&self, concerns: Construct, reason: &str) -> Refusal {
        let is_malformed = reason
            .starts_with("RAM interpretation has an invalid placement catalog")
            || matches!(
                reason,
                "placed establishment requires an ordinary reference descriptor"
                    | "placed establishment cannot acquire access from its result type"
                    | "RAM interpretation requires one exact retained placement"
                    | "RAM interpretation must retain its ordinary source schema"
                    | "RAM source schema is missing"
                    | "RAM interpretation requires its exact record schema"
                    | "RAM interpretation lost its exact access slot"
                    | "RAM interpretation lost its unique source field"
                    | "RAM region source is not structural"
            );
        if is_malformed {
            self.foreign(concerns, reason)
        } else {
            crate::refusal(RefusalReason::Violation, self.machine, concerns, reason)
        }
    }

    fn reference_view_refusal(&self, concerns: Construct, reason: &str) -> Refusal {
        match reason {
            "reference view source has no fixed incoming storage width"
            | "reference view crossing requires its captured physical storage correspondence"
            | "reference view source changes its incoming storage width"
            | "writable reference view cannot preserve the source's validity"
            | "reference view requires target validity not established by its source bits"
            | "shared storage view contains bytes not initialized in every case"
            | "exclusive storage view without establishment and handback evidence"
            | "byte view lacks complete readable bit coverage in the fragmented record"
            | "byte window cannot establish the requested size and alignment" => {
                crate::refusal(RefusalReason::Violation, self.machine, concerns, reason)
            }
            _ => self.foreign(concerns, reason),
        }
    }
}
