// Checks primitive byte-domain establishments, resolves literal/shared/saved byte predicates, and emits subslice predicate premises.

use super::super::*;

/// What an earlier evaluation of a byte predicate says at a later point.
enum SavedBytePredicate {
    /// The saved Boolean still equals the predicate over the current bytes.
    Current(ScalarTerm),
    /// An evaluation of the exact descriptor dominates the point, but a write
    /// that may overlap its bytes, or a rebinding, followed on some path.
    Retired,
    /// No evaluation of the exact descriptor dominates the point.
    Absent,
}

impl<'a> Storage<'a> {
    /// Judge primitive byte-domain establishment from the exact source.
    /// Cast edges, copies and moves owe their new qualifications at their
    /// producer, even when nothing later consumes the result. A field store owes the field's
    /// predicates, independently of its storage and loan obligations.
    /// Exact literal bytes, declared qualified inputs and supported descriptor
    /// producers supply predicates through the shared source-free owner.
    pub(crate) fn byte_predicate_establishments(
        &self,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        references: &mut DescriptorAnalysis<'a>,
    ) -> Checked<Vec<StorageUse>> {
        let module = analyses.module();
        let mut verdicts = Vec::new();
        let changes =
            terminal_semantics::structural_qualifications::byte_qualification_change_judgments_with_analyses(
                analyses,
                self.lowered,
                references,
            )
            .map_err(|error| {
                if error.detail
                    == "a byte qualification change has no reconstructed source predicates"
                {
                    refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        Construct::Machine,
                        error.detail,
                    )
                } else {
                    self.foreign(Construct::Machine, error.detail)
                }
            })?;
        for (edge, established) in changes {
            if !established {
                let concerns = Construct::Edge(edge);
                verdicts.push(StorageUse {
                    at: concerns,
                    verdict: Err(refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        "a byte transfer's source does not establish its primitive byte-domain \
                             qualifications",
                    )),
                });
            }
        }
        for block in &self.lowered.blocks {
            for operation in &block.operations {
                let concerns = Construct::Operation(operation.id);
                let establishment = self.byte_literal_establishment(module, operation).and_then(
                    |()| match terminal_semantics::byte_transfer_qualifications_hold(
                        module,
                        self.lowered,
                        operation,
                    ) {
                        Ok(None | Some(true)) => Ok(()),
                        Ok(Some(false)) => Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "a byte transfer's source does not establish its primitive byte-domain \
                                 qualifications",
                        )),
                        Err("byte transfer source predicates are unavailable") => Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "byte transfer source predicates are unavailable",
                        )),
                        Err(reason) => Err(self.foreign(concerns, reason)),
                    },
                );
                if let Err(refused) = establishment {
                    verdicts.push(StorageUse {
                        at: concerns,
                        verdict: Err(refused),
                    });
                    continue;
                }
                for (predicates, source) in self.predicate_view_sources(operation, concerns)? {
                    let supplied = terminal_semantics::byte_sequence_argument_predicates(
                        module,
                        self.lowered,
                        &source,
                    );
                    let verdict = match supplied {
                        Some(supplied) if supplied.implies(predicates) => Ok(()),
                        Some(_) | None => Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "a byte view is stored into a field of a byte domain, and the bytes \
                             it shows are not in that domain",
                        )),
                    };
                    if let Err(refused) = verdict {
                        verdicts.push(StorageUse {
                            at: concerns,
                            verdict: Err(refused),
                        });
                        break;
                    }
                }
            }
        }
        Ok(verdicts)
    }

    pub(in crate::storage::places) fn byte_literal_establishment(
        &self,
        module: &terminal_psi::TerminalModule,
        operation: &Operation,
    ) -> Checked<()> {
        let OperationKind::EstablishByteSequenceLiteral {
            destination,
            bytes,
            qualifications,
        } = &operation.kind
        else {
            return Ok(());
        };
        let concerns = Construct::Operation(operation.id);
        let StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } = self.root_kind(*destination, concerns)?
        else {
            return Err(self.foreign(concerns, "a byte literal has no declared literal root"));
        };
        if terminal_semantics::byte_qualification_predicates_in(
            module.types.structural_domains.iter(),
            structural_type,
            qualifications,
        )
        .is_none()
        {
            return Err(self.foreign(
                concerns,
                &format!(
                    "byte literal qualifications are not pure primitive byte domains: type {structural_type:?}, domains {qualifications:?}",
                ),
            ));
        }
        if !terminal_semantics::byte_literal_qualifications_hold(
            &module.types.structural_domains,
            structural_type,
            qualifications,
            bytes,
        ) {
            return Err(refusal(
                RefusalReason::Unestablished,
                self.machine,
                concerns,
                "a byte literal's contents do not establish its primitive byte-domain qualifications",
            ));
        }
        Ok(())
    }

    /// The fields of a byte domain an operation stores a view into, each
    /// with the field's predicates and the view's source.
    pub(in crate::storage::places) fn predicate_view_sources(
        &self,
        operation: &'a Operation,
        concerns: Construct,
    ) -> Checked<Vec<(terminal_psi::ByteSequencePredicateSet, StructuralArgument)>> {
        let in_fields = |fields: &[StructuralFieldDeclaration], field| {
            fields
                .iter()
                .find(|declared| declared.id == field)
                .map(|declared| declared.field_type.byte_predicates())
                .ok_or_else(|| self.foreign(concerns, "a field is not of the type it names"))
        };
        let carrier_fields = |destination, path: &[StructuralPathSegment]| {
            let carrier = self.stored_at(destination, path, concerns)?;
            match self.shape(&carrier, concerns)? {
                Shape::Typed(owner) => self
                    .declaration(owner, concerns)?
                    .shape
                    .direct_fields()
                    .ok_or_else(|| self.foreign(concerns, "a field store into no record")),
                Shape::Payload((_, case)) => Ok(case.fields.as_slice()),
                Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::View => {
                    Err(self.foreign(concerns, "a field store into no record"))
                }
            }
        };
        let mut found = Vec::new();
        let mut initialized = |selected_case,
                               fields: &[terminal_psi::RecordFieldInitializer]|
         -> Checked<()> {
            let built = self.produced_type(operation, concerns)?;
            let shape = &self.declaration(built, concerns)?.shape;
            let mut declared =
                terminal_psi::structural_initializer_declarations(shape, selected_case)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "a literal does not build the declared record or case",
                        )
                    })?;
            for initializer in fields {
                let (_, member) = declared
                    .next()
                    .filter(|(_, member)| member.id == initializer.field)
                    .ok_or_else(|| self.foreign(concerns, "a field is not of the type it names"))?;
                if let terminal_psi::RecordFieldValue::Structural(source) = &initializer.value {
                    let predicates = member.field_type.byte_predicates();
                    if !predicates.is_empty() {
                        found.push((predicates, source.clone()));
                    }
                }
            }
            Ok(())
        };
        match &operation.kind {
            OperationKind::EstablishRecord { fields } => initialized(None, fields)?,
            OperationKind::EstablishStructuralCase {
                result_case,
                fields,
            } => {
                initialized(Some(*result_case), fields)?;
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field: Some(field),
                value,
                ..
            } => {
                let predicates = in_fields(carrier_fields(*destination, path)?, *field)?;
                if !predicates.is_empty() {
                    found.push((predicates, value.clone()));
                }
            }
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field: Some(field),
                source,
                ..
            } => {
                let predicates = in_fields(carrier_fields(*destination, path)?, *field)?;
                if !predicates.is_empty() {
                    found.push((
                        predicates,
                        StructuralArgument::whole(
                            *source,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        ),
                    ));
                }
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
            | OperationKind::AtomicFence { .. } => {}
        }
        Ok(found)
    }

    /// The structural type an operation's result is established as.
    pub(in crate::storage::places) fn produced_type(
        &self,
        operation: &Operation,
        concerns: Construct,
    ) -> Checked<StructuralTypeId> {
        operation
            .result
            .structural()
            .map(|result| result.structural_type)
            .ok_or_else(|| self.foreign(concerns, "a literal with no structural result"))
    }

    /// Descriptor replay uses a checked block boundary. Graph ordering names
    /// the terminator with a sentinel rather than an operation offset.
    pub(in crate::storage::places) fn descriptor_position(
        &self,
        position: (BlockId, usize),
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        let end = self.block(position.0).ok()?.operations.len();
        let before = if position.1 == usize::MAX {
            end
        } else {
            position.1
        };
        (before <= end)
            .then_some(before)
            .and_then(|before| u32::try_from(before).ok())
            .map(|before| (position.0, before))
    }

    /// Resolve the predicate from the exact immutable descriptor source.
    /// Shared inputs remain symbolic entry requirements; a produced view may
    /// use only reconstructed source facts or its authenticated callee contract.
    pub(in crate::storage::places) fn byte_source_at(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &Lineage,
        concerns: Construct,
        position: (BlockId, usize),
    ) -> Result<ScalarTerm, crate::Unbound> {
        let source = self
            .byte_source_from_contents(references, tables, predicate, actual, concerns, position);
        // The predicate operand and the later argument can be separate
        // whole copies of the same shared descriptor. Use the exact subject
        // resolved by byte_source, never its backing or a wider window.
        let subject;
        let actual = match &source {
            Ok(ScalarTerm::ByteSequencePredicate { root, path, .. }) if path.is_empty() => {
                let StructuralPlaceKind::OperationResult { producer, .. } = self
                    .root_kind(*root, concerns)
                    .map_err(crate::Unbound::Refused)?
                else {
                    return source;
                };
                subject = Lineage {
                    root: *root,
                    segments: Vec::new(),
                };
                // The symbolic subject denotes the bytes at production. Both
                // an evaluation and a later use must still see that version.
                if self
                    .byte_subject_current(references, &subject, producer, position, concerns)
                    .map_err(crate::Unbound::Refused)?
                {
                    return source;
                }
                &subject
            }
            Err(crate::Unbound::Unproved(_)) => actual,
            _ => return source,
        };
        match self
            .saved_byte_predicate(references, predicate, actual, concerns, position)
            .map_err(crate::Unbound::Refused)?
        {
            SavedBytePredicate::Current(term) => Ok(term),
            SavedBytePredicate::Retired => Err(crate::Unbound::Unproved(
                "a write that may overlap the bytes retired the saved byte predicate",
            )),
            SavedBytePredicate::Absent if source.is_ok() => Err(crate::Unbound::Unproved(
                "the produced view no longer has a proven byte version",
            )),
            SavedBytePredicate::Absent => source,
        }
    }

    /// Resolve the portable byte-contents observation or concrete literal bytes
    /// of the byte sequence at `actual` at `position`.
    ///
    /// Equal descriptors, aliases, or lengths never prove content equality.
    /// Every returned observation names one immutable or provably unmodified
    /// byte version:
    /// - `Literal(bytes)` for an exact byte-sequence literal
    /// - `Observation { Entry, root, path }` for a readable formal whose bytes
    ///   are immutable (`SharedBorrow` shared byte view) or provably unchanged
    ///   from entry to `position`
    /// - `Observation { Current, root, path }` for a block arrival or operation
    ///   result whose bytes are provably unchanged from production to `position`
    ///
    /// Any write that may overlap the bytes retires the observation.
    pub(in crate::storage::places) fn byte_contents_at(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        actual: &Lineage,
        concerns: Construct,
        position: (BlockId, usize),
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        let mut current = actual.clone();
        let mut hops = 0usize;
        while current.segments.is_empty() && hops < 8 {
            hops += 1;
            let StructuralPlaceKind::OperationResult { producer, .. } = self
                .root_kind(current.root, concerns)
                .map_err(crate::Unbound::Refused)?
            else {
                break;
            };
            let producer_op = self
                .operation(producer, concerns)
                .map_err(crate::Unbound::Refused)?;
            let producer_at = Construct::Operation(producer);
            let next = match &producer_op.kind {
                OperationKind::MoveStructuralValue { source }
                | OperationKind::ReclassifyStorage { source } => Some(
                    self.argument(source, producer_at)
                        .map_err(crate::Unbound::Refused)?,
                ),
                OperationKind::StructuralLeafCopy { source, path } => Some(
                    self.stored_at(*source, path, producer_at)
                        .map_err(crate::Unbound::Refused)?,
                ),
                OperationKind::ByteSequenceSubslice { source, .. }
                    if terminal_semantics::byte_subslice_is_whole(self.lowered, producer_op) =>
                {
                    Some(
                        self.argument(source, producer_at)
                            .map_err(crate::Unbound::Refused)?,
                    )
                }
                OperationKind::EstablishElementView { source, .. }
                | OperationKind::EstablishMutableElementView { source, .. } => Some(
                    self.argument(source, producer_at)
                        .map_err(crate::Unbound::Refused)?,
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
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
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
                | OperationKind::AtomicFence { .. } => None,
            };
            let Some(next) = next else {
                break;
            };
            current = next;
        }

        let used = self
            .byte_use_point(position)
            .map_err(crate::Unbound::Refused)?;

        if !current.segments.is_empty() {
            let readable_formal = self
                .lowered
                .structural_parameter(current.root)
                .is_some_and(|formal| formal.access != StructuralAccess::WriteOnlyBorrow);
            if readable_formal {
                let shared_view = match self
                    .shape(&current, concerns)
                    .map_err(crate::Unbound::Refused)?
                {
                    Shape::View => true,
                    Shape::Typed(ty) => self
                        .module
                        .structural_type(ty)
                        .is_some_and(|ty| ty.shape.is_shared_readable_byte_view()),
                    Shape::ArrayWindow { .. }
                    | Shape::Scalar(_)
                    | Shape::Atomic(_)
                    | Shape::Payload(_) => false,
                };
                let unchanged = if shared_view {
                    self.payloads_unchanged_at(&[Backing::direct(current.clone())], None, used)
                        .map_err(crate::Unbound::Refused)?
                } else if let Some(at) = self.descriptor_position(position)
                    && let Some(watched) = self
                        .byte_observation_backings(references, &current, at, concerns)
                        .map_err(crate::Unbound::Refused)?
                {
                    self.payloads_unchanged_at(&watched, None, used)
                        .map_err(crate::Unbound::Refused)?
                } else {
                    false
                };
                if unchanged
                    && let Some(path) = current
                        .segments
                        .iter()
                        .map(|segment| {
                            bindings::canonical_segment(segment)
                                .map(semantic_vocabulary::ScalarReadProjection::Static)
                        })
                        .collect::<Option<Vec<_>>>()
                {
                    return Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Entry,
                        root: current.root,
                        path,
                    });
                }
            }
            let mut trace = self.budget();
            trace.observations = Observations::WholeInput;
            if let Reached::Input(origin) = self
                .reaching(
                    references,
                    tables,
                    Asked::Contents(&current),
                    position,
                    &mut trace,
                    concerns,
                )
                .map_err(crate::Unbound::Refused)?
                && self
                    .lowered
                    .structural_parameter(origin)
                    .is_some_and(|formal| {
                        formal.access == StructuralAccess::SharedBorrow
                            && self
                                .module
                                .structural_type(formal.structural_type)
                                .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    })
            {
                return Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                    version: semantic_vocabulary::ContentPlaceVersion::Entry,
                    root: origin,
                    path: Vec::new(),
                });
            }
            return Err(crate::Unbound::Unproved(
                "the stored byte sequence has no proven byte version on every path",
            ));
        }

        match self
            .root_kind(current.root, concerns)
            .map_err(crate::Unbound::Refused)?
        {
            StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                let bytes = self
                    .literal_bytes(current.root, concerns)
                    .map_err(crate::Unbound::Refused)?
                    .ok_or_else(|| {
                        crate::Unbound::Refused(
                            self.foreign(concerns, "a byte literal has no exact establishment"),
                        )
                    })?;
                Ok(semantic_vocabulary::ByteContentsClauseValue::Literal(
                    bytes.to_vec(),
                ))
            }
            StructuralPlaceKind::Parameter { .. } => {
                let formal = self
                    .lowered
                    .structural_parameter(current.root)
                    .ok_or_else(|| {
                        crate::Unbound::Refused(
                            self.foreign(concerns, "a byte input has no declared parameter"),
                        )
                    })?;
                if formal.access == StructuralAccess::WriteOnlyBorrow {
                    return Err(crate::Unbound::Unproved(
                        "a write-only parameter has no readable byte contents",
                    ));
                }
                if formal.access == StructuralAccess::SharedBorrow
                    && self
                        .module
                        .structural_type(formal.structural_type)
                        .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                {
                    return Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Entry,
                        root: current.root,
                        path: Vec::new(),
                    });
                }
                let Some(at) = self.descriptor_position(position) else {
                    return Err(crate::Unbound::Unproved(
                        "the byte input has no observable descriptor position",
                    ));
                };
                let Some(watched) = self
                    .byte_observation_backings(references, &current, at, concerns)
                    .map_err(crate::Unbound::Refused)?
                else {
                    return Err(crate::Unbound::Unproved(
                        "the byte input has no proven backing storage",
                    ));
                };
                if self
                    .payloads_unchanged_at(&watched, None, used)
                    .map_err(crate::Unbound::Refused)?
                {
                    Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Entry,
                        root: current.root,
                        path: Vec::new(),
                    })
                } else {
                    Err(crate::Unbound::Unproved(
                        "a write that may overlap the bytes retired the byte-contents observation",
                    ))
                }
            }
            StructuralPlaceKind::BlockParameter { block, .. } => {
                let formal = terminal_semantics::arrival_parameter(self.lowered, current.root)
                    .ok_or_else(|| {
                        crate::Unbound::Refused(
                            self.foreign(concerns, "a byte arrival has no exact formal"),
                        )
                    })?;
                if formal.access == StructuralAccess::WriteOnlyBorrow {
                    return Err(crate::Unbound::Unproved(
                        "a write-only arrival has no readable byte contents",
                    ));
                }
                if formal.access == StructuralAccess::SharedBorrow
                    && self
                        .module
                        .structural_type(formal.structural_type)
                        .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                {
                    return Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: current.root,
                        path: Vec::new(),
                    });
                }
                let start = ProgramPoint::BlockEntry(block);
                if !self
                    .graph
                    .dominates(start, used)
                    .map_err(crate::Unbound::Refused)?
                {
                    return Err(crate::Unbound::Unproved(
                        "the byte arrival does not dominate this use",
                    ));
                }
                let since = self.graph.locate(start).map_err(crate::Unbound::Refused)?;
                let Some(at) = self.descriptor_position(since) else {
                    return Err(crate::Unbound::Unproved(
                        "the byte arrival has no observable descriptor position",
                    ));
                };
                let Some(watched) = self
                    .byte_observation_backings(references, &current, at, concerns)
                    .map_err(crate::Unbound::Refused)?
                else {
                    return Err(crate::Unbound::Unproved(
                        "the byte arrival has no proven backing storage",
                    ));
                };
                if self
                    .payloads_unchanged_at(&watched, Some(since), used)
                    .map_err(crate::Unbound::Refused)?
                {
                    Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: current.root,
                        path: Vec::new(),
                    })
                } else {
                    Err(crate::Unbound::Unproved(
                        "a write that may overlap the bytes retired the byte-contents observation",
                    ))
                }
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                if let Some(bytes) = self
                    .literal_bytes(current.root, concerns)
                    .map_err(crate::Unbound::Refused)?
                {
                    return Ok(semantic_vocabulary::ByteContentsClauseValue::Literal(
                        bytes.to_vec(),
                    ));
                }
                if self
                    .byte_subject_current(references, &current, producer, position, concerns)
                    .map_err(crate::Unbound::Refused)?
                {
                    Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: current.root,
                        path: Vec::new(),
                    })
                } else {
                    Err(crate::Unbound::Unproved(
                        "the produced byte view no longer has a proven byte version",
                    ))
                }
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => Err(crate::Unbound::Unproved(
                "this storage root has no proven byte-contents observation",
            )),
        }
    }

    /// Record bidirectional content-equality facts for `ByteSequenceEqual` when
    /// both operands resolve to proven, unmodified byte-contents versions.
    pub(crate) fn byte_equal_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        let OperationKind::ByteSequenceEqual { left, right } = &operation.kind else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .scalar_ref()
            .filter(|result| result.scalar_type.is_boolean())
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a byte equality test has no declared Boolean result",
                )
            })?;
        let left_arg = self.byte_operand_argument(left, concerns)?;
        let right_arg = self.byte_operand_argument(right, concerns)?;
        let left_place = self.argument(&left_arg, concerns)?;
        let right_place = self.argument(&right_arg, concerns)?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a byte equality test has no position"))?;
        let left_contents =
            match self.byte_contents_at(references, tables, &left_place, concerns, (block, before))
            {
                Ok(contents) => contents,
                Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {
                    return Ok(Vec::new());
                }
                Err(crate::Unbound::Refused(refused)) => return Err(refused),
            };
        let right_contents = match self.byte_contents_at(
            references,
            tables,
            &right_place,
            concerns,
            (block, before),
        ) {
            Ok(contents) => contents,
            Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {
                return Ok(Vec::new());
            }
            Err(crate::Unbound::Refused(refused)) => return Err(refused),
        };
        let result_term = ScalarTerm::value(result.id, result.scalar_type);
        let is_true = Proposition::Equal(result_term.clone(), ScalarTerm::Boolean(true));
        let is_false = Proposition::Equal(result_term, ScalarTerm::Boolean(false));
        let equality =
            semantic_vocabulary::ClauseIdentity::byte_contents(left_contents, right_contents);
        if let Some(equal_literals) = equality.byte_contents_literal_equality() {
            return Ok(vec![if equal_literals { is_true } else { is_false }]);
        }
        let equal_prop = Proposition::DeclarationIdentity(equality);
        let unequal_prop = Proposition::Implication {
            premise: Box::new(equal_prop.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        };
        Ok(vec![
            Proposition::Implication {
                premise: Box::new(is_true.clone()),
                conclusion: Box::new(equal_prop.clone()),
            },
            Proposition::Implication {
                premise: Box::new(equal_prop),
                conclusion: Box::new(is_true),
            },
            Proposition::Implication {
                premise: Box::new(is_false.clone()),
                conclusion: Box::new(unequal_prop.clone()),
            },
            Proposition::Implication {
                premise: Box::new(unequal_prop),
                conclusion: Box::new(is_false),
            },
        ])
    }

    fn byte_subject_current(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        subject: &Lineage,
        producer: OperationId,
        position: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<bool> {
        let start = ProgramPoint::AfterOperation(producer);
        let used = self.byte_use_point(position)?;
        if !self.graph.dominates(start, used)? {
            return Ok(false);
        }
        let since = self.graph.locate(start)?;
        let Some(at) = self.descriptor_position(since) else {
            return Ok(false);
        };
        let Some(watched) = self.byte_observation_backings(references, subject, at, concerns)?
        else {
            return Ok(false);
        };
        self.payloads_unchanged_at(&watched, Some(since), used)
    }

    /// Resolve the predicate from what the descriptor's bytes are known to
    /// hold: literal contents, a shared input or a producer's established domain.
    fn byte_source_from_contents(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &Lineage,
        concerns: Construct,
        position: (BlockId, usize),
    ) -> Result<ScalarTerm, crate::Unbound> {
        if !actual.segments.is_empty() {
            // Follow the selected descriptor through field stores and copies.
            // A different value on any arrival prevents a common answer.
            let mut trace = self.budget();
            trace.observations = Observations::BytePredicate(predicate);
            let reached = self
                .reaching(
                    references,
                    tables,
                    Asked::Contents(actual),
                    position,
                    &mut trace,
                    concerns,
                )
                .map_err(crate::Unbound::Refused)?;
            if let Reached::BytePredicate(holds) = reached {
                return Ok(ScalarTerm::Boolean(holds));
            }
            let (block, before) = position;
            let operations = &self
                .block(block)
                .map_err(crate::Unbound::Refused)?
                .operations;
            let used = match before.min(operations.len()).checked_sub(1) {
                Some(last) => ProgramPoint::AfterOperation(operations[last].id),
                None => ProgramPoint::BlockEntry(block),
            };
            // An unchanged shared-byte-view field of a readable formal still
            // names its entry bytes.
            let readable_formal = self
                .lowered
                .structural_parameter(actual.root)
                .is_some_and(|formal| formal.access != StructuralAccess::WriteOnlyBorrow);
            let shared_view = match self
                .shape(actual, concerns)
                .map_err(crate::Unbound::Refused)?
            {
                Shape::View => true,
                Shape::Typed(ty) => self
                    .module
                    .structural_type(ty)
                    .is_some_and(|ty| ty.shape.is_shared_readable_byte_view()),
                Shape::ArrayWindow { .. }
                | Shape::Scalar(_)
                | Shape::Atomic(_)
                | Shape::Payload(_) => false,
            };
            if readable_formal
                && shared_view
                && self
                    .payloads_unchanged_at(&[Backing::direct(actual.clone())], None, used)
                    .map_err(crate::Unbound::Refused)?
                && let Some(path) = actual
                    .segments
                    .iter()
                    .map(bindings::canonical_segment)
                    .collect::<Option<Vec<_>>>()
            {
                return Ok(ScalarTerm::byte_sequence_predicate(
                    predicate,
                    actual.root,
                    path,
                ));
            }
            // A shared byte view or fixed byte array stored in a field keeps the
            // predicate of the unmodified input or cast parameter supplying it on
            // every path.
            trace.reset_dirty(self.graph.block_count(), self.boundaries.reaching_budget);
            trace.observations = Observations::WholeInput;
            if let Reached::Input(origin) = self
                .reaching(
                    references,
                    tables,
                    Asked::Contents(actual),
                    position,
                    &mut trace,
                    concerns,
                )
                .map_err(crate::Unbound::Refused)?
            {
                if self
                    .lowered
                    .structural_parameter(origin)
                    .is_some_and(|formal| formal.access == StructuralAccess::SharedBorrow)
                {
                    return self.byte_source(predicate, origin, concerns);
                }
                if matches!(
                    self.root_kind(origin, concerns)
                        .map_err(crate::Unbound::Refused)?,
                    StructuralPlaceKind::BlockParameter { .. }
                ) && terminal_semantics::arrival_parameter(self.lowered, origin).is_some_and(
                    |parameter| {
                        parameter.access == StructuralAccess::Owned
                            && terminal_semantics::byte_parameter_predicates(self.module, parameter)
                                .is_some_and(|facts| {
                                    facts.predicates().any(|fact| fact.implies(predicate))
                                })
                    },
                ) {
                    return Ok(ScalarTerm::Boolean(true));
                }
            }
            return Err(crate::Unbound::Unproved(
                "the stored byte view has no established predicate on every path",
            ));
        }
        let mut required = terminal_psi::ByteSequencePredicateSet::EMPTY;
        required.insert(predicate);
        if let Some(at) = self.descriptor_position(position)
            && terminal_semantics::incoming_byte_sequence_argument_predicates(
                self.module,
                self.lowered,
                references,
                at,
                &StructuralArgument::whole(actual.root, StructuralAccess::SharedBorrow),
            )
            .is_some_and(|facts| facts.implies(required))
        {
            return Ok(ScalarTerm::Boolean(true));
        }
        self.byte_source(predicate, actual.root, concerns)
    }

    fn byte_use_point(&self, position: (BlockId, usize)) -> Checked<ProgramPoint> {
        let (block, before) = position;
        let operations = &self.block(block)?.operations;
        Ok(match before.min(operations.len()).checked_sub(1) {
            Some(last) => ProgramPoint::AfterOperation(operations[last].id),
            None => ProgramPoint::BlockEntry(block),
        })
    }

    fn byte_observation_backings(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        actual: &Lineage,
        evaluated_at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        at: Construct,
    ) -> Checked<Option<Vec<Backing>>> {
        let origins = match self.payload_backings(references, actual, evaluated_at, at) {
            Ok(origins) if !origins.is_empty() => origins,
            Ok(_) => return Ok(None),
            Err(refused)
                if matches!(
                    refused.reason,
                    RefusalReason::Unsupported | RefusalReason::Unestablished
                ) =>
            {
                return Ok(None);
            }
            Err(refused) => return Err(refused),
        };
        let mut watched = vec![Backing::direct(actual.clone())];
        watched.extend(
            origins
                .iter()
                .map(|origin| Backing::direct(origin.place().clone())),
        );
        Ok(Some(watched))
    }

    /// A byte predicate evaluated earlier over this exact descriptor still
    /// describes its bytes when no write that may overlap them, and no rebinding
    /// of the descriptor, happens on any path from that evaluation to
    /// `position` (byte_views.md, evaluated content predicates). The answer is
    /// the saved Boolean itself, so a branch on that Boolean proves the
    /// predicate. Unknown backing never proves the bytes unchanged.
    fn saved_byte_predicate(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &Lineage,
        concerns: Construct,
        position: (BlockId, usize),
    ) -> Checked<SavedBytePredicate> {
        let used = self.byte_use_point(position)?;
        let mut saved: Option<(OperationId, ValueId, ScalarType)> = None;
        let mut retired = false;
        for candidate_block in &self.lowered.blocks {
            for (index, operation) in candidate_block.operations.iter().enumerate() {
                let OperationKind::ByteSequencePredicate {
                    operand,
                    predicate: evaluated,
                } = &operation.kind
                else {
                    continue;
                };
                if *evaluated != predicate {
                    continue;
                }
                let at = Construct::Operation(operation.id);
                let Ok(source) = self.byte_operand_argument(operand, at) else {
                    continue;
                };
                let evaluated_place = self.argument(&source, at)?;
                let mut aliased = evaluated_place.clone();
                let mut reborrow_origin: Option<(BlockId, usize)> = None;
                let mut hops = 0usize;
                while aliased != *actual && aliased.segments.is_empty() && hops < 8 {
                    hops += 1;
                    let StructuralPlaceKind::OperationResult { producer, .. } =
                        self.root_kind(aliased.root, at)?
                    else {
                        break;
                    };
                    let producer_op = self.operation(producer, at)?;
                    let producer_at = Construct::Operation(producer);
                    let next = match &producer_op.kind {
                        OperationKind::MoveStructuralValue { source }
                        | OperationKind::ReclassifyStorage { source } => {
                            Some(self.argument(source, producer_at)?)
                        }
                        OperationKind::StructuralLeafCopy { source, path } => {
                            Some(self.stored_at(*source, path, producer_at)?)
                        }
                        OperationKind::ByteSequenceSubslice { source, .. }
                            if terminal_semantics::byte_subslice_is_whole(
                                self.lowered,
                                producer_op,
                            ) =>
                        {
                            Some(self.argument(source, producer_at)?)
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
                        | OperationKind::AtomicFence { .. } => None,
                    };
                    let Some(next) = next else {
                        break;
                    };
                    reborrow_origin =
                        Some(self.graph.locate(ProgramPoint::AfterOperation(producer))?);
                    aliased = next;
                }
                if aliased != *actual
                    || !self
                        .graph
                        .dominates(ProgramPoint::AfterOperation(operation.id), used)?
                {
                    continue;
                }
                let Some(evaluated_at) = self.descriptor_position((candidate_block.id, index))
                else {
                    continue;
                };
                let Some(watched) =
                    self.byte_observation_backings(references, actual, evaluated_at, at)?
                else {
                    continue;
                };
                let since = reborrow_origin.unwrap_or((candidate_block.id, index + 1));
                if !self.payloads_unchanged_at(&watched, Some(since), used)? {
                    retired = true;
                    continue;
                }
                let result = operation.result.scalar_ref().ok_or_else(|| {
                    self.foreign(concerns, "a byte predicate has no scalar result")
                })?;
                // Of two current evaluations, keep the later one: the
                // program branches on the one closest to its use.
                let later = if let Some((earlier, _, _)) = saved {
                    self.graph.dominates(
                        ProgramPoint::AfterOperation(earlier),
                        ProgramPoint::AfterOperation(operation.id),
                    )?
                } else {
                    true
                };
                if later {
                    saved = Some((operation.id, result.id, result.scalar_type));
                }
            }
        }
        Ok(match saved {
            Some((_, result, scalar_type)) => {
                SavedBytePredicate::Current(ScalarTerm::value(result, scalar_type))
            }
            None if retired => SavedBytePredicate::Retired,
            None => SavedBytePredicate::Absent,
        })
    }

    pub(in crate::storage::places) fn byte_source(
        &self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        concerns: Construct,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut states = IdTable::from_rows(
            self.lowered
                .structural_places
                .iter()
                .map(|place| (place.id, BytePredicateState::Unseen)),
        )
        .map_err(|_| {
            crate::Unbound::Refused(self.foreign(
                concerns,
                "byte source places are not dense in declaration order",
            ))
        })?;
        self.byte_source_with(predicate, place, concerns, &mut states)
    }

    pub(in crate::storage::places) fn byte_source_with(
        &self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        concerns: Construct,
        states: &mut IdTable<PlaceId, BytePredicateState>,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let state = states.get_mut(place).ok_or_else(|| {
            crate::Unbound::Refused(self.foreign(concerns, "a byte source names no declared place"))
        })?;
        match state {
            BytePredicateState::Resolved(result) => return Ok(result.clone()),
            BytePredicateState::Visiting => {
                return Err(crate::Unbound::Unproved(
                    "a byte predicate of a view copied in a cycle",
                ));
            }
            BytePredicateState::Unseen => *state = BytePredicateState::Visiting,
        }
        let refused = crate::Unbound::Refused;
        let establishes_predicate = || {
            terminal_semantics::byte_sequence_source_predicates(self.module, self.lowered, place)
                .is_some_and(|facts| facts.predicates().any(|fact| fact.implies(predicate)))
        };
        let result = match self.root_kind(place, concerns).map_err(refused)? {
            StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                let bytes = self
                    .literal_bytes(place, concerns)
                    .map_err(refused)?
                    .ok_or_else(|| {
                        crate::Unbound::Refused(
                            self.foreign(concerns, "a byte literal has no exact establishment"),
                        )
                    })?;
                ScalarTerm::Boolean(predicate.holds_for(bytes))
            }
            StructuralPlaceKind::Parameter { .. } => {
                let shared = self
                    .lowered
                    .structural_parameter(place)
                    .is_some_and(|formal| {
                        formal.access == StructuralAccess::SharedBorrow
                            && self
                                .module
                                .structural_type(formal.structural_type)
                                .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    });
                if !shared {
                    return Err(crate::Unbound::Unproved(
                        "a byte predicate of an input that is not an immutable shared byte view",
                    ));
                }
                ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
            }
            StructuralPlaceKind::BlockParameter { .. } => {
                let formal = terminal_semantics::arrival_parameter(self.lowered, place)
                    .ok_or_else(|| {
                        crate::Unbound::Refused(
                            self.foreign(concerns, "a byte arrival has no exact formal"),
                        )
                    })?;
                if !self
                    .module
                    .structural_type(formal.structural_type)
                    .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                {
                    return Err(crate::Unbound::Unproved(
                        "a byte arrival is not a shared view",
                    ));
                }
                // A declared type can forget a domain on a cast. The bytes
                // still establish the predicate if every incoming view did.
                if establishes_predicate() {
                    ScalarTerm::Boolean(true)
                } else {
                    ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
                }
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let operation = self.operation(producer, concerns).map_err(refused)?;
                let source = match &operation.kind {
                    OperationKind::MoveStructuralValue { source }
                    | OperationKind::ReclassifyStorage { source }
                        if source.path.is_empty() =>
                    {
                        Some(source.place)
                    }
                    OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                        Some(*source)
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
                    | OperationKind::AtomicFence { .. } => None,
                };
                if let Some(source) = source {
                    self.byte_source_with(predicate, source, concerns, states)?
                } else if matches!(
                    operation.kind,
                    terminal_psi::call_structural_pair_pattern!(..)
                        | OperationKind::CallMachine { .. }
                        | OperationKind::BoundaryCall { .. }
                        | OperationKind::EstablishElementView { .. }
                        | OperationKind::ByteSequenceSubslice { .. }
                        | OperationKind::StructuralLeafCopy { .. }
                        | OperationKind::MoveStructuralValue { .. }
                ) {
                    if establishes_predicate() {
                        ScalarTerm::Boolean(true)
                    } else if matches!(
                        operation.kind,
                        OperationKind::BoundaryCall { .. }
                            | OperationKind::ByteSequenceSubslice { .. }
                    ) && self
                        .module
                        .structural_type(self.root_type(place, concerns).map_err(refused)?)
                        .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    {
                        // The operation contributes only a conditional premise
                        // from its exact source; no annotation proves this term.
                        ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
                    } else {
                        return Err(crate::Unbound::Unproved(
                            "a byte result does not establish this predicate",
                        ));
                    }
                } else {
                    return Err(crate::Unbound::Unproved(
                        "a byte result has no admitted predicate source",
                    ));
                }
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {
                return Err(crate::Unbound::Unproved(
                    "a byte predicate has no established source",
                ));
            }
        };
        if let Some(slot) = states.get_mut(place) {
            *slot = BytePredicateState::Resolved(result.clone());
        }
        Ok(result)
    }

    /// A shared subslice inherits window-preserving predicates; an exact whole
    /// window also preserves UTF-8 and other predicates of the entire source.
    /// Keep the source condition in the proof: an annotation grants no fact.
    pub(crate) fn subslice_predicate_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        use semantic_vocabulary::ByteSequencePredicate;

        let OperationKind::ByteSequenceSubslice { source, .. } = &operation.kind else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .structural()
            .ok_or_else(|| self.foreign(concerns, "a byte subslice has no structural result"))?;
        if !self
            .declaration(result.structural_type, concerns)?
            .shape
            .is_shared_readable_byte_view()
        {
            return Ok(Vec::new());
        }
        let whole = terminal_semantics::byte_subslice_is_whole(self.lowered, operation);
        let source = self.argument(source, concerns)?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a byte subslice has no producer position"))?;
        let mut known = Vec::new();
        let mut last_producer_current: Option<(OperationId, bool)> = None;
        for predicate in ByteSequencePredicate::ALL {
            if !whole && !predicate.is_subslice_preserving() {
                continue;
            }
            let from_contents = self.byte_source_from_contents(
                references,
                tables,
                predicate,
                &source,
                concerns,
                (block, before),
            );
            let term = match &from_contents {
                Ok(ScalarTerm::ByteSequencePredicate { root, path, .. }) if path.is_empty() => {
                    let resolved = match self.root_kind(*root, concerns) {
                        Ok(StructuralPlaceKind::OperationResult { producer, .. }) => {
                            let current = match last_producer_current {
                                Some((prev, ok)) if prev == producer => ok,
                                _ => {
                                    let subject = Lineage {
                                        root: *root,
                                        segments: Vec::new(),
                                    };
                                    let ok = self.byte_subject_current(
                                        references,
                                        &subject,
                                        producer,
                                        (block, before),
                                        concerns,
                                    )?;
                                    last_producer_current = Some((producer, ok));
                                    ok
                                }
                            };
                            if current {
                                from_contents
                            } else {
                                let subject = Lineage {
                                    root: *root,
                                    segments: Vec::new(),
                                };
                                match self.saved_byte_predicate(
                                    references,
                                    predicate,
                                    &subject,
                                    concerns,
                                    (block, before),
                                )? {
                                    SavedBytePredicate::Current(term) => Ok(term),
                                    SavedBytePredicate::Retired | SavedBytePredicate::Absent => {
                                        continue;
                                    }
                                }
                            }
                        }
                        Ok(_) => from_contents,
                        Err(refusal) => return Err(refusal),
                    };
                    match resolved {
                        Ok(term) => term,
                        Err(crate::Unbound::Refused(refusal)) => return Err(refusal),
                        Err(_) => continue,
                    }
                }
                Ok(term) => term.clone(),
                Err(crate::Unbound::Refused(refusal)) => return Err(refusal.clone()),
                Err(crate::Unbound::Unproved(_)) => match self.saved_byte_predicate(
                    references,
                    predicate,
                    &source,
                    concerns,
                    (block, before),
                )? {
                    SavedBytePredicate::Current(term) => term,
                    SavedBytePredicate::Retired | SavedBytePredicate::Absent => continue,
                },
                Err(crate::Unbound::Unsupported(_)) => continue,
            };
            for inherited in ByteSequencePredicate::ALL {
                if predicate.implies(inherited) {
                    let destination =
                        ScalarTerm::byte_sequence_predicate(inherited, result.place, Vec::new());
                    known.push(Proposition::Implication {
                        premise: Box::new(Proposition::Equal(
                            term.clone(),
                            ScalarTerm::Boolean(true),
                        )),
                        conclusion: Box::new(Proposition::Equal(
                            destination,
                            ScalarTerm::Boolean(true),
                        )),
                    });
                }
            }
        }
        Ok(known)
    }

    /// The octets of the literal whose home is `place`, when `place` is a
    /// literal's home and exactly one operation establishes it.
    pub(in crate::storage::places) fn literal_bytes(
        &self,
        place: PlaceId,
        concerns: Construct,
    ) -> Checked<Option<&'a [u8]>> {
        if !matches!(
            self.root_kind(place, concerns)?,
            StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) {
            return Ok(None);
        }
        let mut producers = self.lowered.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .filter_map(|operation| match &operation.kind {
                    OperationKind::EstablishByteSequenceLiteral {
                        destination, bytes, ..
                    } if *destination == place => Some(bytes.as_slice()),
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
                    | OperationKind::AtomicFence { .. } => None,
                })
        });
        Ok(match (producers.next(), producers.next()) {
            (Some(bytes), None) => Some(bytes),
            (None, _) | (Some(_), Some(_)) => None,
        })
    }

    /// The exact byte at `index` of a shared byte view when every arrival into
    /// `place` comes directly from byte-sequence literals (through whole moves,
    /// copies, or cast/join block parameters) that agree on that byte.
    pub(in crate::storage::places) fn literal_byte_at(
        &self,
        place: PlaceId,
        index: u64,
        concerns: Construct,
    ) -> Checked<Option<u8>> {
        let Some(offset) = usize::try_from(index).ok() else {
            return Ok(None);
        };
        let mut visiting = Vec::new();
        self.literal_byte_at_with(place, offset, concerns, &mut visiting)
    }

    pub(in crate::storage::places) fn literal_byte_at_with(
        &self,
        place: PlaceId,
        offset: usize,
        concerns: Construct,
        visiting: &mut Vec<PlaceId>,
    ) -> Checked<Option<u8>> {
        if visiting.contains(&place) {
            return Ok(None);
        }
        visiting.push(place);
        let result = match self.root_kind(place, concerns)? {
            StructuralPlaceKind::ByteSequenceLiteral { .. } => Ok(self
                .literal_bytes(place, concerns)?
                .and_then(|bytes| bytes.get(offset).copied())),
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let operation = self.operation(producer, concerns)?;
                match &operation.kind {
                    OperationKind::MoveStructuralValue { source }
                    | OperationKind::ReclassifyStorage { source }
                        if source.path.is_empty() =>
                    {
                        self.literal_byte_at_with(source.place, offset, concerns, visiting)
                    }
                    OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                        self.literal_byte_at_with(*source, offset, concerns, visiting)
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
            StructuralPlaceKind::BlockParameter { block, position } => {
                let Ok(position) = usize::try_from(position) else {
                    visiting.pop();
                    return Ok(None);
                };
                let mut agreed: Option<u8> = None;
                let mut saw_arrival = false;
                for source_block in &self.lowered.blocks {
                    let arrivals: Vec<&[StructuralArgument]> = match &source_block.terminator {
                        Terminator::Jump {
                            target,
                            structural_arguments,
                            ..
                        } if *target == block => vec![structural_arguments.as_slice()],
                        Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => [when_true, when_false]
                            .into_iter()
                            .filter(|edge| edge.target == block)
                            .map(|edge| edge.structural_arguments.as_slice())
                            .collect(),
                        Terminator::StructuralCase { cases, .. } => cases
                            .iter()
                            .filter(|edge| edge.target == block)
                            .map(|edge| edge.structural_arguments.as_slice())
                            .collect(),
                        Terminator::EliminateEmpty { .. }
                        | Terminator::InvokeNoNormal { .. }
                        | Terminator::ExternalCompletion { .. }
                        | Terminator::Jump { .. }
                        | Terminator::Return { .. }
                        | Terminator::ReturnUnit { .. }
                        | Terminator::ReturnStructural { .. }
                        | Terminator::Crash { .. }
                        | Terminator::PrivilegeExit { .. } => Vec::new(),
                    };
                    for arguments in arrivals {
                        saw_arrival = true;
                        let Some(arg) = arguments.get(position) else {
                            visiting.pop();
                            return Ok(None);
                        };
                        if !arg.path.is_empty() {
                            visiting.pop();
                            return Ok(None);
                        }
                        let Some(byte) =
                            self.literal_byte_at_with(arg.place, offset, concerns, visiting)?
                        else {
                            visiting.pop();
                            return Ok(None);
                        };
                        if let Some(previous) = agreed {
                            if previous != byte {
                                visiting.pop();
                                return Ok(None);
                            }
                        } else {
                            agreed = Some(byte);
                        }
                    }
                }
                Ok(saw_arrival.then_some(agreed).flatten())
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => Ok(None),
        };
        visiting.pop();
        result
    }
}
