// Checks byte and element view formation, subslices, fixed-array conversions, extent equations, and rank-preservation against immediately preceding length measurements.

use super::super::{Shape, Storage};
use arena::IdTable;
use semantic_vocabulary::{
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_check_tables::{Checked, Construct, ProgramPoint};
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, Operation, OperationKind, StructuralAccess,
    StructuralArgument, StructuralMultiplicity, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

/// Source length, scaling factor, and extent measured by a `WholeRepresentation` view.
pub(in crate::storage::places) struct RepresentationCount {
    pub(in crate::storage::places) source_length: ValueId, // Measured directly before the `WholeRepresentation` op.
    pub(in crate::storage::places) factor: u64, // Exact `source_layout.size / target_layout.size`, always nonzero.
    pub(in crate::storage::places) source_extent: terminal_semantics::CollectionExtent, // Unscaled source extent; `extent_contents` multiplies by `factor`.
}

pub(in crate::storage::places) fn count_type() -> ScalarType {
    ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is valid"),
    )
}

pub(in crate::storage::places) fn is_plain_byte_element(
    element: &StructuralTypeDeclaration,
) -> bool {
    element.requires.is_empty()
        && element.scalar_restriction.is_none()
        && matches!(element.shape, StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
            if !integer.is_address()
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && integer.bits() == Some(8))
}

impl<'a> Storage<'a> {
    /// Resolves a byte predicate against the descriptor directly before `operation`.
    fn byte_operand_predicate(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &super::super::Lineage,
        operation: &Operation,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let concerns = Construct::Operation(operation.id);
        let (block, after) = self
            .graph
            .locate(terminal_check_tables::ProgramPoint::AfterOperation(
                operation.id,
            ))
            .map_err(crate::Unbound::Refused)?;
        let before = after.checked_sub(1).ok_or_else(|| {
            crate::Unbound::Refused(
                self.foreign(concerns, "a byte observation has no instruction position"),
            )
        })?;
        self.byte_source_at(
            references,
            tables,
            predicate,
            actual,
            concerns,
            (block, before),
        )
    }

    /// Equations refer to a literal, shared input, or the original bytes
    /// of a produced view. `byte_source_at` checks that version at every use.
    pub(in crate::storage::places) fn stable_byte_predicate_equation(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        operation: &Operation,
    ) -> Checked<Option<Proposition>> {
        let OperationKind::ByteSequencePredicate { operand, .. } = &operation.kind else {
            return Ok(None);
        };
        let concerns = Construct::Operation(operation.id);
        let Some(observation) = terminal_semantics::structural_effect_leaf_observation(operation)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
        else {
            return Ok(None);
        };
        let root_type = self.root_type(operand.source(), concerns)?;
        let Some(mut equation) = terminal_semantics::byte_predicate_equation(
            &observation,
            root_type,
            &self.module.types.structural_types,
        ) else {
            return Ok(None);
        };
        let Proposition::Equal(result, ScalarTerm::ByteSequencePredicate { predicate, .. }) =
            &mut equation
        else {
            return Ok(None);
        };
        let result = std::mem::replace(result, ScalarTerm::Boolean(false));
        let predicate = *predicate;
        let actual = self.argument(&self.byte_operand_argument(operand, concerns)?, concerns)?;
        let subject =
            match self.byte_operand_predicate(references, tables, predicate, &actual, operation) {
                Ok(subject) => subject,
                Err(crate::Unbound::Refused(refusal)) => return Err(refusal),
                Err(_) => return Ok(None),
            };
        let stable = match &subject {
            ScalarTerm::Boolean(_) => true,
            ScalarTerm::ByteSequencePredicate { root, path, .. } if path.is_empty() => {
                terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.lowered.structural_parameters,
                    *root,
                )
                .is_some_and(|formal| formal.access == StructuralAccess::SharedBorrow)
                    || matches!(
                        self.root_kind(*root, concerns)?,
                        StructuralPlaceKind::OperationResult { .. }
                    )
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => false,
        };
        Ok(stable.then_some(Proposition::Equal(result, subject)))
    }

    /// Emits elementwise byte bounds implied by the source's predicate (`AsciiOnly` <= 127,
    /// `NoNul` >= 1). UTF-8 alone implies no per-byte bound.
    pub(in crate::storage::places) fn byte_read_predicate_premises(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &super::super::MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        use semantic_vocabulary::{ByteSequencePredicate, IntegerSign, IntegerType, IntegerValue};
        let concerns = Construct::Operation(operation.id);
        let field_source;
        let source = match &operation.kind {
            OperationKind::ByteSequenceRead { source, .. } => source,
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            } => {
                let root = self.root_type(*source, concerns)?;
                let declaration = terminal_semantics::projected_field_declaration(
                    self.type_index,
                    root,
                    path,
                    *field,
                )
                .ok_or_else(|| self.foreign(concerns, "a byte read names no declared field"))?;
                let mut field_path = Vec::with_capacity(path.len() + 1);
                field_path.extend_from_slice(path);
                field_path.push(StructuralPathSegment::Field(declaration.identity));
                field_source = StructuralArgument {
                    place: *source,
                    path: field_path.into(),
                    access: StructuralAccess::SharedBorrow,
                };
                &field_source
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
            | OperationKind::AtomicFence { .. } => return Ok(Vec::new()),
        };
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a byte read has no scalar result"))?;
        if result.scalar_type != ScalarType::Integer(byte) {
            if matches!(operation.kind, OperationKind::ByteSequenceRead { .. })
                && matches!(
                    result.scalar_type,
                    ScalarType::Integer(integer)
                        if integer.sign() == IntegerSign::Unsigned
                            && !integer.is_address()
                            && matches!(integer.bits(), Some(32 | 64))
                )
            {
                return Ok(Vec::new());
            }
            return Err(self.foreign(concerns, "a byte read has another result carrier"));
        }
        let actual = self.argument(source, concerns)?;
        let mut declared_predicates = None;
        let mut premises = Vec::new();
        for (predicate, bound, lower) in [
            (ByteSequencePredicate::AsciiOnly, 127u8, false),
            (ByteSequencePredicate::NoNul, 1u8, true),
        ] {
            let condition = match self
                .byte_operand_predicate(references, tables, predicate, &actual, operation)
            {
                Ok(term) => term,
                Err(crate::Unbound::Refused(refused)) => return Err(refused),
                Err(_) => {
                    // Both bounds fall back to the same declared facts.
                    let known = declared_predicates.get_or_insert_with(|| {
                        terminal_semantics::byte_sequence_argument_predicates(
                            self.module,
                            self.lowered,
                            source,
                        )
                        .unwrap_or_default()
                    });
                    if known.bits() & predicate.mask_bit() == 0 {
                        continue;
                    }
                    ScalarTerm::Boolean(true)
                }
            };
            let read = ScalarTerm::value(result.id, result.scalar_type);
            let limit = ScalarTerm::integer(byte, IntegerValue::Unsigned(u128::from(bound)))
                .expect("a byte bound is representable");
            let consequence = if lower {
                Proposition::LessOrEqual(limit, read)
            } else {
                Proposition::LessOrEqual(read, limit)
            };
            premises.push(Proposition::Implication {
                premise: Box::new(Proposition::Equal(condition, ScalarTerm::Boolean(true))),
                conclusion: Box::new(consequence),
            });
        }
        Ok(premises)
    }

    pub(in crate::storage::places) fn byte_shape(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<StructuralTypeShape> {
        let root = self.root_type(root, concerns)?;
        terminal_semantics::runtime_structural_path_tip(self.type_index, root, path)
            .map(|declaration| declaration.shape.clone())
            .or_else(|| {
                terminal_semantics::runtime_structural_field(self.type_index, root, path)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .map(StructuralTypeShape::ByteSequence)
            })
            .ok_or_else(|| self.foreign(concerns, "a byte view without its exact descriptor type"))
    }

    /// Checks passing a fixed byte array as a borrowed byte slice; uses the same rule as
    /// view creation so callees cannot strengthen the type or gain ungranted access.
    pub(in crate::storage::places) fn byte_array_presentation(
        &self,
        argument: &StructuralArgument,
        parameter: &terminal_psi::StructuralParameterDeclaration,
        concerns: Construct,
    ) -> Checked<bool> {
        let actual_type = self.root_type(argument.place, concerns)?;
        let Some(selected) = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            actual_type,
            &argument.path,
        ) else {
            return Ok(false);
        };
        let (
            terminal_psi::StructuralTypeShape::FixedArray { element, .. },
            terminal_psi::StructuralTypeShape::ByteSequence(_),
        ) = (
            &selected.shape,
            &self.declaration(parameter.structural_type, concerns)?.shape,
        )
        else {
            return Ok(false);
        };
        let backing =
            self.collection_backing_source(argument, parameter.position, Some(*element), concerns)?;
        if terminal_semantics::fixed_byte_array_loan(
            self.type_index,
            self.module.types.structural_domains.iter(),
            &backing,
            argument,
            parameter,
        )
        .is_none()
        {
            return Err(self.violation(
                concerns,
                "an array loan without byte-view type, extent and qualification correspondence",
            ));
        }
        Ok(true)
    }

    /// Checks the original input or result backing an array before passing or creating a view.
    fn collection_backing_source(
        &self,
        argument: &StructuralArgument,
        position: u32,
        erased_element: Option<semantic_vocabulary::StructuralTypeId>,
        concerns: Construct,
    ) -> Checked<std::borrow::Cow<'_, terminal_psi::StructuralParameterDeclaration>> {
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(argument.place, concerns)?,
            &argument.path,
        )
        .ok_or_else(|| self.foreign(concerns, "array backing lost its typed storage path"))?;
        let backing =
            terminal_semantics::structural_argument_source(self.lowered, argument.place, position)
                .ok_or_else(|| {
                    self.foreign(concerns, "an array loan lost its actual root contract")
                })?;
        let unclaimed = !self
            .lowered
            .entry_claims
            .iter()
            .any(|claim| claim.input == argument.place)
            && !self
                .lowered
                .content_entry_claims
                .iter()
                .any(|claim| claim.input.root == argument.place)
            && !self
                .lowered
                .producing_operation(argument.place)
                .is_some_and(|(operation, _)| {
                    !operation.result.as_structural().is_some_and(|result| {
                        result.claims.is_empty() && result.qualification_establishments.is_empty()
                    })
                });
        let element_admitted = if let Some(element) = erased_element {
            self.declared_requires(element).is_some_and(<[_]>::is_empty)
                && self
                    .declaration(element, concerns)?
                    .scalar_restriction
                    .is_none()
        } else {
            true
        };
        if !unclaimed
            || !self
                .declared_requires(selected.id)
                .is_some_and(<[_]>::is_empty)
            || !element_admitted
        {
            return Err(self.violation(
                concerns,
                "an array view without plain element storage and unclaimed backing",
            ));
        }
        Ok(backing)
    }

    /// Checks creating an element or byte view over an array or descriptor; loan checking
    /// separately verifies access and lifetime.
    pub(in crate::storage::places) fn array_view_formation(
        &self,
        operation: &Operation,
    ) -> Checked<terminal_semantics::CollectionExtent> {
        use terminal_psi::{ElementViewRegion, StructuralPathQualification};
        let concerns = Construct::Operation(operation.id);
        let (destination, source, element, region, access, multiplicity) = match &operation.kind {
            OperationKind::EstablishElementView {
                destination,
                source,
                element,
                region,
            } => (
                *destination,
                source,
                *element,
                *region,
                StructuralAccess::SharedBorrow,
                StructuralMultiplicity::Unrestricted,
            ),
            OperationKind::EstablishMutableElementView {
                destination,
                source,
                element,
                region,
            } => (
                *destination,
                source,
                *element,
                *region,
                StructuralAccess::MutableBorrow,
                StructuralMultiplicity::Affine,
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
                return Err(self.foreign(concerns, "array view has no formation operation"));
            }
        };
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "array view has no descriptor result"))?;
        let whole_representation = matches!(region, ElementViewRegion::WholeRepresentation { .. });
        // `WholeRepresentation` supplies no mutable access (`byte_views.md`).
        if whole_representation && access != StructuralAccess::SharedBorrow {
            return Err(self.violation(
                concerns,
                "an exclusive whole-representation view without establishment and handback evidence",
            ));
        }
        if destination != result.place
            || source.access != access
            || !(region == ElementViewRegion::WholeCollection || whole_representation)
            || result.multiplicity != multiplicity
            || !result.qualifications.is_empty()
            || (whole_representation && !result.projected_qualifications.is_empty())
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || !self
                .declared_requires(result.structural_type)
                .is_some_and(<[_]>::is_empty)
            || self
                .declaration(result.structural_type, concerns)?
                .scalar_restriction
                .is_some()
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "array view changes its descriptor type, access or ownership",
            ));
        }
        // `u8` arrays form borrowed byte views; other types form `ElementView` (`byte_views.md`).
        // Loan checking separately proves exclusive views have no competing live borrower.
        let typed = match self.declaration(result.structural_type, concerns)?.shape {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(declared),
            }) if declared == access => false,
            StructuralTypeShape::ElementView {
                element: declared,
                access: Some(declared_access),
            } if declared == element && declared_access == access => true,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                return Err(self.foreign(
                    concerns,
                    "array view changes its descriptor type, access or ownership",
                ));
            }
        };
        if whole_representation {
            return self
                .representation_count(operation)
                .map(|count| count.source_extent);
        }
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(source.place, concerns)?,
            &source.path,
        )
        .ok_or_else(|| self.foreign(concerns, "array view lost its captured storage"))?;
        let backing = terminal_semantics::collection_backing(self.type_index, selected.id, element)
            .ok_or_else(|| self.foreign(concerns, "collection view changes its element type"))?;
        // Typed views keep element defaults; byte views expose raw byte layout instead.
        let keeps_element = typed
            && matches!(
                selected.shape,
                StructuralTypeShape::ElementView { element: actual, .. }
                    | StructuralTypeShape::FixedArray { element: actual, .. } if element == actual
            );
        let actual = self.collection_backing_source(
            source,
            0,
            (!keeps_element).then_some(element),
            concerns,
        )?;
        let (whole, projected) = StructuralPathQualification::select_restorable(
            &actual.qualifications,
            &actual.projected_qualifications,
            &source.path,
        )
        .ok_or_else(|| {
            self.violation(
                concerns,
                "a collection view cannot discard an enclosing qualification",
            )
        })?;
        // Shared byte views can read qualified backing without taking its qualification;
        // storage windows still check the backing's predicates at the read.
        let shared_predicate_backing = access == StructuralAccess::SharedBorrow
            && !typed
            && whole.iter().all(|id| {
                self.module
                    .types
                    .structural_domains
                    .binary_search_by_key(id, |domain| domain.id)
                    .ok()
                    .and_then(|index| self.module.types.structural_domains.get(index))
                    .is_some_and(|domain| {
                        domain.carrier == selected.id && domain.is_pure_predicate()
                    })
            });
        if (!whole.is_empty() && !shared_predicate_backing)
            || projected
                .iter()
                .any(|row| !typed || !row.is_element_membership())
            || !actual.additional_input_qualifications.is_empty()
        {
            return Err(self.violation(
                concerns,
                "collection view cannot preserve these backing qualifications",
            ));
        }
        if backing.storage == terminal_semantics::CollectionStorage::Borrowed {
            if !self.storage_access(source.place, &source.path, concerns, access)?
                || !terminal_semantics::descriptor_reborrow_shapes_match(
                    &selected.shape,
                    source.access,
                    Some(access),
                    &self.declaration(result.structural_type, concerns)?.shape,
                    access,
                )
            {
                return Err(self.violation(
                    concerns,
                    "collection view needs its exact plain backing and access",
                ));
            }
            return Ok(backing.extent);
        }
        if !matches!(selected.shape, StructuralTypeShape::FixedArray { element: actual, .. } if actual == element)
        {
            return Err(self.foreign(concerns, "array view changes its element type"));
        }
        if matches!(
            backing.extent,
            terminal_semantics::CollectionExtent::Parameter { .. }
                | terminal_semantics::CollectionExtent::Application(_)
        ) {
            let is_byte = is_plain_byte_element(self.declaration(element, concerns)?);
            if typed == is_byte
                || source.path.iter().any(|segment| {
                    matches!(
                        segment,
                        terminal_psi::StructuralPathSegment::FixedRange { .. }
                            | terminal_psi::StructuralPathSegment::AllElements
                            | terminal_psi::StructuralPathSegment::RepresentationView { .. }
                    )
                })
            {
                return Err(self.foreign(
                    concerns,
                    "symbolic collection view needs its exact whole backing and element descriptor",
                ));
            }
            // Symbolic extents have no concrete byte window to enumerate; return directly.
            return Ok(backing.extent);
        }
        let window = if typed {
            // Reject typed element views of public raw byte arrays; use byte descriptors instead.
            // `[Secret<u8>; N]` has secret scalar elements and legitimately forms a typed
            // `ElementView` over `Secret<u8>` (since `ByteSequence` carries public bytes only).
            let is_secret_byte_array = matches!(
                selected.shape,
                StructuralTypeShape::FixedArray { element, .. }
                    if terminal_semantics::scalar_qualifications::primitive_secrecy(
                        self.module,
                        element,
                    )
                    .is_secret()
            );
            if !is_secret_byte_array
                && terminal_semantics::fixed_byte_extent(self.type_index, selected.id).is_some()
            {
                return Err(self.foreign(concerns, "a byte array forms a typed element view"));
            }
            terminal_semantics::fixed_collection_storage_window(
                self.type_index,
                actual.structural_type,
                &source.path,
            )
        } else {
            // Allow empty arrays here; call-site presentation separately requires nonempty backing.
            terminal_semantics::fixed_collection_storage_window(
                self.type_index,
                actual.structural_type,
                &source.path,
            )
            .filter(|window| {
                terminal_semantics::fixed_byte_extent(self.type_index, selected.id)
                    == Some(window.backing_length)
            })
        }
        .ok_or_else(|| {
            self.foreign(
                concerns,
                "array view is missing its whole-array storage scope",
            )
        })?;
        if window.backing_path != source.path
            || window.offset != 0
            || window.length != window.backing_length
        {
            return Err(self.foreign(
                concerns,
                "array view needs its whole plain backing without qualification loss",
            ));
        }
        Ok(terminal_semantics::CollectionExtent::Fixed(window.length))
    }

    /// Checks a `WholeRepresentation` re-view of a shared borrowed descriptor (`byte_views.md`):
    /// both element layouts must be total and padding-free, target size must divide source size
    /// with no stronger alignment, and `source_length` must be measured directly before this op.
    /// Returns the source descriptor's extent (unscaled; `extent_contents` scales it).
    /// Inline arrays are rejected because they have no captured length measurement.
    pub(in crate::storage::places) fn representation_count(
        &self,
        operation: &Operation,
    ) -> Checked<RepresentationCount> {
        use terminal_psi::ElementViewRegion;
        let concerns = Construct::Operation(operation.id);
        let OperationKind::EstablishElementView {
            source,
            element,
            region: region @ ElementViewRegion::WholeRepresentation { source_length, .. },
            ..
        } = &operation.kind
        else {
            return Err(self.foreign(
                concerns,
                "a whole-representation count requested for another operation",
            ));
        };
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.type_index,
            self.root_type(source.place, concerns)?,
            &source.path,
        )
        .ok_or_else(|| self.foreign(concerns, "a re-view lost its captured source"))?;
        let Some(terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
            backing,
            source: source_layout,
            target: target_layout,
        }) = terminal_semantics::element_view_shape_region_geometry(
            self.type_index,
            &selected.shape,
            *element,
            *region,
            source.access,
        )
        else {
            return Err(self.violation(
                concerns,
                "a whole-representation view whose target elements do not exactly tile its source elements",
            ));
        };
        let StructuralTypeShape::ElementView {
            element: source_element,
            ..
        } = selected.shape
        else {
            return Err(self.violation(
                concerns,
                "a whole-representation view needs a readable borrowed source view",
            ));
        };
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "a whole-representation view lost its result"))?;
        let result_type = self.declaration(result.structural_type, concerns)?;
        let element_type = self.declaration(*element, concerns)?;
        // Byte descriptors require the canonical byte element type, not a 1-byte wrapper record.
        if terminal_semantics::collection_backing(
            [result_type, element_type].into_iter(),
            result_type.id,
            element_type.id,
        )
        .is_none()
        {
            return Err(self.foreign(concerns, "a byte view re-views elements that are not bytes"));
        }
        let actual = self.collection_backing_source(source, 0, Some(source_element), concerns)?;
        if !self
            .declared_requires(*element)
            .is_some_and(<[_]>::is_empty)
            || self
                .declaration(*element, concerns)?
                .scalar_restriction
                .is_some()
        {
            return Err(self.violation(
                concerns,
                "an array view without plain element storage and unclaimed backing",
            ));
        }
        let (whole, projected) = terminal_psi::StructuralPathQualification::select_restorable(
            &actual.qualifications,
            &actual.projected_qualifications,
            &source.path,
        )
        .ok_or_else(|| {
            self.violation(
                concerns,
                "a collection view cannot discard an enclosing qualification",
            )
        })?;
        if !whole.is_empty()
            || !projected.is_empty()
            || !actual.additional_input_qualifications.is_empty()
        {
            return Err(self.violation(
                concerns,
                "collection view needs its whole plain backing without qualification loss",
            ));
        }
        if backing.storage != terminal_semantics::CollectionStorage::Borrowed
            || !self.storage_access(
                source.place,
                &source.path,
                concerns,
                StructuralAccess::SharedBorrow,
            )?
        {
            return Err(self.violation(
                concerns,
                "a whole-representation view needs a readable borrowed source view",
            ));
        }
        let measured = self.measured_window(operation, *source_length, |kind| {
            matches!(kind, OperationKind::ElementViewLength { source: measured }
                | OperationKind::ByteSequenceLength { source: measured }
                if terminal_semantics::same_descriptor_coordinate(measured, source))
        })?;
        if !measured {
            return Err(self.foreign(
                concerns,
                "a whole-representation view whose source length is not its view's measurement directly before it",
            ));
        }
        let factor = source_layout
            .size
            .checked_div(target_layout.size)
            .filter(|factor| *factor != 0)
            .ok_or_else(|| self.foreign(concerns, "a re-view has no tiling factor"))?;
        Ok(RepresentationCount {
            source_length: *source_length,
            factor,
            source_extent: backing.extent,
        })
    }

    /// Returns the overflow check for `WholeRepresentation`: `source_length * factor` fits `u64`.
    pub(in crate::storage::places) fn representation_count_goal(
        &self,
        operation: &Operation,
    ) -> Checked<Proposition> {
        self.array_view_formation(operation)?;
        let count = self.representation_count(operation)?;
        terminal_semantics::whole_representation_count_goal(count.source_length, count.factor)
            .ok_or_else(|| {
                self.foreign(
                    Construct::Operation(operation.id),
                    "a re-view has no canonical count goal",
                )
            })
    }

    /// Returns the byte-view operands for `ByteSequenceEqual` or `ByteSequencePredicate`.
    pub(in crate::storage::places) fn byte_observation_operands<'op>(
        &self,
        operation: &'op Operation,
    ) -> Checked<[Option<&'op terminal_psi::control_flow::ByteSequenceOperand>; 2]> {
        match &operation.kind {
            OperationKind::ByteSequenceEqual { left, right } => Ok([Some(left), Some(right)]),
            OperationKind::ByteSequencePredicate { operand, .. } => Ok([Some(operand), None]),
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
            | OperationKind::AtomicFence { .. } => Err(self.foreign(
                Construct::Operation(operation.id),
                "byte observations requested for another operation",
            )),
        }
    }

    /// Checks that every operand of a byte equality or predicate has a readable descriptor
    /// and an immediately preceding length measurement.
    pub(in crate::storage::places) fn observed_byte_views(
        &self,
        operation: &Operation,
    ) -> Checked<()> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        let concerns = Construct::Operation(operation.id);
        let operands = self.byte_observation_operands(operation)?;
        if !operation.result.scalar_ref().is_some_and(|result| {
            result.scalar_type.is_boolean() && result.qualifications == Default::default()
        }) {
            return Err(self.foreign(concerns, "a byte observation must produce a plain bool"));
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let operations = &self.block(block)?.operations;
        let count = operands.iter().flatten().count();
        for (ordinal, operand) in operands.into_iter().flatten().enumerate() {
            let actual = self.byte_operand_argument(operand, concerns)?;
            self.readable_byte_view(operation, actual.place, &actual.path)?;
            // `after` includes this op; one length op per operand must immediately precede it.
            let measured = after.checked_sub(count + 1 - ordinal)
                .and_then(|position| operations.get(position))
                .is_some_and(|measurement| {
                    let same = match (operand, &measurement.kind) {
                        (ByteSequenceOperand::Whole { source, .. }, OperationKind::ByteSequenceLength { source: observed }) => source == observed,
                        (ByteSequenceOperand::Field { source, field, .. }, OperationKind::StructuralByteSequenceFieldLength { source: root, path, field: observed }) => source.place == *root && source.path == *path && field == observed,
                        _ => false,
                    };
                    same && measurement.result.scalar_ref().is_some_and(|result| {
                        result.id == operand.length()
                            && matches!(result.scalar_type, ScalarType::Integer(integer)
                                if Ok(integer) == semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64))
                    })
                });
            if !measured {
                return Err(self.foreign(concerns, "a byte observation whose length is not its view's measurement directly before it"));
            }
        }
        Ok(())
    }

    /// Checks whether a descriptor binding stays unchanged between `from` and `until` in `block`.
    /// Payload-only calls may preserve it; replacements or overlapping writes invalidate it.
    pub(crate) fn rank_descriptor_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
    ) -> Checked<bool> {
        self.rank_storage_kept(references, source, block, from, until, true)
    }

    /// Checks whether a scalar field stays unchanged between `from` and `until` in `block`.
    /// Any write to the field, its owner, or a pointer prefix invalidates it.
    pub(crate) fn rank_scalar_field_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
    ) -> Checked<bool> {
        self.rank_storage_kept(references, source, block, from, until, false)
    }

    fn rank_storage_kept(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        source: &StructuralArgument,
        block: semantic_vocabulary::BlockId,
        from: usize,
        until: usize,
        extent: bool,
    ) -> Checked<bool> {
        let concerns = Construct::Block(block);
        let raw = self.argument(source, concerns)?;
        let access = self.backing_access(references, &raw, block, from, concerns)?;
        let observed = access.storage;
        let prefixes = access.pointers;
        let leaf = extent.then(|| {
            let mut leaf = observed.place.clone();
            leaf.segments
                .push(terminal_check_tables::bindings::Segment::Extent);
            leaf
        });
        for row in &self.log {
            if row.block != block || row.position <= from || row.position > until {
                continue;
            }
            if prefixes
                .iter()
                .any(|prefix| crate::places::overlap(&self.field_overlaps, &row.backing, prefix))
            {
                return Ok(false);
            }
            if crate::places::overlap(&self.field_overlaps, &row.backing, &observed) {
                let preserved = match &leaf {
                    Some(leaf) => self.call_preserves_extent(
                        references,
                        super::super::Asked::Contents(leaf),
                        row,
                        concerns,
                    )?,
                    None => false,
                };
                if !preserved {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Converts a whole or field byte operand to a shared `StructuralArgument`.
    pub(in crate::storage::places) fn byte_operand_argument(
        &self,
        operand: &terminal_psi::control_flow::ByteSequenceOperand,
        concerns: Construct,
    ) -> Checked<StructuralArgument> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        let source = operand.argument();
        if source.access != StructuralAccess::SharedBorrow {
            return Err(self.foreign(concerns, "a byte comparison without shared read access"));
        }
        match operand {
            ByteSequenceOperand::Whole { source, .. } => Ok(source.clone()),
            ByteSequenceOperand::Field { source, field, .. } => {
                self.byte_field_argument(source.place, &source.path, *field, concerns)
            }
        }
    }

    /// Resolves a byte-sequence field ID on the selected type into a `StructuralArgument`.
    pub(in crate::storage::places) fn byte_field_argument(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: semantic_vocabulary::StructuralFieldId,
        concerns: Construct,
    ) -> Checked<StructuralArgument> {
        let carrier = self.stored_at(root, path, concerns)?;
        let fields = match self.shape(&carrier, concerns)? {
            Shape::Typed(owner) => self.declaration(owner, concerns)?.shape.direct_fields(),
            Shape::Payload((_, case)) => Some(case.fields.as_slice()),
            Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::View => None,
        }
        .ok_or_else(|| self.foreign(concerns, "a byte field has no record or payload carrier"))?;
        let field = fields
            .iter()
            .find(|candidate| candidate.id == field)
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a byte field is not declared by its selected carrier",
                )
            })?;
        if field.field_type.byte_sequence_carrier().is_none() {
            return Err(self.foreign(concerns, "a byte field has another carrier"));
        }
        let mut path = path.to_vec();
        path.push(StructuralPathSegment::Field(field.identity));
        Ok(StructuralArgument {
            place: root,
            path: path.into(),
            access: StructuralAccess::SharedBorrow,
        })
    }

    pub(in crate::storage::places) fn readable_byte_view(
        &self,
        operation: &Operation,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let shape = self.byte_shape(root, path, concerns)?;
        let readable = matches!(
            shape,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None
                    | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            })
        );
        if !readable
            || !self.storage_access(root, path, concerns, StructuralAccess::SharedBorrow)?
        {
            return Err(self.violation(
                concerns,
                "a byte read without a readable descriptor occurrence",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn writable_byte_view(
        &self,
        operation: &Operation,
        destination: &StructuralArgument,
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let root = destination.place;
        let path = &destination.path;
        let source = terminal_semantics::structural_argument_source(self.lowered, root, 0)
            .ok_or_else(|| {
                self.foreign(concerns, "a byte store lost its descriptor declaration")
            })?;
        let mutable = match self.byte_shape(root, path, concerns)? {
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ) => true,
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
            ) => path.is_empty(),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        };
        let has_overlapping_projected_qual = source.projected_qualifications.iter().any(|qual| {
            path.is_empty() || qual.path.starts_with(path) || path.starts_with(&qual.path)
        });
        let has_blocking_requires = if path.is_empty() {
            !self
                .declared_requires(source.structural_type)
                .is_some_and(<[_]>::is_empty)
        } else {
            !self
                .declared_requires(source.structural_type)
                .is_some_and(|clauses| {
                    clauses.iter().all(|clause| {
                        let mut mentions_byte_predicate = false;
                        clause.visit_scalar_terms(|term| {
                            if matches!(term, ScalarTerm::ByteSequencePredicate { .. }) {
                                mentions_byte_predicate = true;
                            }
                        });
                        !mentions_byte_predicate
                    })
                })
        };
        if destination.access != StructuralAccess::MutableBorrow
            || !mutable
            || !self.storage_access(root, path, concerns, StructuralAccess::MutableBorrow)?
            || source.access == StructuralAccess::Owned
                && source.multiplicity != StructuralMultiplicity::Affine
            || !source.qualifications.is_empty()
            || has_overlapping_projected_qual
            || !source.additional_input_qualifications.is_empty()
            || has_blocking_requires
        {
            return Err(self.violation(
                concerns,
                "a byte store without an unqualified exclusive descriptor",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn writable_element_view(
        &self,
        operation: &Operation,
        destination: &StructuralArgument,
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let root = destination.place;
        let path = &destination.path;
        let source = terminal_semantics::structural_argument_source(self.lowered, root, 0)
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "an element view store lost its descriptor declaration",
                )
            })?;
        let mutable = match self.byte_shape(root, path, concerns)? {
            StructuralTypeShape::ElementView {
                access: Some(StructuralAccess::MutableBorrow),
                ..
            } => true,
            StructuralTypeShape::ElementView { access: None, .. } => path.is_empty(),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        };
        let has_overlapping_projected_qual = source.projected_qualifications.iter().any(|qual| {
            path.is_empty() || qual.path.starts_with(path) || path.starts_with(&qual.path)
        });
        let has_blocking_requires = !self
            .declared_requires(source.structural_type)
            .is_some_and(<[_]>::is_empty);
        if destination.access != StructuralAccess::MutableBorrow
            || !mutable
            || !self.storage_access(root, path, concerns, StructuralAccess::MutableBorrow)?
            || source.access == StructuralAccess::Owned
                && source.multiplicity != StructuralMultiplicity::Affine
            || !source.qualifications.is_empty()
            || has_overlapping_projected_qual
            || !source.additional_input_qualifications.is_empty()
            || has_blocking_requires
        {
            return Err(self.violation(
                concerns,
                "an element view store without an unqualified exclusive descriptor",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn subslice(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
    ) -> Checked<()> {
        let (source, typed) = match &operation.kind {
            OperationKind::ByteSequenceSubslice { source, .. } => (source, false),
            OperationKind::ElementViewSubslice { source, .. } => (source, true),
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
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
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
            | OperationKind::AtomicFence { .. } => unreachable!(),
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .as_structural()
            .ok_or_else(|| self.foreign(concerns, "a subslice has no descriptor result"))?;
        let destination = &self.declaration(result.structural_type, concerns)?.shape;
        let access = terminal_semantics::descriptor_results::descriptor_value_access_in(
            self.type_index,
            result.structural_type,
            result.multiplicity,
        )
        .filter(|access| {
            matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
        })
        .ok_or_else(|| self.foreign(concerns, "a subslice has no descriptor permission"))?;
        let multiplicity = if access == StructuralAccess::MutableBorrow {
            StructuralMultiplicity::Affine
        } else {
            StructuralMultiplicity::Unrestricted
        };
        if result.multiplicity != multiplicity
            || !result.qualifications.is_empty()
            || (!typed && !result.projected_qualifications.is_empty())
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "a subslice must produce its declared descriptor with the requested access and ownership",
            ));
        }
        let selected = self.byte_shape(source.place, &source.path, concerns)?;
        let element = match selected {
            StructuralTypeShape::ElementView { element, .. } if typed => Some(element),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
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
        let is_descriptor = |shape: &StructuralTypeShape| {
            if typed {
                matches!(
                    shape,
                    StructuralTypeShape::ElementView {
                        element: selected,
                        access: declared,
                    } if Some(*selected) == element && !declared.is_some_and(|declared| !access.admits_referent(declared))
                )
            } else {
                matches!(shape, StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView { access: declared })
                    if !declared.is_some_and(|declared| !access.admits_referent(declared)))
            }
        };
        if !is_descriptor(&selected)
            || !is_descriptor(destination)
            || source.access != access
            || !self.storage_access(source.place, &source.path, concerns, access)?
            || !terminal_semantics::descriptor_reborrow_shapes_match(
                &selected,
                source.access,
                Some(access),
                destination,
                access,
            )
        {
            return Err(self.violation(
                concerns,
                "a subslice without matching source and result access",
            ));
        }
        self.authenticated_view_backing(
            references,
            operation,
            source,
            typed,
            element,
            access,
            &is_descriptor,
        )?;
        // `Storage::uses` separately verifies descriptor availability; above checks its backing.
        if !matches!(
            self.shape(&self.argument(source, concerns)?, concerns)?,
            Shape::Typed(_) | Shape::View
        ) {
            return Err(self.foreign(concerns, "a subslice source is not a descriptor"));
        }
        Ok(())
    }

    /// Verifies every arrival of `source` comes from backing usable with `access`:
    /// a view parameter, a measured fixed array or bounded view, a checked
    /// provider/access view, or (for shared bytes) a literal.
    fn authenticated_view_backing(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
        source: &terminal_psi::StructuralArgument,
        typed: bool,
        element: Option<semantic_vocabulary::StructuralTypeId>,
        access: StructuralAccess,
        is_descriptor: &impl Fn(&StructuralTypeShape) -> bool,
    ) -> Checked<()> {
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorProviderOutput, DescriptorSourceOrigin,
        };
        let concerns = Construct::Operation(operation.id);
        let locations = self
            .descriptor_locations(&self.argument(source, concerns)?, concerns)?
            .ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "a subslice source without an exact descriptor location",
                )
            })?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let position = u32::try_from(after - 1).map_err(|_| {
            self.foreign(concerns, "a subslice position exceeds its descriptor graph")
        })?;
        // A helper's checked conversion survives in that origin's summary.
        // It can explain a change of element, never a change of access.
        let converted_source = |projection: &terminal_semantics::borrowed_storage::Projection| {
            let (original, target) = projection.converted_view_elements()?;
            let matches = match element {
                Some(expected) => expected == target,
                None => is_plain_byte_element(self.declaration(target, concerns).ok()?),
            };
            (access == StructuralAccess::SharedBorrow && matches).then_some(original)
        };
        let descriptor_matches = |shape: &StructuralTypeShape,
                                  converted: Option<semantic_vocabulary::StructuralTypeId>|
         -> Checked<bool> {
            Ok(is_descriptor(shape)
                || match shape {
                    StructuralTypeShape::ElementView {
                        element,
                        access: declared,
                    } if typed || access == StructuralAccess::SharedBorrow => {
                        !declared.is_some_and(|available| !access.admits_referent(available))
                            && (converted == Some(*element)
                                || self.view_arrives_with_element(source, *element, concerns)?)
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => false,
                })
        };
        let array_matches = |backing_element: semantic_vocabulary::StructuralTypeId,
                             length: &ArrayExtent,
                             converted: Option<semantic_vocabulary::StructuralTypeId>|
         -> Checked<bool> {
            // The view measured this array; const extents must belong here.
            let local_extent = match length {
                ArrayExtent::Literal(length) => *length != 0,
                ArrayExtent::Parameter { owner, .. } => *owner == self.machine,
                ArrayExtent::Application(_) => true,
            };
            let matching_element = converted == Some(backing_element)
                || match element {
                    Some(element) => {
                        backing_element == element
                            || self.view_arrives_with_element(source, backing_element, concerns)?
                    }
                    None => {
                        is_plain_byte_element(self.declaration(backing_element, concerns)?)
                            || (access == StructuralAccess::SharedBorrow
                                && self.view_arrives_with_element(
                                    source,
                                    backing_element,
                                    concerns,
                                )?)
                    }
                };
            Ok(local_extent && matching_element)
        };
        let authenticate_backing_path = |backing: PlaceId,
                                         raw_path: &[StructuralPathSegment],
                                         converted: Option<
            semantic_vocabulary::StructuralTypeId,
        >|
         -> Checked<bool> {
            let mut path = raw_path.to_vec();
            let root = self.root_type(backing, concerns)?;
            // Follow a reference slot (e.g. an incoming struct's `@[u8; 4]`
            // field) to its referent so both the reference's access and its
            // target array/view backing are checked together.
            for _ in 0..8 {
                if matches!(
                    self.root_kind(backing, concerns)?,
                    StructuralPlaceKind::Parameter { .. }
                ) && let Ok(shape) = self.byte_shape(backing, &path, concerns)
                    && descriptor_matches(&shape, converted)?
                    && self.storage_access(backing, &path, concerns, access)?
                {
                    return Ok(true);
                }
                let declaration =
                    terminal_semantics::runtime_structural_path_tip(self.type_index, root, &path);
                let Some(shape) = declaration.map(|declaration| &declaration.shape) else {
                    return Ok(false);
                };
                if matches!(shape, StructuralTypeShape::Reference { .. }) {
                    path.push(StructuralPathSegment::Referent);
                    continue;
                }
                return Ok(match shape {
                    StructuralTypeShape::FixedArray {
                        element: backing_element,
                        length,
                    } => {
                        array_matches(*backing_element, length, converted)?
                            && self.storage_access(backing, &path, concerns, access)?
                    }
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                        ..
                    }) => !typed && self.storage_access(backing, &path, concerns, access)?,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => false,
                });
            }
            Ok(false)
        };
        let authenticate_projected_backing =
            |backing: PlaceId,
             base_path: &[StructuralPathSegment],
             projection: &terminal_semantics::borrowed_storage::Projection|
             -> Checked<bool> {
                let converted = converted_source(projection);
                if matches!(
                    self.root_kind(backing, concerns)?,
                    StructuralPlaceKind::Parameter { .. }
                ) {
                    let captured = projection
                        .captured_address_path()
                        .ok()
                        .or_else(|| {
                            projection
                                .captured_indexed_window_backing(|(block, position)| {
                                    self.block(block).is_ok_and(|body| {
                                        (position as usize) <= body.operations.len()
                                    })
                                })
                                .and_then(|window_backing| {
                                    window_backing.captured_address_path().ok()
                                })
                        })
                        .unwrap_or_default();
                    let candidate_paths: [&[StructuralPathSegment]; 2] =
                        [&projection.path, captured.as_slice()];
                    for candidate in candidate_paths {
                        let mut full_path = Vec::with_capacity(base_path.len() + candidate.len());
                        full_path.extend_from_slice(base_path);
                        full_path.extend_from_slice(candidate);
                        if let Ok(shape) = self.byte_shape(backing, &full_path, concerns) {
                            let shape_ok = match &shape {
                                StructuralTypeShape::FixedArray {
                                    element: backing_element,
                                    length,
                                } => array_matches(*backing_element, length, converted)?,
                                StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::PrimitiveScalar(_)
                                | StructuralTypeShape::ByteSequence(_)
                                | StructuralTypeShape::ElementView { .. }
                                | StructuralTypeShape::Record { .. }
                                | StructuralTypeShape::Sum { .. }
                                | StructuralTypeShape::Mixed { .. }
                                | StructuralTypeShape::TargetSum { .. }
                                | StructuralTypeShape::AtomicCell(_)
                                | StructuralTypeShape::TypeParameter => {
                                    descriptor_matches(&shape, converted)?
                                }
                            };
                            if shape_ok
                                && self.storage_access(backing, &full_path, concerns, access)?
                            {
                                return Ok(true);
                            }
                        }
                    }
                }
                // A helper can return a slice of an inline field after erasing
                // the row index. Every step to that field must stay within the
                // lender's own storage.
                if base_path.is_empty()
                    && let Some((backing_element, length)) = projection.indexed_inline_window_array(
                        self.type_index,
                        self.root_type(backing, concerns)?,
                        |(block, position)| {
                            self.block(block)
                                .is_ok_and(|body| (position as usize) <= body.operations.len())
                        },
                    )
                {
                    return Ok(array_matches(backing_element, length, converted)?
                        && self.storage_access(backing, &[], concerns, access)?);
                }
                let mut enclosing_path = Vec::from(base_path);
                if let Some(enclosing) = projection.enclosing_storage() {
                    enclosing_path.extend(enclosing.path);
                } else {
                    enclosing_path.extend(super::static_storage_prefix(projection));
                }
                authenticate_backing_path(backing, &enclosing_path, converted)
            };
        for location in locations {
            let origins = references
                .symbolic_source_origins(self.machine, (block, position), &location)
                .filter(|origins| !origins.is_empty())
                .ok_or_else(|| {
                    crate::refusal(
                        terminal_check_tables::RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        "a subslice without established shared backing",
                    )
                })?;
            let mut saw_live = false;
            for origin in origins {
                if matches!(
                    origin,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                ) {
                    continue;
                }
                saw_live = true;
                let authenticated = match &origin {
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source: backing,
                        projection,
                    }) => authenticate_projected_backing(*backing, &[], projection)?,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                        machine,
                        place,
                    }) if !typed && access == StructuralAccess::SharedBorrow => self
                        .module
                        .machine(*machine)
                        .and_then(|machine| machine.structural_place(*place))
                        .is_some_and(|place| {
                            matches!(place.kind, StructuralPlaceKind::ByteSequenceLiteral { .. })
                        }),
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::AccessFormation {
                        machine,
                        operation,
                        ..
                    }) => self
                        .module
                        .machine(*machine)
                        .and_then(|machine| machine.operation(*operation))
                        .and_then(|operation| operation.result.as_structural())
                        .and_then(|result| self.declaration(result.structural_type, concerns).ok())
                        .map(|declaration| descriptor_matches(&declaration.shape, None))
                        .transpose()?
                        .unwrap_or(false),
                    DescriptorSourceOrigin::IncomingSlot(slot) => {
                        if matches!(
                            self.root_kind(slot.root, concerns)?,
                            StructuralPlaceKind::Parameter { .. }
                        ) && let Some(path) = self
                            .type_index
                            .descriptor_path(self.root_type(slot.root, concerns)?, &slot.path)
                        {
                            authenticate_backing_path(slot.root, &path, None)?
                        } else {
                            false
                        }
                    }
                    DescriptorSourceOrigin::IncomingContents { query, projection } => {
                        if !matches!(
                            self.root_kind(query.root, concerns)?,
                            StructuralPlaceKind::Parameter { .. }
                        ) {
                            false
                        } else if let Some(slot) = query.exact_location()
                            && let Some(path) = self
                                .type_index
                                .descriptor_path(self.root_type(slot.root, concerns)?, &slot.path)
                        {
                            authenticate_projected_backing(slot.root, &path, projection)?
                        } else if self.incoming_view_backing(&origin, concerns).is_ok() {
                            self.storage_access(query.root, &[], concerns, access)?
                        } else {
                            false
                        }
                    }
                    DescriptorSourceOrigin::OwnerBacking(_) => {
                        if let Ok(owner) = self.incoming_view_backing(&origin, concerns) {
                            self.storage_access(owner.root, &[], concerns, access)?
                        } else {
                            false
                        }
                    }
                    DescriptorSourceOrigin::Provider(provider) => {
                        if let Some(boundary) = self.module.boundary_machine(provider.boundary) {
                            match &provider.output {
                                DescriptorProviderOutput::Result(path) => {
                                    if let terminal_psi::BoundaryMachineResult::Structural(result) =
                                        &boundary.result
                                    {
                                        let shape =
                                            terminal_semantics::runtime_structural_path_tip(
                                                self.type_index,
                                                result.structural_type,
                                                path,
                                            )
                                            .map(|declaration| declaration.shape.clone())
                                            .or_else(
                                                || {
                                                    terminal_semantics::runtime_structural_field(
                                                        self.type_index,
                                                        result.structural_type,
                                                        path,
                                                    )
                                                    .and_then(|field| {
                                                        field.field_type.byte_sequence_carrier()
                                                    })
                                                    .map(StructuralTypeShape::ByteSequence)
                                                },
                                            );
                                        match shape {
                                            Some(shape) => descriptor_matches(&shape, None)?,
                                            None => false,
                                        }
                                    } else {
                                        false
                                    }
                                }
                                DescriptorProviderOutput::Stored(index) => {
                                    if let Some(output) =
                                        boundary.reference_outputs.get(*index as usize)
                                        && access.admits_referent(output.access)
                                    {
                                        let terminal_psi::BoundaryReferenceDestination::Parameter(
                                            parameter_position,
                                        ) = output.destination;
                                        let shape = boundary
                                            .structural_parameters
                                            .iter()
                                            .find(|parameter| {
                                                parameter.position == parameter_position
                                            })
                                            .and_then(|parameter| {
                                                terminal_semantics::runtime_structural_path_tip(
                                                    self.type_index,
                                                    parameter.structural_type,
                                                    &output.path,
                                                )
                                                .map(|declaration| declaration.shape.clone())
                                                .or_else(|| {
                                                    terminal_semantics::runtime_structural_field(
                                                        self.type_index,
                                                        parameter.structural_type,
                                                        &output.path,
                                                    )
                                                    .and_then(|field| {
                                                        field.field_type.byte_sequence_carrier()
                                                    })
                                                    .map(StructuralTypeShape::ByteSequence)
                                                })
                                            });
                                        match shape {
                                            Some(shape) => descriptor_matches(&shape, None)?,
                                            None => false,
                                        }
                                    } else {
                                        false
                                    }
                                }
                            }
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                if !authenticated {
                    return Err(self.violation(
                        concerns,
                        "a subslice without authenticated backing and access",
                    ));
                }
            }
            if !saw_live {
                return Err(crate::refusal(
                    terminal_check_tables::RefusalReason::Unestablished,
                    self.machine,
                    concerns,
                    "a subslice without established shared backing",
                ));
            }
        }
        Ok(())
    }

    /// Checks converting a view's whole window to `@[T; N]` or `@mutable [T; N]`:
    /// produces one affine unqualified reference backed by verified storage.
    pub(in crate::storage::places) fn fixed_array_view(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        operation: &Operation,
    ) -> Checked<()> {
        let OperationKind::ElementViewFixedArray { source, extent, .. } = &operation.kind else {
            unreachable!()
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation.result.as_structural().ok_or_else(|| {
            self.foreign(concerns, "a fixed-array reference has no carrier result")
        })?;
        let (referent, access) = match self.declaration(result.structural_type, concerns)?.shape {
            StructuralTypeShape::Reference {
                referent,
                access: access @ (StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            } => (referent, access),
            StructuralTypeShape::Reference { .. } => {
                return Err(self.violation(
                    concerns,
                    "a fixed-array reference that is neither shared nor mutable",
                ));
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
            | StructuralTypeShape::TypeParameter => {
                return Err(
                    self.foreign(concerns, "a fixed-array reference has no reference carrier")
                );
            }
        };
        let StructuralTypeShape::FixedArray {
            element: array_element,
            length,
        } = self.declaration(referent, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a fixed-array reference to no fixed array"));
        };
        if result.multiplicity != StructuralMultiplicity::Affine
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || !result.additional_input_qualifications.is_empty()
            || !result.claims.is_empty()
            || length.literal() != Some(*extent)
            || self.root_kind(result.place, concerns)?
                != (StructuralPlaceKind::OperationResult {
                    producer: operation.id,
                    structural_type: result.structural_type,
                })
        {
            return Err(self.foreign(
                concerns,
                "a fixed-array reference must produce one affine carrier of its stated extent",
            ));
        }
        let selected = self.byte_shape(source.place, &source.path, concerns)?;
        let (typed, element) = match selected {
            StructuralTypeShape::ElementView { element, .. } => (true, Some(element)),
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
            | StructuralTypeShape::TypeParameter => (false, None),
        };
        let matching_element = match element {
            Some(element) => element == array_element,
            None => is_plain_byte_element(self.declaration(array_element, concerns)?),
        };
        let is_descriptor = |shape: &StructuralTypeShape| {
            if typed {
                matches!(
                    shape,
                    StructuralTypeShape::ElementView {
                        element: selected,
                        access: declared,
                    } if Some(*selected) == element && !declared.is_some_and(|declared| !access.admits_referent(declared))
                )
            } else {
                matches!(shape, StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView { access: declared })
                    if !declared.is_some_and(|declared| !access.admits_referent(declared)))
            }
        };
        if !matching_element
            || !is_descriptor(&selected)
            || source.access != access
            || !self.storage_access(source.place, &source.path, concerns, access)?
        {
            return Err(self.violation(
                concerns,
                "a fixed-array reference without a matching view of its access",
            ));
        }
        self.authenticated_view_backing(
            references,
            operation,
            source,
            typed,
            element,
            access,
            &is_descriptor,
        )?;
        if !matches!(
            self.shape(&self.argument(source, concerns)?, concerns)?,
            Shape::Typed(_) | Shape::View
        ) {
            return Err(self.foreign(concerns, "a fixed-array reference source is not a view"));
        }
        Ok(())
    }

    /// Authenticate the adjacent u64 measurement separately from the bounds proof.
    fn measured_window(
        &self,
        operation: &Operation,
        length: ValueId,
        matches_source: impl FnOnce(&OperationKind) -> bool,
    ) -> Checked<bool> {
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let operations = &self.block(block)?.operations;
        Ok(after
            .checked_sub(2)
            .and_then(|position| operations.get(position))
            .is_some_and(|measurement| {
                matches_source(&measurement.kind)
                    && measurement.result.scalar_ref().is_some_and(|result| {
                        result.id == length && result.scalar_type == count_type()
                    })
            }))
    }

    /// Builds the extent-equality check for `ElementViewFixedArray` using its preceding length.
    pub(in crate::storage::places) fn fixed_array_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let OperationKind::ElementViewFixedArray { source, length, .. } = &operation.kind else {
            unreachable!()
        };
        let concerns = Construct::Operation(operation.id);
        let measured = self.measured_window(operation, *length, |kind| {
            matches!(kind, OperationKind::ByteSequenceLength { source: measured } if measured == source)
                || matches!(kind, OperationKind::ElementViewLength { source: measured }
                    if terminal_semantics::same_descriptor_coordinate(measured, source))
        })?;
        if !measured || types.get(*length).copied() != Some(count_type()) {
            return Err(self.foreign(
                concerns,
                "a fixed-array reference whose length is not its view's measurement directly before it",
            ));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a fixed-array reference has no canonical extent goal",
                )
            })
    }

    pub(in crate::storage::places) fn subslice_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let (source, start, end, length, typed) = match &operation.kind {
            OperationKind::ByteSequenceSubslice {
                source,
                start,
                end,
                length,
                ..
            } => (source, *start, *end, *length, false),
            OperationKind::ElementViewSubslice {
                source,
                start,
                end,
                length,
                ..
            } => (source, *start, *end, *length, true),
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
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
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
            | OperationKind::AtomicFence { .. } => unreachable!(),
        };
        let concerns = Construct::Operation(operation.id);
        let measured = self.measured_window(operation, length, |kind| match (kind, typed) {
            (OperationKind::ByteSequenceLength { source: measured }, false) => measured == source,
            (OperationKind::ElementViewLength { source: measured }, true) => {
                terminal_semantics::same_descriptor_coordinate(measured, source)
            }
            _ => false,
        })?;
        if !measured {
            return Err(self.foreign(
                concerns,
                "a subslice whose length is not its view's measurement directly before it",
            ));
        }
        let count = count_type();
        if [start, end, length]
            .iter()
            .any(|value| types.get(*value).copied() != Some(count))
        {
            return Err(self.foreign(concerns, "a subslice endpoint or length is not a u64"));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| self.foreign(concerns, "a subslice has no canonical bounds goal"))
    }

    /// Rebases a length measurement onto the single reaching descriptor producer.
    pub(in crate::storage::places) fn extent_equation(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &terminal_check_tables::MachineTables,
        measurement: &Operation,
        producer: OperationId,
        trace: &super::super::Reaching,
    ) -> Checked<Option<Proposition>> {
        let concerns = Construct::Operation(measurement.id);
        let Some(result) = measurement.result.scalar_ref() else {
            return Err(self.foreign(concerns, "a length measurement has no scalar result"));
        };
        let Some(extent) = self.extent_contents(
            references,
            tables,
            producer,
            ProgramPoint::AfterOperation(measurement.id),
            result.scalar_type,
            trace,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(result.id, result.scalar_type),
            extent,
        )))
    }

    // Skip length equations for loop-repeated producers whose SSA endpoint values may differ.
    fn repeated_extent(&self, producer: OperationId) -> Checked<bool> {
        let (origin, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        let mut seen = super::super::InlineBitset::new();
        let mut pending = self.graph.predecessors(origin)?.to_vec();
        while let Some(block) = pending.pop() {
            if block == origin {
                return Ok(true);
            }
            let at = super::super::index(block.get());
            if seen.insert(at) {
                pending.extend_from_slice(self.graph.predecessors(block)?);
            }
        }
        Ok(false)
    }

    /// Returns the symbolic length term produced by `producer` at `at`, if statically known.
    pub(in crate::storage::places) fn extent_contents(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &terminal_check_tables::MachineTables,
        producer: OperationId,
        at: ProgramPoint,
        scalar: ScalarType,
        trace: &super::super::Reaching,
    ) -> Checked<Option<semantic_vocabulary::ScalarTerm>> {
        use semantic_vocabulary::{IntegerValue, ScalarTerm};
        let concerns = Construct::Operation(producer);
        if scalar != count_type()
            || !self
                .graph
                .dominates(ProgramPoint::AfterOperation(producer), at)?
        {
            return Ok(None);
        }
        let ScalarType::Integer(integer) = scalar else {
            unreachable!()
        };
        let mut producer = producer;
        let mut history = self.snapshot_budget();
        loop {
            let Some(remaining) = history.remaining.checked_sub(1) else {
                return Ok(None);
            };
            history.remaining = remaining;
            let term = match &self.operation(producer, concerns)?.kind {
                OperationKind::EstablishByteSequenceLiteral { bytes, .. } => {
                    ScalarTerm::integer(integer, IntegerValue::Unsigned(bytes.len() as u128))
                }
                // Re-views hold `source_length * factor` items; the count check prevents overflow.
                OperationKind::EstablishElementView {
                    region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                    ..
                } => {
                    if (!self.current_extent(producer, trace)?
                        || !self.current_extent(producer, &history)?)
                        && self.repeated_extent(producer)?
                    {
                        return Ok(None);
                    }
                    let formation = self.operation(producer, concerns)?;
                    self.array_view_formation(formation)?;
                    let count = self.representation_count(formation)?;
                    ScalarTerm::exact_integer_multiply(
                        integer,
                        ScalarTerm::value(count.source_length, scalar),
                        ScalarTerm::integer(
                            integer,
                            IntegerValue::Unsigned(u128::from(count.factor)),
                        )
                        .map_err(|error| {
                            self.foreign(
                                concerns,
                                &format!("re-view factor has invalid scalar semantics: {error:?}"),
                            )
                        })?,
                    )
                }
                OperationKind::EstablishElementView { source, .. }
                | OperationKind::EstablishMutableElementView { source, .. } => {
                    match self.array_view_formation(self.operation(producer, concerns)?)? {
                        terminal_semantics::CollectionExtent::Fixed(length) => {
                            ScalarTerm::integer(integer, IntegerValue::Unsigned(length as u128))
                        }
                        terminal_semantics::CollectionExtent::StoredLength => {
                            if (!self.current_extent(producer, trace)?
                                || !self.current_extent(producer, &history)?)
                                && self.repeated_extent(producer)?
                            {
                                return Ok(None);
                            }
                            let mut leaf = self.argument(source, concerns)?;
                            leaf.segments
                                .push(terminal_check_tables::bindings::Segment::Extent);
                            let (block, after) =
                                self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                            match self.reaching(
                                references,
                                tables,
                                super::super::Asked::Contents(&leaf),
                                (block, after - 1),
                                &mut history,
                                concerns,
                            )? {
                                super::super::Reached::Extent(previous) => {
                                    producer = previous;
                                    continue;
                                }
                                super::super::Reached::Value(value) => {
                                    let actual =
                                        tables.values.checked(value, self.machine, concerns)?;
                                    if actual.scalar_type != scalar {
                                        return Err(self.foreign(
                                            concerns,
                                            "collection extent has another scalar type",
                                        ));
                                    }
                                    return Ok(Some(ScalarTerm::value(value, scalar)));
                                }
                                super::super::Reached::Input(_)
                                | super::super::Reached::InputProjection(_)
                                | super::super::Reached::Cycle
                                | super::super::Reached::ErasedTerm(_)
                                | super::super::Reached::Zero(_)
                                | super::super::Reached::PackedLane { .. }
                                | super::super::Reached::BytePredicate(_)
                                | super::super::Reached::Case(_)
                                | super::super::Reached::ExcludedCase
                                | super::super::Reached::Established(_)
                                | super::super::Reached::NamedCase { .. }
                                | super::super::Reached::Unknown
                                | super::super::Reached::Unestablished
                                | super::super::Reached::Open
                                | super::super::Reached::PossiblyOpen
                                | super::super::Reached::Closed => return Ok(None),
                            }
                        }
                        terminal_semantics::CollectionExtent::Parameter { owner, value } => {
                            return self
                                .declared_extent_term(
                                    ArrayExtent::Parameter { owner, value },
                                    tables,
                                    concerns,
                                )
                                .map(Some);
                        }
                        terminal_semantics::CollectionExtent::Application(application) => {
                            return self
                                .declared_extent_term(
                                    ArrayExtent::Application(application),
                                    tables,
                                    concerns,
                                )
                                .map(Some);
                        }
                        terminal_semantics::CollectionExtent::LiveLength { .. } => {
                            return Err(
                                self.foreign(concerns, "collection view has no captured length")
                            );
                        }
                    }
                }
                // Array literals have exact length; fixed arrays use `Held::extent_of`.
                OperationKind::EstablishStructuralArray { elements } => {
                    ScalarTerm::integer(integer, IntegerValue::Unsigned(elements.len() as u128))
                }
                OperationKind::ByteSequenceSubslice { start, end, .. }
                | OperationKind::ElementViewSubslice { start, end, .. } => {
                    if (!self.current_extent(producer, trace)?
                        || !self.current_extent(producer, &history)?)
                        && self.repeated_extent(producer)?
                    {
                        return Ok(None);
                    }
                    ScalarTerm::exact_integer_subtract(
                        integer,
                        ScalarTerm::value(*end, scalar),
                        ScalarTerm::value(*start, scalar),
                    )
                }
                OperationKind::ReclassifyStorage { source } => {
                    if (!self.current_extent(producer, trace)?
                        || !self.current_extent(producer, &history)?)
                        && self.repeated_extent(producer)?
                    {
                        return Ok(None);
                    }
                    let mut leaf = self.argument(source, concerns)?;
                    leaf.segments
                        .push(terminal_check_tables::bindings::Segment::Extent);
                    let (block, after) =
                        self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                    match self.reaching(
                        references,
                        tables,
                        super::super::Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut history,
                        concerns,
                    )? {
                        super::super::Reached::Extent(previous) => {
                            producer = previous;
                            continue;
                        }
                        super::super::Reached::Value(value) => {
                            let actual = tables.values.checked(value, self.machine, concerns)?;
                            if actual.scalar_type != scalar {
                                return Err(self.foreign(
                                    concerns,
                                    "reclassified collection extent has another scalar type",
                                ));
                            }
                            return Ok(Some(ScalarTerm::value(value, scalar)));
                        }
                        super::super::Reached::Input(_)
                        | super::super::Reached::InputProjection(_) => {
                            return Ok(self.entry_read(
                                tables,
                                &leaf,
                                &[],
                                scalar,
                                super::super::EntryContents::Unwritten,
                            ));
                        }
                        super::super::Reached::Cycle
                        | super::super::Reached::ErasedTerm(_)
                        | super::super::Reached::Zero(_)
                        | super::super::Reached::PackedLane { .. }
                        | super::super::Reached::BytePredicate(_)
                        | super::super::Reached::Case(_)
                        | super::super::Reached::ExcludedCase
                        | super::super::Reached::Established(_)
                        | super::super::Reached::NamedCase { .. }
                        | super::super::Reached::Unknown
                        | super::super::Reached::Unestablished
                        | super::super::Reached::Open
                        | super::super::Reached::PossiblyOpen
                        | super::super::Reached::Closed => return Ok(None),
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
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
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
                | OperationKind::AtomicFence { .. } => return Ok(None),
            }
            .map_err(|error| {
                self.foreign(
                    concerns,
                    &format!("descriptor extent has invalid scalar semantics: {error:?}"),
                )
            })?;
            return Ok(Some(term));
        }
    }
}
