// Resolves runtime array and view index segments into fixed indices and validates case guards across an operation's structural projections.

use terminal_psi::{
    Operation, StructuralAccess, StructuralArgument, StructuralPathSegment, StructuralTypeShape,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::custody::resolve_structural_path_type;
use crate::engine::execution::TerminalExecution;

impl TerminalExecution<'_> {
    pub(crate) fn select_operation_projections<'op>(
        &mut self,
        operation: &'op Operation,
    ) -> Result<std::borrow::Cow<'op, Operation>, TerminalInterpretError> {
        use std::borrow::Cow;
        use terminal_psi::OperationKind;
        // Fast path: operations with no structural path operands can never
        // contain runtime indices or case projections, so skip allocating
        // the `structural_projections()` vector.
        match &operation.kind {
            OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::Call { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => return Ok(Cow::Borrowed(operation)),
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
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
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
            | OperationKind::EstablishRecord { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::AtomicAccess { .. } => {}
        }
        let mut needs_projection = false;
        operation.kind.visit_storage_uses_with_arguments(
            |_| true,
            |storage, _| {
                if needs_projection {
                    return;
                }
                let path = match storage {
                    terminal_psi::StructuralStorageUse::Projection(projection) => projection.path,
                    terminal_psi::StructuralStorageUse::Element { descriptor, .. } => {
                        descriptor.path
                    }
                    terminal_psi::StructuralStorageUse::Place(_)
                    | terminal_psi::StructuralStorageUse::Canonical { .. }
                    | terminal_psi::StructuralStorageUse::ObservedField { .. }
                    | terminal_psi::StructuralStorageUse::Type(_) => return,
                };
                for segment in path {
                    match segment {
                        StructuralPathSegment::FixedIndex(_)
                            if self.core_residents.has_elements() =>
                        {
                            needs_projection = true;
                            return;
                        }
                        StructuralPathSegment::RuntimeIndex { .. }
                        | StructuralPathSegment::Case(_) => {
                            needs_projection = true;
                            return;
                        }
                        StructuralPathSegment::AllElements
                        | StructuralPathSegment::Field(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RepresentationView { .. }
                        | StructuralPathSegment::Referent => {}
                    }
                }
            },
        );
        if !needs_projection {
            return Ok(Cow::Borrowed(operation));
        }
        let projections = operation.kind.structural_projections();
        let count = projections.len();
        let mut selected = None;
        // Only a runtime index needs writable paths. Borrow those paths from
        // one copy and keep the declared paths for nested index type lookup.
        let mut paths = std::cell::LazyCell::new(|| {
            let paths = selected
                .insert(operation.clone())
                .kind
                .structural_projection_paths_mut();
            (paths.len() == count).then_some(paths)
        });
        // Defer case-guard errors until every runtime index across all operands
        // has been bounds-checked so index errors always take precedence.
        let mut cases = Ok(());
        for (operand, projection) in projections.into_iter().enumerate() {
            let mut indexed_root = None;
            for (position, segment) in projection.path.iter().enumerate() {
                match segment {
                    StructuralPathSegment::RuntimeIndex { index, .. } => {
                        let root_type = match indexed_root {
                            Some(ty) => ty,
                            None => {
                                *indexed_root.insert(self.live_structural_type(projection.root)?)
                            }
                        };
                        let path = &mut paths.as_mut().ok_or_else(malformed)?[operand];
                        let element = self.select_runtime_index(
                            projection.root,
                            root_type,
                            *index,
                            &projection.path[..position],
                            &path[..position],
                        )?;
                        path[position] = StructuralPathSegment::FixedIndex(element);
                    }
                    StructuralPathSegment::FixedIndex(element) => {
                        let prefix = if indexed_root.is_some() {
                            &paths.as_ref().ok_or_else(malformed)?[operand][..position]
                        } else {
                            &projection.path[..position]
                        };
                        self.prepare_fixed_view_index(projection.root, prefix, *element)?;
                    }
                    StructuralPathSegment::Case(case) => {
                        // Preserve index-error precedence across all operands.
                        cases = cases.and_then(|()| {
                            let prefix = if indexed_root.is_some() {
                                &paths.as_ref().ok_or_else(malformed)?[operand][..position]
                            } else {
                                &projection.path[..position]
                            };
                            self.validate_operation_case(projection.root, prefix, *case)
                        });
                    }
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent => {}
                }
            }
        }
        cases?;
        drop(paths);
        Ok(match selected {
            Some(selected) => Cow::Owned(selected),
            None => Cow::Borrowed(operation),
        })
    }

    // Prepare the borrowed row before an operation can resolve a field,
    // nested index, case guard or reference through it. Plain arrays and
    // byte-backed views keep their usual projection paths.
    fn prepare_fixed_view_index(
        &mut self,
        root: semantic_vocabulary::PlaceId,
        prefix: &[StructuralPathSegment],
        index: u64,
    ) -> Result<(), TerminalInterpretError> {
        if !self.core_residents.has_elements() {
            return Ok(());
        }
        let view = if prefix.is_empty() {
            let Some(view) = self.element_view_values.get(&root) else {
                return Ok(());
            };
            view
        } else {
            let value_type = resolve_structural_path_type(
                &self.structural_types(),
                self.live_structural_type(root)?,
                prefix,
            )?;
            if !matches!(
                self.structural_declaration(value_type)?.shape,
                StructuralTypeShape::ElementView { .. }
            ) {
                return Ok(());
            }
            let resolved =
                self.resolve_live_projection(root, prefix, StructuralAccess::SharedBorrow)?;
            self.element_view_at_resolved_home(&resolved)?
        };
        if let Some((sequence, position)) =
            view.pending_resident(usize::try_from(index).map_err(|_| malformed())?)
        {
            self.materialize_resident_element(sequence, position)?;
        }
        Ok(())
    }

    pub(crate) fn needs_index_selection(&self, path: &[StructuralPathSegment]) -> bool {
        path.iter().any(|segment| {
            segment.runtime_index().is_some()
                || (self.core_residents.has_elements()
                    && matches!(segment, StructuralPathSegment::FixedIndex(_)))
        })
    }

    pub(crate) fn select_runtime_projection(
        &mut self,
        root: semantic_vocabulary::PlaceId,
        root_type: semantic_vocabulary::StructuralTypeId,
        declared_path: &[StructuralPathSegment],
        path: &mut [StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        for position in 0..path.len() {
            let Some((index, _)) = path[position].runtime_index() else {
                if let StructuralPathSegment::FixedIndex(element) = path[position] {
                    self.prepare_fixed_view_index(root, &path[..position], element)?;
                }
                continue;
            };
            let element = self.select_runtime_index(
                root,
                root_type,
                index,
                &declared_path[..position],
                &path[..position],
            )?;
            path[position] = StructuralPathSegment::FixedIndex(element);
        }
        Ok(())
    }

    fn select_runtime_index(
        &mut self,
        root: semantic_vocabulary::PlaceId,
        root_type: semantic_vocabulary::StructuralTypeId,
        index: semantic_vocabulary::ValueId,
        declared_prefix: &[StructuralPathSegment],
        selected_prefix: &[StructuralPathSegment],
    ) -> Result<u64, TerminalInterpretError> {
        let TerminalScalarValue::Integer { value, .. } = self.scalar_value(index)? else {
            return Err(malformed());
        };
        let array =
            resolve_structural_path_type(&self.structural_types(), root_type, declared_prefix)?;
        let mut element_view = None;
        let length = match self.structural_declaration(array)?.shape {
            StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } => length,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
                capacity,
                ..
            }) => capacity,
            StructuralTypeShape::ElementView { .. } => {
                let source = StructuralArgument {
                    place: root,
                    path: (selected_prefix.to_vec()).into(),
                    access: StructuralAccess::SharedBorrow,
                };
                let selected = self.resolve_live_projection(root, &source.path, source.access)?;
                let view = self.element_view_argument(&source, &selected)?;
                element_view = Some(view);
                u64::try_from(view.len()).map_err(|_| malformed())?
            }
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
            ) => {
                let source = StructuralArgument {
                    place: root,
                    path: (selected_prefix.to_vec()).into(),
                    access: StructuralAccess::SharedBorrow,
                };
                let selected = self.resolve_live_projection(root, &source.path, source.access)?;
                let binding = self.byte_descriptor_binding(&source, &selected)?;
                self.byte_descriptor_length(&binding, &selected)?
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        };
        let selected =
            terminal_semantics::runtime_index_selects(value, length).ok_or(malformed())?;
        if let Some(view) = element_view
            && let Some((sequence, position)) = view.pending_resident(selected as usize)
        {
            self.materialize_resident_element(sequence, position)?;
        }
        Ok(selected)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
    use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, PlaceId,
        StructuralCaseId, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        ArrayExtent, OperationKind, OperationResult, StructuralCaseDeclaration,
        StructuralMultiplicity, StructuralTypeDeclaration,
    };

    #[test]
    fn indexed_case_guards_follow_the_selected_element() {
        let array = StructuralTypeId::new(1).unwrap();
        let element = StructuralTypeId::new(2).unwrap();
        let case = |id| StructuralCaseId::new(id).unwrap();
        let mut program = crate::engine::calls::frames::tests::empty_program();
        let types = &mut std::sync::Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types;
        for (id, shape) in [
            (
                array,
                StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Literal(2),
                },
            ),
            (
                element,
                StructuralTypeShape::Sum {
                    cases: [1, 2]
                        .map(|id| StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            identity: Default::default(),
                            id: case(id),
                            fields: vec![],
                        })
                        .to_vec(),
                },
            ),
        ] {
            types.push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
                requires: vec![],
            });
        }
        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
                .unwrap();
        let place = PlaceId::new(1).unwrap();
        let root = TerminalStructuralValue::minted(42, array, vec![]);
        for index in 0..2 {
            execution
                .structural_cases
                .insert(
                    StructuralRuntimePlace {
                        opaque_identity: root.opaque_identity,
                        path: vec![StructuralPathSegment::FixedIndex(index)],
                    },
                    StructuralCaseContents {
                        structural_type: element,
                        case: case(index + 1),
                    },
                )
                .unwrap();
        }
        execution.structural_values.insert(place, root).unwrap();
        let index = ValueId::new(1).unwrap();
        let operation = |segment| {
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::EstablishStructuralArray {
                    elements: vec![
                        StructuralArgument::whole(place, StructuralAccess::SharedBorrow),
                        StructuralArgument {
                            place,
                            access: StructuralAccess::SharedBorrow,
                            path: vec![segment, StructuralPathSegment::Case(case(2))].into(),
                        },
                    ],
                },
            )
        };
        let fixed = operation(StructuralPathSegment::FixedIndex(1));
        assert!(matches!(
            execution.select_operation_projections(&fixed).unwrap(),
            std::borrow::Cow::Borrowed(_)
        ));
        let indexed = operation(StructuralPathSegment::RuntimeIndex {
            index,
            obligation: ObligationId::new(1).unwrap(),
        });
        for (value, accepted) in [(1, true), (0, false), (2, false)] {
            execution
                .values
                .insert(
                    index,
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        value: IntegerValue::Unsigned(value),
                    },
                )
                .unwrap();
            let result = execution.select_operation_projections(&indexed);
            if accepted {
                assert_eq!(result.unwrap().as_ref(), &fixed);
            } else {
                assert!(result.is_err());
            }
        }
    }
}
