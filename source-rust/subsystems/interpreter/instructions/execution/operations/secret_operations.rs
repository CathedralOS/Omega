// Dynamic secrecy enforcement and data-oblivious execution for `ScalarSelect`,
// `ScalarClassify`, `ScalarDeclassify`, and `ReclassifyStorage`.
//
// `validate_operation_secrecy` runs before every general-path operation and
// fails closed whenever runtime `ScalarSecrecy` in `self.values` disagrees with
// an operation's declared result secrecy or attempts a secret-dependent branch,
// index, shift count, address, division/remainder, trap, or storage recast.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use semantic_vocabulary::{
    IntegerSign, IntegerType, PlaceId, ScalarSecrecy, ScalarType, StructuralFieldId,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalMachineResult,
};

impl TerminalExecution<'_> {
    fn require_public_value(&self, value: ValueId) -> Result<(), TerminalInterpretError> {
        if self.values.is_secret(value) {
            return Err(malformed());
        }
        Ok(())
    }

    fn require_public_path(
        &self,
        path: &[StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        for segment in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = segment
                && self.values.is_secret(*index)
            {
                return Err(malformed());
            }
        }
        Ok(())
    }

    fn declared_primitive_secrecy(&self, type_id: StructuralTypeId) -> ScalarSecrecy {
        self.program
            .catalogs
            .types
            .scalar_qualifications
            .primitives
            .iter()
            .find(|row| row.structural_type == type_id)
            .map_or(ScalarSecrecy::Public, |row| row.value_type.secrecy)
    }

    fn declared_field_secrecy(&self, field_id: StructuralFieldId) -> ScalarSecrecy {
        self.program
            .catalogs
            .types
            .scalar_qualifications
            .fields
            .iter()
            .find(|row| row.field == field_id)
            .map_or(ScalarSecrecy::Public, |row| row.value_type.secrecy)
    }

    fn path_leaf_secrecy(
        &self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<ScalarSecrecy> {
        let types = self.structural_types();
        let mut current = root_type;
        let mut last_field: Option<StructuralFieldId> = None;
        for segment in path {
            match segment {
                StructuralPathSegment::Referent => {
                    let decl = types.get(&current)?;
                    let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                        return None;
                    };
                    current = referent;
                    last_field = None;
                }
                StructuralPathSegment::Field(field_identity) => {
                    let decl = types.get(&current)?;
                    let field = find_field_by_identity(decl, *field_identity)?;
                    if let Some(nested) = field.field_type.as_structural() {
                        current = nested;
                        last_field = None;
                    } else {
                        last_field = Some(field.id);
                    }
                }
                StructuralPathSegment::Case(_) => {}
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::AllElements => {
                    let decl = types.get(&current)?;
                    let element = match decl.shape {
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => element,
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => return None,
                    };
                    current = element;
                    last_field = None;
                }
                StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. } => {
                    return None;
                }
            }
        }
        if let Some(field_id) = last_field {
            return Some(self.declared_field_secrecy(field_id));
        }
        let decl = types.get(&current)?;
        if matches!(decl.shape, StructuralTypeShape::PrimitiveScalar(_)) {
            Some(self.declared_primitive_secrecy(current))
        } else {
            None
        }
    }

    fn resolved_structural_type(
        &self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralTypeId> {
        let types = self.structural_types();
        let mut current = root_type;
        for segment in path {
            match segment {
                StructuralPathSegment::Referent => {
                    let StructuralTypeShape::Reference { referent, .. } =
                        types.get(&current)?.shape
                    else {
                        return None;
                    };
                    current = referent;
                }
                StructuralPathSegment::Field(field_identity) => {
                    let decl = types.get(&current)?;
                    let field = find_field_by_identity(decl, *field_identity)?;
                    current = field.field_type.as_structural()?;
                }
                StructuralPathSegment::Case(_) => {}
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::AllElements => {
                    current = match types.get(&current)?.shape {
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => element,
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => return None,
                    };
                }
                StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. } => return None,
            }
        }
        Some(current)
    }

    fn valid_public_to_secret_element_pair(
        &self,
        src_elem: StructuralTypeId,
        dst_elem: StructuralTypeId,
    ) -> bool {
        let types = self.structural_types();
        let (Some(src), Some(dst)) = (types.get(&src_elem), types.get(&dst_elem)) else {
            return false;
        };
        let (
            StructuralTypeShape::PrimitiveScalar(src_scalar),
            StructuralTypeShape::PrimitiveScalar(dst_scalar),
        ) = (&src.shape, &dst.shape)
        else {
            return false;
        };
        if src_scalar != dst_scalar {
            return false;
        }
        if !self.declared_primitive_secrecy(src_elem).is_public()
            || !self.declared_primitive_secrecy(dst_elem).is_secret()
        {
            return false;
        }
        let module = &self.program.catalogs;
        terminal_semantics::scalar_qualifications::primitive_qualifications(module, src_elem)
            == terminal_semantics::scalar_qualifications::primitive_qualifications(module, dst_elem)
    }

    pub(crate) fn validate_operation_secrecy(
        &self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        let result_secrecy = operation
            .result
            .scalar()
            .map_or(ScalarSecrecy::Public, |decl| decl.secrecy);

        match &operation.kind {
            OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::CpuSupports { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::AtomicFence { .. } => {
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::ScalarClassify { value } => {
                let result = operation.result.scalar().ok_or_else(malformed)?;
                if !result.secrecy.is_secret() {
                    return Err(malformed());
                }
                let _ = self.scalar_value_ref(*value)?;
            }

            OperationKind::ScalarDeclassify { value, service } => {
                let Some(service_id) = service else {
                    return Err(malformed());
                };
                if !self
                    .program
                    .catalogs
                    .is_core_declassification_service(*service_id)
                {
                    return Err(malformed());
                }
                let result = operation.result.scalar().ok_or_else(malformed)?;
                if !result.secrecy.is_public() || !self.values.is_secret(*value) {
                    return Err(malformed());
                }
            }

            OperationKind::ScalarSelect {
                condition,
                when_true,
                when_false,
            } => {
                let result = operation.result.scalar().ok_or_else(malformed)?;
                let expected = self
                    .values
                    .secrecy(*condition)
                    .join(self.values.secrecy(*when_true))
                    .join(self.values.secrecy(*when_false));
                if result.secrecy != expected {
                    return Err(malformed());
                }
            }

            OperationKind::ReclassifyStorage { source } => {
                self.require_public_path(&source.path)?;
                if operation.result.structural().is_none() {
                    return Err(malformed());
                }
            }

            OperationKind::BooleanNot { operand }
            | OperationKind::IntegerBitwiseNot { operand }
            | OperationKind::IntegerWiden { operand }
            | OperationKind::IntegerExactCast { operand, .. } => {
                if result_secrecy != self.values.secrecy(*operand) {
                    return Err(malformed());
                }
            }

            OperationKind::BooleanEqual { left, right }
            | OperationKind::IntegerEqual { left, right }
            | OperationKind::IntegerLessThan { left, right }
            | OperationKind::IntegerLessOrEqual { left, right }
            | OperationKind::IntegerBitwiseAnd { left, right }
            | OperationKind::IntegerBitwiseOr { left, right }
            | OperationKind::IntegerBitwiseXor { left, right }
            | OperationKind::WrappingIntegerAdd { left, right }
            | OperationKind::WrappingIntegerSubtract { left, right }
            | OperationKind::WrappingIntegerMultiply { left, right }
            | OperationKind::ExactIntegerAdd { left, right, .. }
            | OperationKind::ExactIntegerSubtract { left, right, .. }
            | OperationKind::ExactIntegerMultiply { left, right, .. } => {
                let expected = self.values.secrecy(*left).join(self.values.secrecy(*right));
                if result_secrecy != expected {
                    return Err(malformed());
                }
            }

            OperationKind::WrappingIntegerShiftLeft { value, count }
            | OperationKind::WrappingIntegerShiftRight { value, count }
            | OperationKind::ExactIntegerShiftLeft { value, count, .. }
            | OperationKind::ExactIntegerShiftRight { value, count, .. } => {
                self.require_public_value(*count)?;
                if result_secrecy != self.values.secrecy(*value) {
                    return Err(malformed());
                }
            }

            OperationKind::ExactIntegerDivide { left, right, .. }
            | OperationKind::ExactIntegerRemainder { left, right, .. }
            | OperationKind::WrappingIntegerDivide { left, right, .. }
            | OperationKind::WrappingIntegerRemainder { left, right, .. }
            | OperationKind::SaturatingIntegerDivide { left, right, .. }
            | OperationKind::SaturatingIntegerRemainder { left, right, .. }
            | OperationKind::SaturatingIntegerAdd { left, right }
            | OperationKind::SaturatingIntegerSubtract { left, right }
            | OperationKind::SaturatingIntegerMultiply { left, right }
            | OperationKind::IeeeFloatCompare { left, right, .. } => {
                self.require_public_value(*left)?;
                self.require_public_value(*right)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::TrappingInteger { operation: trap } => {
                match trap {
                    terminal_psi::TrappingIntegerOperation::Add { left, right }
                    | terminal_psi::TrappingIntegerOperation::Subtract { left, right }
                    | terminal_psi::TrappingIntegerOperation::Multiply { left, right }
                    | terminal_psi::TrappingIntegerOperation::Divide { left, right }
                    | terminal_psi::TrappingIntegerOperation::Remainder { left, right } => {
                        self.require_public_value(*left)?;
                        self.require_public_value(*right)?;
                    }
                    terminal_psi::TrappingIntegerOperation::ShiftLeft { value, count }
                    | terminal_psi::TrappingIntegerOperation::ShiftRight { value, count } => {
                        self.require_public_value(*value)?;
                        self.require_public_value(*count)?;
                    }
                    terminal_psi::TrappingIntegerOperation::Convert { operand } => {
                        self.require_public_value(*operand)?;
                    }
                }
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::IntegerBitOp { operand, .. }
            | OperationKind::ScalarRepresentationView { operand, .. } => {
                self.require_public_value(*operand)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                left,
                right,
                addend,
            } => {
                self.require_public_value(*left)?;
                self.require_public_value(*right)?;
                self.require_public_value(*addend)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::FloatResultPolicy { policy } => {
                let raw = match policy {
                    terminal_psi::FloatResultPolicy::Trapping { raw_result }
                    | terminal_psi::FloatResultPolicy::Saturating { raw_result, .. } => *raw_result,
                };
                self.require_public_value(raw)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::EstablishPrimitiveLocal { value, .. } => {
                let result = operation.result.structural().ok_or_else(malformed)?;
                let expected = self.declared_primitive_secrecy(result.structural_type);
                if self.values.secrecy(*value) != expected {
                    return Err(malformed());
                }
            }

            OperationKind::PrimitiveScalarRead { source, path } => {
                self.require_public_path(path)?;
                if let Ok(root_ty) = self.live_structural_type(*source)
                    && let Some(expected) = self.path_leaf_secrecy(root_ty, path)
                    && result_secrecy != expected
                {
                    return Err(malformed());
                }
            }

            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                value,
                path,
                ..
            } => {
                self.require_public_path(path)?;
                if let Ok(root_ty) = self.live_structural_type(*destination)
                    && let Some(expected) = self.path_leaf_secrecy(root_ty, path)
                    && self.values.secrecy(*value) != expected
                {
                    return Err(malformed());
                }
            }

            OperationKind::ScalarStructuralField { source, field, .. } => {
                let expected = self.declared_field_secrecy(*field);
                if result_secrecy != expected {
                    return Err(malformed());
                }
                let _ = source;
            }

            OperationKind::StructuralScalarFieldStore {
                value, field, path, ..
            } => {
                self.require_public_path(path)?;
                let expected = self.declared_field_secrecy(*field);
                if self.values.secrecy(*value) != expected {
                    return Err(malformed());
                }
            }

            OperationKind::EstablishScalarArray { elements } => {
                let result = operation.result.structural().ok_or_else(malformed)?;
                let expected = match self.structural_types().get(&result.structural_type) {
                    Some(StructuralTypeDeclaration {
                        shape: StructuralTypeShape::FixedArray { element, .. },
                        ..
                    }) => self.declared_primitive_secrecy(*element),
                    _ => ScalarSecrecy::Public,
                };
                for &elem in elements {
                    if self.values.secrecy(elem) != expected {
                        return Err(malformed());
                    }
                }
            }

            OperationKind::EstablishRecord { fields, .. } => {
                for field in fields {
                    match &field.value {
                        terminal_psi::RecordFieldValue::Scalar {
                            value: value_id, ..
                        } => {
                            let expected = self.declared_field_secrecy(field.field);
                            if self.values.secrecy(*value_id) != expected {
                                return Err(malformed());
                            }
                        }
                        terminal_psi::RecordFieldValue::Structural(arg) => {
                            self.require_public_path(&arg.path)?;
                        }
                        terminal_psi::RecordFieldValue::Uninitialized
                        | terminal_psi::RecordFieldValue::PendingScalar { .. } => {}
                    }
                }
            }

            OperationKind::EstablishScalarCase { .. } => {}

            OperationKind::ElementViewRead {
                source,
                index,
                length,
                path,
                ..
            } => {
                self.require_public_path(&source.path)?;
                self.require_public_path(path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*length)?;
                if let Ok(root_ty) = self.live_structural_type(source.place)
                    && let Some(view_ty) = self.resolved_structural_type(root_ty, &source.path)
                    && let Some(StructuralTypeDeclaration {
                        shape: StructuralTypeShape::ElementView { element, .. },
                        ..
                    }) = self.structural_types().get(&view_ty)
                    && let Some(expected) = self.path_leaf_secrecy(*element, path)
                    && result_secrecy != expected
                {
                    return Err(malformed());
                }
            }

            OperationKind::ElementViewWrite {
                destination,
                index,
                length,
                value,
                ..
            } => {
                self.require_public_path(&destination.path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*length)?;
                if let Ok(root_ty) = self.live_structural_type(destination.place)
                    && let Some(view_ty) = self.resolved_structural_type(root_ty, &destination.path)
                    && let Some(StructuralTypeDeclaration {
                        shape: StructuralTypeShape::ElementView { element, .. },
                        ..
                    }) = self.structural_types().get(&view_ty)
                    && self.values.secrecy(*value) != self.declared_primitive_secrecy(*element)
                {
                    return Err(malformed());
                }
            }

            OperationKind::ElementViewSubslice {
                source,
                start,
                end,
                length,
                ..
            } => {
                self.require_public_path(&source.path)?;
                self.require_public_value(*start)?;
                self.require_public_value(*end)?;
                self.require_public_value(*length)?;
            }

            OperationKind::ElementViewFixedArray { source, length, .. } => {
                self.require_public_path(&source.path)?;
                self.require_public_value(*length)?;
            }

            OperationKind::ElementViewLength { source } => {
                self.require_public_path(&source.path)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::EstablishElementView { source, region, .. }
            | OperationKind::EstablishMutableElementView { source, region, .. } => {
                self.require_public_path(&source.path)?;
                match region {
                    terminal_psi::ElementViewRegion::WholeCollection => {}
                    terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length, ..
                    } => {
                        self.require_public_value(*source_length)?;
                    }
                    terminal_psi::ElementViewRegion::RepresentationBytes { start, end, .. } => {
                        self.require_public_value(*start)?;
                        self.require_public_value(*end)?;
                    }
                }
            }

            OperationKind::ByteSequenceRead {
                source,
                index,
                length,
                ..
            } => {
                self.require_public_path(&source.path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*length)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                length,
                ..
            } => {
                self.require_public_path(&destination.path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*value)?;
                self.require_public_value(*length)?;
            }

            OperationKind::ByteSequenceSubslice {
                source,
                start,
                end,
                length,
                ..
            } => {
                self.require_public_path(&source.path)?;
                self.require_public_value(*start)?;
                self.require_public_value(*end)?;
                self.require_public_value(*length)?;
            }

            OperationKind::ByteSequenceLength { source }
            | OperationKind::StorageAddress { source }
            | OperationKind::StorageAlignment { source }
            | OperationKind::UpgradeMutability { source } => {
                self.require_public_path(&source.path)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. } => {
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::BorrowAt {
                address,
                element_count,
            } => {
                self.require_public_value(*address)?;
                if let Some(count) = element_count {
                    self.require_public_value(*count)?;
                }
            }

            OperationKind::Call {
                callee, arguments, ..
            }
            | OperationKind::CallUnit {
                callee, arguments, ..
            }
            | OperationKind::CallStructuralScalar {
                callee, arguments, ..
            }
            | OperationKind::CallStructuralWithScalarArguments {
                callee, arguments, ..
            } => {
                let target = self.program.verified_machine(*callee)?;
                if target.contract.parameters.len() != arguments.len() {
                    return Err(malformed());
                }
                for (arg, param) in arguments.iter().zip(&target.contract.parameters) {
                    if self.values.secrecy(*arg) != param.secrecy {
                        return Err(malformed());
                    }
                }
                if let (Some(res), TerminalMachineResult::Scalar(expected)) =
                    (operation.result.scalar(), &target.result)
                    && res.secrecy != expected.secrecy
                {
                    return Err(malformed());
                }
            }

            OperationKind::CallStructural {
                structural_arguments,
                ..
            } => {
                for arg in structural_arguments {
                    self.require_public_path(&arg.path)?;
                }
            }

            OperationKind::CallMachine {
                callee,
                arguments,
                structural_arguments,
                ..
            } => {
                self.require_public_value(*callee)?;
                for arg in structural_arguments {
                    self.require_public_path(&arg.path)?;
                }
                let _ = arguments;
            }

            OperationKind::BoundaryCall { arguments, .. } => {
                for &arg in arguments {
                    self.require_public_value(arg)?;
                }
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::PortWrite { .. } => {}

            OperationKind::StructuralByteSequenceFieldByteStore {
                index,
                value,
                length,
                path,
                ..
            } => {
                self.require_public_path(path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*value)?;
                self.require_public_value(*length)?;
            }

            OperationKind::StructuralByteSequenceFieldRead {
                index,
                length,
                path,
                ..
            } => {
                self.require_public_path(path)?;
                self.require_public_value(*index)?;
                self.require_public_value(*length)?;
                if result_secrecy.is_secret() {
                    return Err(malformed());
                }
            }

            OperationKind::StructuralByteSequenceFieldLength { path, .. }
            | OperationKind::StructuralByteSequenceFieldStore { path, .. }
            | OperationKind::StructuralByteViewFieldStore { path, .. }
            | OperationKind::MoveStructuralField { path, .. }
            | OperationKind::StoreStructuralField { path, .. }
            | OperationKind::StructuralCaseMembership { path, .. }
            | OperationKind::StructuralLeafCopy { path, .. }
            | OperationKind::AtomicAccess { path, .. } => {
                self.require_public_path(path)?;
            }

            OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::MergeActivationClaim { .. } => {}

            OperationKind::EstablishReference { source, .. }
            | OperationKind::EstablishAccessReference { source, .. }
            | OperationKind::ReleaseActivationClaim { source, .. }
            | OperationKind::SplitActivationClaim { source, .. }
            | OperationKind::MoveStructuralValue { source }
            | OperationKind::TransformContent { source, .. }
            | OperationKind::GlobalDescriptorTable { source, .. }
            | OperationKind::FxState { source, .. }
            | OperationKind::PackedIntegerUnary { source, .. }
            | OperationKind::PackedFloatUnary { source, .. } => {
                self.require_public_path(&source.path)?;
            }

            OperationKind::DecomposeStructuralValue { subject } => {
                self.require_public_path(&subject.path)?;
            }

            OperationKind::EstablishStructuralArray { elements, .. } => {
                for elem in elements {
                    self.require_public_path(&elem.path)?;
                }
            }

            OperationKind::PackedIntegerBinary { left, right, .. }
            | OperationKind::PackedFloatBinary { left, right, .. } => {
                self.require_public_path(&left.path)?;
                self.require_public_path(&right.path)?;
            }

            OperationKind::PackedIntegerTernary { a, b, c, .. }
            | OperationKind::PackedFloatTernary { a, b, c, .. } => {
                self.require_public_path(&a.path)?;
                self.require_public_path(&b.path)?;
                self.require_public_path(&c.path)?;
            }

            OperationKind::ActivateTaskRegister { selector, .. }
            | OperationKind::ReloadSegmentDescriptors { selector, .. } => {
                self.require_public_value(*selector)?;
            }

            OperationKind::ReleaseReference { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::RegisterAccess { .. } => {}
        }
        Ok(())
    }

    pub(crate) fn execute_scalar_select(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ScalarSelect {
            condition,
            when_true,
            when_false,
        });
        let result = operation.result.scalar().ok_or_else(malformed)?;
        // Eagerly evaluate all three operands without short-circuiting.
        let cond_val = self.scalar_value(condition)?;
        let true_val = self.scalar_value(when_true)?;
        let false_val = self.scalar_value(when_false)?;
        let Some(cond) = cond_val.boolean_value() else {
            return Err(malformed());
        };
        if true_val.scalar_type() != result.scalar_type
            || false_val.scalar_type() != result.scalar_type
        {
            return Err(malformed());
        }
        let selected = if cond { true_val } else { false_val };
        self.store_scalar(operation, selected)
    }

    pub(crate) fn execute_scalar_classify(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ScalarClassify { value });
        let result = operation.result.scalar().ok_or_else(malformed)?;
        if !result.secrecy.is_secret() {
            return Err(malformed());
        }
        let scalar = self.scalar_value(value)?;
        if scalar.scalar_type() != result.scalar_type {
            return Err(malformed());
        }
        self.store_scalar(operation, scalar)
    }

    pub(crate) fn execute_scalar_declassify(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ScalarDeclassify { value, service });
        let Some(service_id) = service else {
            return Err(malformed());
        };
        if !self
            .program
            .catalogs
            .is_core_declassification_service(service_id)
        {
            return Err(malformed());
        }
        let result = operation.result.scalar().ok_or_else(malformed)?;
        if !result.secrecy.is_public() || !self.values.is_secret(value) {
            return Err(malformed());
        }
        let scalar = self.scalar_value(value)?;
        if scalar.scalar_type() != result.scalar_type {
            return Err(malformed());
        }
        // Only the result is marked Public; `value` remains Secret in `self.values`.
        self.store_scalar(operation, scalar)
    }

    pub(crate) fn execute_reclassify_storage(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::ReclassifyStorage { source } = &operation.kind else {
            return Err(malformed());
        };
        let result = operation.result.structural().ok_or_else(malformed)?;
        let src_root_ty = self.live_structural_type(source.place)?;
        let src_ty = self
            .resolved_structural_type(src_root_ty, &source.path)
            .ok_or_else(malformed)?;
        let (Some(src_decl), Some(dst_decl)) = (
            self.structural_types().get(&src_ty).cloned(),
            self.structural_types()
                .get(&result.structural_type)
                .cloned(),
        ) else {
            return Err(malformed());
        };

        match (&src_decl.shape, &dst_decl.shape) {
            (
                StructuralTypeShape::ElementView {
                    element: src_elem,
                    access: None | Some(StructuralAccess::SharedBorrow),
                },
                StructuralTypeShape::ElementView {
                    element: dst_elem,
                    access: None | Some(StructuralAccess::SharedBorrow),
                },
            ) => {
                if source.access != StructuralAccess::SharedBorrow
                    || !self.valid_public_to_secret_element_pair(*src_elem, *dst_elem)
                {
                    return Err(malformed());
                }
                self.reclassify_element_view_storage(source, result, *dst_elem)?;
                Ok(OperationFlow::Advance)
            }
            (
                StructuralTypeShape::ByteSequence(carrier),
                StructuralTypeShape::ElementView {
                    element: dst_elem,
                    access: None | Some(StructuralAccess::SharedBorrow),
                },
            ) if carrier.is_shared_readable_view() => {
                let u8_type = ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"),
                );
                let dst_elem_valid = self.structural_types().get(dst_elem).is_some_and(|decl| {
                    decl.shape == StructuralTypeShape::PrimitiveScalar(u8_type)
                }) && self.declared_primitive_secrecy(*dst_elem).is_secret()
                    && terminal_semantics::scalar_qualifications::primitive_qualifications(
                        &self.program.catalogs,
                        *dst_elem,
                    )
                    .is_empty();
                if source.access != StructuralAccess::SharedBorrow || !dst_elem_valid {
                    return Err(malformed());
                }
                self.reclassify_element_view_storage(source, result, *dst_elem)?;
                Ok(OperationFlow::Advance)
            }
            (
                StructuralTypeShape::FixedArray {
                    element: src_elem,
                    length: src_len,
                },
                StructuralTypeShape::FixedArray {
                    element: dst_elem,
                    length: dst_len,
                },
            ) => {
                if source.access != StructuralAccess::Owned
                    || src_len != dst_len
                    || !source.path.is_empty()
                    || !self.valid_public_to_secret_element_pair(*src_elem, *dst_elem)
                    || self.result_place_in_use(result.place)
                {
                    return Err(malformed());
                }
                self.reclassify_owned_fixed_array(source.place, result)?;
                Ok(OperationFlow::Advance)
            }
            _ => Err(malformed()),
        }
    }

    fn reclassify_owned_fixed_array(
        &mut self,
        source_place: PlaceId,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<(), TerminalInterpretError> {
        let mut value = self
            .structural_values
            .remove(&source_place)
            .ok_or_else(malformed)?;
        let retired = value.clone();
        value.structural_type = result.structural_type;
        value.qualifications = result.qualifications.to_vec();
        value.projected_qualifications = result.projected_qualifications.to_vec();
        self.record_retired_structural_home(source_place, retired, None);
        if let Some(array) = self.scalar_array_values.take_live(&source_place) {
            self.scalar_array_values
                .publish_packed(result.place, array)?;
        }
        if let Some(discard) = self.live_affine_discard_at(source_place).cloned() {
            self.live_affine_frontier.remove(&discard);
        }
        if result.multiplicity == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: result.place,
                    path: Vec::new(),
                    structural_type: result.structural_type,
                });
        }
        self.structural_values.insert(result.place, value)?;
        Ok(())
    }
}

fn find_field_by_identity(
    decl: &StructuralTypeDeclaration,
    field_identity: terminal_psi::TerminalIdentityIndex,
) -> Option<&terminal_psi::StructuralFieldDeclaration> {
    match &decl.shape {
        StructuralTypeShape::Record { fields, .. } => {
            fields.iter().find(|field| field.identity == field_identity)
        }
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .flat_map(|case| case.fields.iter())
            .find(|field| field.identity == field_identity),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
            .iter()
            .find(|field| field.identity == field_identity)
            .or_else(|| {
                cases
                    .iter()
                    .flat_map(|case| case.fields.iter())
                    .find(|field| field.identity == field_identity)
            }),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    };
    use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
    use crate::boundary::values::TerminalScalarValue;
    use crate::embedding::program::AdmittedTerminalProgram;
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{
        BlockId, BooleanWidth, EdgeId, IntegerValue, OperationId, ScalarQualificationSetId,
    };
    use std::sync::Arc;
    use terminal_psi::{Block, OperationResult, SuccessorEdge, Terminator, ValueDeclaration};
    use terminal_work::WorkMeter;

    struct RejectingHandler;
    impl TerminalEffectHandler for RejectingHandler {
        fn handle_effect(
            &mut self,
            _: &TerminalEffect,
            _: crate::TerminalEffectMemory<'_>,
        ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
            unreachable!("pure secrecy test program emits no effects")
        }
    }

    fn u32_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
    }

    fn bool_ty() -> ScalarType {
        ScalarType::BooleanBits(BooleanWidth::BYTE)
    }

    fn val(id: u64, scalar_type: ScalarType, secrecy: ScalarSecrecy) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type,
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy,
        }
    }

    #[test]
    fn secret_classify_arithmetic_and_eager_select_round_trip_and_execute() {
        let mut module = (**empty_program().catalogs).clone();
        let u32_scalar = ScalarType::Integer(u32_ty());

        let v1_pub_40 = val(1, u32_scalar, ScalarSecrecy::Public);
        let v2_sec_40 = val(2, u32_scalar, ScalarSecrecy::Secret);
        let v3_pub_2 = val(3, u32_scalar, ScalarSecrecy::Public);
        let v4_sec_42 = val(4, u32_scalar, ScalarSecrecy::Secret);
        let v5_pub_42 = val(5, u32_scalar, ScalarSecrecy::Public);
        let v6_sec_eq = val(6, bool_ty(), ScalarSecrecy::Secret);
        let v7_pub_100 = val(7, u32_scalar, ScalarSecrecy::Public);
        let v8_pub_200 = val(8, u32_scalar, ScalarSecrecy::Public);
        let v9_sec_sel = val(9, u32_scalar, ScalarSecrecy::Secret);
        let v10_sec_sum = val(10, u32_scalar, ScalarSecrecy::Secret);

        module.machines[0].result = TerminalMachineResult::Scalar(v10_sec_sum);
        module.machines[0].blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(v1_pub_40),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(40),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(v2_sec_40),
                OperationKind::ScalarClassify {
                    value: v1_pub_40.id,
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(v3_pub_2),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(2),
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                OperationResult::Scalar(v4_sec_42),
                OperationKind::WrappingIntegerAdd {
                    left: v2_sec_40.id,
                    right: v3_pub_2.id,
                },
            ),
            Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Scalar(v5_pub_42),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(42),
                },
            ),
            Operation::unsuspended(
                OperationId::new(6).unwrap(),
                OperationResult::Scalar(v6_sec_eq),
                OperationKind::IntegerEqual {
                    left: v4_sec_42.id,
                    right: v5_pub_42.id,
                },
            ),
            Operation::unsuspended(
                OperationId::new(7).unwrap(),
                OperationResult::Scalar(v7_pub_100),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(100),
                },
            ),
            Operation::unsuspended(
                OperationId::new(8).unwrap(),
                OperationResult::Scalar(v8_pub_200),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(200),
                },
            ),
            Operation::unsuspended(
                OperationId::new(9).unwrap(),
                OperationResult::Scalar(v9_sec_sel),
                OperationKind::ScalarSelect {
                    condition: v6_sec_eq.id,
                    when_true: v7_pub_100.id,
                    when_false: v8_pub_200.id,
                },
            ),
            Operation::unsuspended(
                OperationId::new(10).unwrap(),
                OperationResult::Scalar(v10_sec_sum),
                OperationKind::WrappingIntegerAdd {
                    left: v9_sec_sel.id,
                    right: v7_pub_100.id,
                },
            ),
        ]
        .into();
        module.machines[0].blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: v10_sec_sum.id,
            cleanup_actions: Vec::new().into(),
        };

        // Wire Format 340 canonical round-trip check.
        let encoded = terminal_codec::encode_module(&module).unwrap();
        let decoded = terminal_codec::decode_module(&encoded).unwrap();
        assert_eq!(decoded, module);

        let result = run_fixture(decoded).unwrap();
        assert_eq!(
            result,
            TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: u32_ty(),
                value: IntegerValue::Unsigned(200),
            })
        );
    }

    fn run_fixture(
        module: terminal_psi::TerminalModule,
    ) -> Result<TerminalExecutionResult, TerminalInterpretError> {
        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
            None,
            None,
        ));
        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)?;
        let mut meter = WorkMeter::with_budget(1_000);
        let mut handler = RejectingHandler;
        match execution.resume(&mut meter, &mut handler)? {
            TerminalExecutionStatus::Complete(result) => Ok(result),
            other @ TerminalExecutionStatus::SponsorExhausted(_)
            | other @ TerminalExecutionStatus::AwaitingEffect(_)
            | other @ TerminalExecutionStatus::HostComputationPending(_)
            | other @ TerminalExecutionStatus::Crashed(_)
            | other @ TerminalExecutionStatus::ExternalCompletion(_) => {
                panic!("expected Complete, got {other:?}")
            }
        }
    }

    #[test]
    fn secret_conditional_branch_fails_closed() {
        let mut module = (**empty_program().catalogs).clone();
        let v1_pub = val(1, bool_ty(), ScalarSecrecy::Public);
        let v2_sec = val(2, bool_ty(), ScalarSecrecy::Secret);
        let b2 = BlockId::new(2).unwrap();
        module.machines[0].blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(v1_pub),
                OperationKind::BooleanConstant { value: true },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(v2_sec),
                OperationKind::ScalarClassify { value: v1_pub.id },
            ),
        ]
        .into();
        module.machines[0].blocks[0].terminator = Terminator::Conditional {
            condition: v2_sec.id,
            when_true: SuccessorEdge {
                edge: EdgeId::new(1).unwrap(),
                target: b2,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
            when_false: SuccessorEdge {
                edge: EdgeId::new(2).unwrap(),
                target: b2,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
        };
        module.machines[0].blocks.push(Block {
            id: b2,
            parameters: Vec::new().into(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Vec::new().into(),
            operations: Vec::new().into(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(3).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        });
        assert!(run_fixture(module).is_err());
    }

    #[test]
    fn secret_shift_count_division_and_tampered_metadata_fail_closed() {
        let u32_scalar = ScalarType::Integer(u32_ty());
        let v1_pub = val(1, u32_scalar, ScalarSecrecy::Public);
        let v2_sec = val(2, u32_scalar, ScalarSecrecy::Secret);
        let v3_sec = val(3, u32_scalar, ScalarSecrecy::Secret);
        let v3_pub = val(3, u32_scalar, ScalarSecrecy::Public);

        // 1. Secret shift count must fail closed.
        let mut shift_mod = (**empty_program().catalogs).clone();
        shift_mod.machines[0].result = TerminalMachineResult::Scalar(v3_pub);
        shift_mod.machines[0].blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(v1_pub),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(1),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(v2_sec),
                OperationKind::ScalarClassify { value: v1_pub.id },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(v3_pub),
                OperationKind::WrappingIntegerShiftLeft {
                    value: v1_pub.id,
                    count: v2_sec.id,
                },
            ),
        ]
        .into();
        shift_mod.machines[0].blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: v3_pub.id,
            cleanup_actions: Vec::new().into(),
        };
        assert!(run_fixture(shift_mod).is_err());

        // 2. Secret division must fail closed.
        let mut div_mod = (**empty_program().catalogs).clone();
        div_mod.machines[0].result = TerminalMachineResult::Scalar(v3_sec);
        div_mod.machines[0].blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(v1_pub),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(10),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(v2_sec),
                OperationKind::ScalarClassify { value: v1_pub.id },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(v3_sec),
                OperationKind::WrappingIntegerDivide {
                    left: v2_sec.id,
                    right: v1_pub.id,
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                },
            ),
        ]
        .into();
        div_mod.machines[0].blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: v3_sec.id,
            cleanup_actions: Vec::new().into(),
        };
        assert!(run_fixture(div_mod).is_err());

        // 3. Declassify without Core service must fail closed.
        let mut declass_mod = (**empty_program().catalogs).clone();
        declass_mod.machines[0].result = TerminalMachineResult::Scalar(v3_pub);
        declass_mod.machines[0].blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(v1_pub),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(7),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(v2_sec),
                OperationKind::ScalarClassify { value: v1_pub.id },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(v3_pub),
                OperationKind::ScalarDeclassify {
                    value: v2_sec.id,
                    service: None,
                },
            ),
        ]
        .into();
        declass_mod.machines[0].blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: v3_pub.id,
            cleanup_actions: Vec::new().into(),
        };
        assert!(run_fixture(declass_mod).is_err());
    }
}
