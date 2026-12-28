// Binds host-supplied scalar and boolean record fields at entry, applies
// zero-initialized scalar overrides, and checks required scalar-field evidence.

use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
use terminal_psi::{OperationKind, StructuralPathSegment, StructuralTypeDeclaration};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::StructuralScalarRuntimeField;
use crate::boundary::values::{
    TerminalScalarValue, TerminalStructuralBooleanFieldValue, TerminalStructuralValue,
};
use crate::engine::custody::direct_scalar_field_type;
use crate::engine::custody::resolve_structural_path_type;
use terminal_psi::TerminalMachine;

pub(crate) mod entry {
    use crate::boundary::errors::malformed;
    use crate::boundary::structural_inputs::scalar_fields::{
        StructuralScalarRuntimeField, StructuralTypeDeclaration, StructuralTypeId,
        TerminalInterpretError, TerminalMachine, TerminalStructuralValue,
    };
    use crate::boundary::values::StructuralRuntimePlace;
    use terminal_psi::StructuralPathSegment;
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};
    use terminal_semantics::scalar_field_requires_evidence;

    pub(crate) fn validate(
        machine: &TerminalMachine,
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        roots: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
        values: &crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
        zero_initialized_arguments: &[u32],
    ) -> Result<(), TerminalInterpretError> {
        let mut contents_requirements = TypeContentsRequirements::default();
        let mut active = Vec::new();
        for (position, parameter) in machine.structural_parameters.iter().enumerate() {
            if zero_initialized_arguments.contains(&(position as u32)) {
                continue;
            }
            let root = crate::engine::custody::verified_structural_place(roots, parameter.place)?;
            if !contents_requirements.requires_contents(types, root.structural_type) {
                continue;
            }
            validate_required_type(
                types,
                root.structural_type,
                &mut StructuralRuntimePlace::from(root),
                values,
                u32::try_from(position).map_err(|_| malformed())?,
                &mut active,
                &mut contents_requirements,
            )?;
        }
        Ok(())
    }

    fn validate_required_type(
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        current: StructuralTypeId,
        parent: &mut StructuralRuntimePlace,
        values: &crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
        argument_index: u32,
        active: &mut Vec<StructuralTypeId>,
        contents_requirements: &mut TypeContentsRequirements,
    ) -> Result<(), TerminalInterpretError> {
        if active.contains(&current) {
            return Err(malformed());
        }
        active.push(current);
        let declaration = types.declaration(&current)?;
        match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    match &field.field_type {
                        field_type if scalar_field_requires_evidence(field_type) => {
                            let key =
                                StructuralScalarRuntimeField::member(parent.clone(), field.id);
                            if !values
                                .get(&key)
                                .map(crate::storage::scalar_storage::ScalarCell::read)
                                .transpose()?
                                .is_some_and(|value| value.satisfies_field(field_type))
                            {
                                return Err(
                                    TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                                        argument_index,
                                        field: field.id,
                                    },
                                );
                            }
                        }
                        StructuralFieldType::Structural(child)
                            if contents_requirements.requires_contents(types, *child) =>
                        {
                            parent
                                .path
                                .push(StructuralPathSegment::Field(field.identity));
                            validate_required_type(
                                types,
                                *child,
                                parent,
                                values,
                                argument_index,
                                active,
                                contents_requirements,
                            )?;
                            parent.path.pop();
                        }
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Structural(_)
                        | StructuralFieldType::Erased { .. } => {}
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let length = length.literal().ok_or(malformed())?;
                if length > 0 && contents_requirements.requires_contents(types, *element) {
                    for position in 0..length {
                        parent
                            .path
                            .push(StructuralPathSegment::FixedIndex(position));
                        validate_required_type(
                            types,
                            *element,
                            parent,
                            values,
                            argument_index,
                            active,
                            contents_requirements,
                        )?;
                        parent.path.pop();
                    }
                }
            }
            terminal_psi::sum_or_mixed_shape_pattern!()
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::AtomicCell(_) => {
                return Err(malformed());
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. } => {}
        }
        active.pop();
        Ok(())
    }

    fn inspect_type_contents_requirement(
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        current: StructuralTypeId,
        pending: &mut Vec<StructuralTypeId>,
    ) -> bool {
        let Some(declaration) = types.get(&current) else {
            return true;
        };
        match &declaration.shape {
            StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::AtomicCell(_) => return true,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_) => return false,
            StructuralTypeShape::FixedArray { element, length } => {
                if length.literal() != Some(0) {
                    pending.push(*element);
                }
                return false;
            }
            StructuralTypeShape::ElementView { element, .. } => {
                pending.push(*element);
                return false;
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {}
        }
        for field in declaration
            .shape
            .fields()
            .filter(|field| !field.relevance.is_erased())
        {
            match field.field_type {
                StructuralFieldType::BoundedInteger(_) | StructuralFieldType::RefinedScalar(_) => {
                    return true;
                }
                StructuralFieldType::Structural(child) => pending.push(child),
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => {}
            }
        }
        false
    }

    #[derive(Default)]
    struct TypeContentsRequirements {
        known: arena::IdSet<StructuralTypeId>, // Types whose contents requirement has been conclusively decided.
        requiring: arena::IdSet<StructuralTypeId>, // Subset of `known` that require entry scalar evidence.
        pending: Vec<StructuralTypeId>, // Reusable DFS worklist cleared at the start of every walk.
        visited: arena::IdSet<StructuralTypeId>, // Nodes explored in the current walk; unioned into `known` only on a complete non-requiring traversal.
    }

    impl TypeContentsRequirements {
        fn lookup(&self, structural_type: StructuralTypeId) -> Option<bool> {
            self.known
                .contains(structural_type)
                .then(|| self.requiring.contains(structural_type))
        }

        fn record(&mut self, structural_type: StructuralTypeId, required: bool) {
            self.known.insert(structural_type);
            if required {
                self.requiring.insert(structural_type);
            }
        }

        fn mark_non_requiring(&mut self) {
            self.known.union_with(&self.visited);
        }

        fn requires_contents(
            &mut self,
            types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
            root: StructuralTypeId,
        ) -> bool {
            if let Some(required) = self.lookup(root) {
                return required;
            }
            // An earlier walk can stop at a required leaf with siblings still pending.
            self.pending.clear();
            self.visited.clear();
            let required = inspect_type_contents_requirement(types, root, &mut self.pending);
            if required || self.pending.is_empty() {
                self.record(root, required);
                return required;
            }
            self.visited.insert(root);
            while let Some(current) = self.pending.pop() {
                let required = match self.lookup(current) {
                    Some(required) => required,
                    None if self.visited.insert(current) => {
                        inspect_type_contents_requirement(types, current, &mut self.pending)
                    }
                    None => continue,
                };
                if required {
                    self.record(root, true);
                    return true;
                }
            }
            // Only a fully explored subgraph proves every visited type needs no contents.
            self.mark_non_requiring();
            false
        }
    }

    #[cfg(test)]
    mod type_contents_requirements_tests {
        use super::*;

        #[test]
        fn type_contents_requirements_tracks_known_requiring_and_subgraph_unions() {
            let mut requirements = TypeContentsRequirements::default();
            let structural_type_1 = StructuralTypeId::new(1).unwrap();
            let structural_type_2 = StructuralTypeId::new(2).unwrap();
            let t3 = StructuralTypeId::new(130).unwrap();
            let structural_type_4 = StructuralTypeId::new(4).unwrap();

            assert_eq!(requirements.lookup(structural_type_1), None);
            requirements.record(structural_type_1, true);
            assert_eq!(requirements.lookup(structural_type_1), Some(true));

            requirements.visited.insert(structural_type_2);
            requirements.visited.insert(t3);
            requirements.mark_non_requiring();
            assert_eq!(requirements.lookup(structural_type_2), Some(false));
            assert_eq!(requirements.lookup(t3), Some(false));
            assert_eq!(requirements.lookup(structural_type_1), Some(true));
            assert_eq!(requirements.lookup(structural_type_4), None);
        }

        #[test]
        fn a_required_leaf_does_not_leak_pending_or_visited_types_into_the_next_walk() {
            use terminal_psi::{
                ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralRecordStorage,
                TerminalIdentityIndex,
            };
            let id = |raw| StructuralTypeId::new(raw).unwrap();
            let declaration = |raw, shape| StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: id(raw),
                identity: TerminalIdentityIndex(raw as u32),
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
            };
            let child = |raw| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: semantic_vocabulary::StructuralFieldId::new(raw).unwrap(),
                identity: TerminalIdentityIndex(raw as u32),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(id(raw)),
                storage: None,
            };
            let array = |element| StructuralTypeShape::FixedArray {
                element: id(element),
                length: ArrayExtent::Literal(1),
            };
            let declarations = [
                declaration(
                    1,
                    StructuralTypeShape::Record {
                        fields: vec![child(2), child(3)],
                        storage: StructuralRecordStorage::Packed,
                    },
                ),
                declaration(2, StructuralTypeShape::TypeParameter),
                declaration(3, StructuralTypeShape::TypeParameter),
                declaration(4, array(5)),
                declaration(5, array(4)),
            ];
            let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
            let mut requirements = TypeContentsRequirements::default();
            assert!(requirements.requires_contents(&types, id(1)));
            assert!(!requirements.requires_contents(&types, id(4)));
            assert_eq!(requirements.lookup(id(5)), Some(false));
            assert_eq!(requirements.lookup(id(1)), Some(true));
            for leaf in [id(2), id(3)] {
                assert_eq!(requirements.lookup(leaf), None);
                assert!(requirements.requires_contents(&types, leaf));
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalStructuralScalarFieldValue {
    pub argument_index: u32,
    pub path: Vec<StructuralPathSegment>,
    pub field: StructuralFieldId,
    pub value: TerminalScalarValue, // Must match the field's declared scalar type and integer range.
}

impl From<&TerminalStructuralBooleanFieldValue> for TerminalStructuralScalarFieldValue {
    fn from(field: &TerminalStructuralBooleanFieldValue) -> Self {
        Self {
            argument_index: field.argument_index,
            path: field.path.clone(),
            field: field.field,
            value: TerminalScalarValue::Boolean(field.value),
        }
    }
}

pub(crate) fn bind(
    machine: &TerminalMachine,
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    arguments: &[TerminalStructuralScalarFieldValue],
    mut values: crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
    zero_initialized_arguments: &[u32],
) -> Result<
    crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
    TerminalInterpretError,
> {
    for argument in arguments {
        let invalid = || TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
            argument_index: argument.argument_index,
            field: argument.field,
        };
        let parameter = machine
            .structural_parameters
            .get(argument.argument_index as usize)
            .ok_or_else(invalid)?;
        let root =
            crate::engine::custody::verified_structural_place(structural_values, parameter.place)?;
        let parent_type =
            resolve_structural_path_type(structural_types, root.structural_type, &argument.path)
                .map_err(|_| invalid())?;
        if direct_scalar_field_type(structural_types, parent_type, argument.field)
            != Some(argument.value.scalar_type())
            || !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&argument.value)
        {
            return Err(invalid());
        }
        let mut parent = StructuralRuntimePlace::from(root);
        parent.path.extend_from_slice(&argument.path);
        if values
            .insert(
                StructuralScalarRuntimeField::member(parent, argument.field),
                argument.value.clone(),
            )?
            .is_some()
        {
            return Err(invalid());
        }
    }
    entry::validate(
        machine,
        structural_types,
        structural_values,
        &values,
        zero_initialized_arguments,
    )?;
    for operation in machine.operations() {
        let (source, path, field) = match operation.kind {
            OperationKind::BooleanStructuralField {
                source,
                ref path,
                field,
            } => (source, path, field),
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
            | OperationKind::AtomicFence { .. } => continue,
        };
        if !machine
            .structural_parameters
            .iter()
            .any(|parameter| parameter.place == source)
        {
            continue;
        }
        let root = crate::engine::custody::verified_structural_place(structural_values, source)?;
        if terminal_semantics::case_payload_carrier(structural_types, root.structural_type, path)
            .is_some()
        {
            continue;
        }
        let carrier =
            terminal_semantics::record_field_carrier(structural_types, root.structural_type, path)
                .ok_or(malformed())?;
        let mut parent = StructuralRuntimePlace::from(root);
        parent.path.extend(carrier.path);
        if !values.contains_key(&StructuralScalarRuntimeField::member(parent, field)) {
            return Err(TerminalInterpretError::StructuralBooleanFieldMissing { source, field });
        }
    }
    Ok(values)
}

pub(crate) fn apply_zero_initialized_overrides(
    machine: &TerminalMachine,
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    overrides: &[TerminalStructuralScalarFieldValue],
    values: &mut crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
    zero_initialized_arguments: &[u32],
) -> Result<(), TerminalInterpretError> {
    for argument in overrides {
        let invalid = || TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
            argument_index: argument.argument_index,
            field: argument.field,
        };
        if !zero_initialized_arguments.contains(&argument.argument_index) {
            return Err(invalid());
        }
        let parameter = machine
            .structural_parameters
            .get(argument.argument_index as usize)
            .ok_or_else(invalid)?;
        let root =
            crate::engine::custody::verified_structural_place(structural_values, parameter.place)?;
        let parent_type =
            resolve_structural_path_type(structural_types, root.structural_type, &argument.path)
                .map_err(|_| invalid())?;
        if direct_scalar_field_type(structural_types, parent_type, argument.field)
            != Some(argument.value.scalar_type())
            || !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&argument.value)
        {
            return Err(invalid());
        }
        let mut parent = StructuralRuntimePlace::from(root);
        parent.path.extend_from_slice(&argument.path);
        let key = StructuralScalarRuntimeField::member(parent, argument.field);
        if !values.contains_key(&key) {
            return Err(invalid());
        }
        values.insert(key, argument.value.clone())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralRecordStorage,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn bind_rejects_out_of_range_wide_integer_and_overrides_are_transactional() {
        let mut module = (**crate::engine::calls::frames::tests::empty_program().catalogs).clone();
        let wide_type = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let record_id = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_id,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field_id,
                        identity: TerminalIdentityIndex(1),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(wide_type)),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let place = semantic_vocabulary::PlaceId::new(1).unwrap();
        module.machines[0].contract.structural_parameters = vec![StructuralParameterDeclaration {
            position: 0,
            place,
            structural_type: record_id,
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        let structural_types =
            crate::embedding::program::ProgramDeclarations::new(&module.types.structural_types);
        let mut structural_values = crate::storage::runtime_rows::DensePlaceRows::new(None);
        structural_values
            .insert(
                place,
                TerminalStructuralValue {
                    opaque_identity: 1,
                    structural_type: record_id,
                    path: Vec::new(),
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                },
            )
            .unwrap();

        let negative_wide = TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: field_id,
            value: TerminalScalarValue::WideInteger {
                scalar_type: wide_type,
                value: std::sync::Arc::new(bignum::BigInt::from(-1_i64)),
            },
        };
        assert!(matches!(
            bind(
                &module.machines[0],
                &structural_types,
                &structural_values,
                std::slice::from_ref(&negative_wide),
                crate::storage::scalar_storage::ScalarStorageRows::new(None),
                &[],
            ),
            Err(TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                argument_index: 0,
                field,
            }) if field == field_id
        ));

        let valid_wide = TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: field_id,
            value: TerminalScalarValue::WideInteger {
                scalar_type: wide_type,
                value: std::sync::Arc::new(bignum::BigInt::from(7_u64)),
            },
        };
        let bound = bind(
            &module.machines[0],
            &structural_types,
            &structural_values,
            std::slice::from_ref(&valid_wide),
            crate::storage::scalar_storage::ScalarStorageRows::new(None),
            &[],
        )
        .unwrap();
        assert_eq!(bound.len(), 1);

        // Missing-key override must fail without mutating `values`.
        let mut empty_values = crate::storage::scalar_storage::ScalarStorageRows::new(None);
        assert!(matches!(
            apply_zero_initialized_overrides(
                &module.machines[0],
                &structural_types,
                &structural_values,
                std::slice::from_ref(&valid_wide),
                &mut empty_values,
                &[0],
            ),
            Err(TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                argument_index: 0,
                field,
            }) if field == field_id
        ));
        assert!(empty_values.is_empty());

        // Out-of-range wide integer override must also fail without altering the stored value.
        let mut seeded = bound;
        assert!(matches!(
            apply_zero_initialized_overrides(
                &module.machines[0],
                &structural_types,
                &structural_values,
                std::slice::from_ref(&negative_wide),
                &mut seeded,
                &[0],
            ),
            Err(TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                argument_index: 0,
                field,
            }) if field == field_id
        ));
        assert_eq!(seeded.len(), 1);
    }
}
