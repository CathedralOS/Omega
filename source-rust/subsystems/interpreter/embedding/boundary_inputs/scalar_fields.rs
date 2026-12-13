use crate::storage::runtime_rows::RuntimeRows;

use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};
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
        PlaceId, StructuralScalarRuntimeField, StructuralTypeDeclaration, StructuralTypeId,
        TerminalInterpretError, TerminalMachine, TerminalStructuralValue,
    };
    use crate::boundary::values::StructuralRuntimePlace;
    use crate::storage::runtime_rows::RuntimeRows;
    use terminal_psi::StructuralPathSegment;
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};
    use terminal_semantics::scalar_field_requires_evidence;

    pub(crate) fn validate(
        machine: &TerminalMachine,
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        roots: &RuntimeRows<PlaceId, TerminalStructuralValue>,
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
            if !requires_contents(types, root.structural_type, &mut contents_requirements) {
                continue;
            }
            validate_type(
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

    fn validate_type(
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        current: StructuralTypeId,
        parent: &mut StructuralRuntimePlace,
        values: &crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
        argument_index: u32,
        active: &mut Vec<StructuralTypeId>,
        contents_requirements: &mut TypeContentsRequirements,
    ) -> Result<(), TerminalInterpretError> {
        if !requires_contents(types, current, contents_requirements) {
            return Ok(());
        }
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
                            if requires_contents(types, *child, contents_requirements) =>
                        {
                            parent
                                .path
                                .push(StructuralPathSegment::Field(field.identity));
                            validate_type(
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
                        _ => {}
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let length = length.literal().ok_or(malformed())?;
                if length > 0 && requires_contents(types, *element, contents_requirements) {
                    for position in 0..length {
                        parent
                            .path
                            .push(StructuralPathSegment::FixedIndex(position));
                        validate_type(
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
                _ => {}
            }
        }
        false
    }

    #[derive(Default)]
    struct TypeContentsRequirements {
        known: arena::IdSet<StructuralTypeId>,
        requiring: arena::IdSet<StructuralTypeId>,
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

        fn mark_non_requiring(&mut self, visited: &arena::IdSet<StructuralTypeId>) {
            self.known.union_with(visited);
        }
    }

    fn requires_contents(
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        root: StructuralTypeId,
        contents_requirements: &mut TypeContentsRequirements,
    ) -> bool {
        if let Some(required) = contents_requirements.lookup(root) {
            return required;
        }
        let mut pending = Vec::new();
        if inspect_type_contents_requirement(types, root, &mut pending) {
            contents_requirements.record(root, true);
            return true;
        }
        if pending.is_empty() {
            contents_requirements.record(root, false);
            return false;
        }
        let mut visited = arena::IdSet::<StructuralTypeId>::new();
        visited.insert(root);
        let mut required = false;
        while let Some(current) = pending.pop() {
            if let Some(known_required) = contents_requirements.lookup(current) {
                if known_required {
                    required = true;
                    break;
                }
                continue;
            }
            if !visited.insert(current) {
                continue;
            }
            if inspect_type_contents_requirement(types, current, &mut pending) {
                required = true;
                break;
            }
        }
        if required {
            contents_requirements.record(root, true);
        } else {
            // Every visited type in this closed subgraph cannot reach a required leaf.
            contents_requirements.mark_non_requiring(&visited);
        }
        required
    }

    #[cfg(test)]
    mod type_contents_requirements_tests {
        use super::*;

        #[test]
        fn type_contents_requirements_tracks_known_requiring_and_subgraph_unions() {
            let mut requirements = TypeContentsRequirements::default();
            let t1 = StructuralTypeId::new(1).unwrap();
            let t2 = StructuralTypeId::new(2).unwrap();
            let t3 = StructuralTypeId::new(130).unwrap();
            let t4 = StructuralTypeId::new(4).unwrap();

            assert_eq!(requirements.lookup(t1), None);
            requirements.record(t1, true);
            assert_eq!(requirements.lookup(t1), Some(true));

            let mut visited = arena::IdSet::new();
            visited.insert(t2);
            visited.insert(t3);
            requirements.mark_non_requiring(&visited);
            assert_eq!(requirements.lookup(t2), Some(false));
            assert_eq!(requirements.lookup(t3), Some(false));
            assert_eq!(requirements.lookup(t1), Some(true));
            assert_eq!(requirements.lookup(t4), None);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalStructuralScalarFieldValue {
    pub argument_index: u32,
    pub path: Vec<StructuralPathSegment>,
    pub field: StructuralFieldId,
    pub value: TerminalScalarValue,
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
    structural_values: &RuntimeRows<PlaceId, TerminalStructuralValue>,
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
            || matches!(argument.value, TerminalScalarValue::Integer { scalar_type, value } if !scalar_type.admits(value))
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
            _ => continue,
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
    structural_values: &RuntimeRows<PlaceId, TerminalStructuralValue>,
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
            || matches!(argument.value, TerminalScalarValue::Integer { scalar_type, value } if !scalar_type.admits(value))
        {
            return Err(invalid());
        }
        let mut parent = StructuralRuntimePlace::from(root);
        parent.path.extend_from_slice(&argument.path);
        let replaced = values.insert(
            StructuralScalarRuntimeField::member(parent, argument.field),
            argument.value.clone(),
        )?;
        if replaced.is_none() {
            return Err(invalid());
        }
    }
    Ok(())
}
