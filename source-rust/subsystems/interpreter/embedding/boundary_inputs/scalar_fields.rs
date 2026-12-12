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
        let mut contents_requirement_by_type: Vec<(StructuralTypeId, bool)> = Vec::new();
        let mut active = Vec::new();
        for (position, parameter) in machine.structural_parameters.iter().enumerate() {
            if zero_initialized_arguments.contains(&(position as u32)) {
                continue;
            }
            let root = crate::engine::custody::verified_structural_place(roots, parameter.place)?;
            if !requires_contents(
                types,
                root.structural_type,
                &mut contents_requirement_by_type,
            ) {
                continue;
            }
            validate_type(
                types,
                root.structural_type,
                &mut StructuralRuntimePlace::from(root),
                values,
                u32::try_from(position).map_err(|_| malformed())?,
                &mut active,
                &mut contents_requirement_by_type,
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
        contents_requirement_by_type: &mut Vec<(StructuralTypeId, bool)>,
    ) -> Result<(), TerminalInterpretError> {
        if !requires_contents(types, current, contents_requirement_by_type) {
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
                            if requires_contents(types, *child, contents_requirement_by_type) =>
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
                                contents_requirement_by_type,
                            )?;
                            parent.path.pop();
                        }
                        _ => {}
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let length = length.literal().ok_or(malformed())?;
                if length > 0 && requires_contents(types, *element, contents_requirement_by_type) {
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
                            contents_requirement_by_type,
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

    fn lookup_type_requirement(
        contents_requirement_by_type: &[(StructuralTypeId, bool)],
        target: StructuralTypeId,
    ) -> Option<bool> {
        let first = contents_requirement_by_type.first()?;
        if target < first.0 {
            return None;
        }
        if target == first.0 {
            return Some(first.1);
        }
        let last_index = contents_requirement_by_type.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &contents_requirement_by_type[last_index];
        if target > last.0 {
            return None;
        }
        if target == last.0 {
            return Some(last.1);
        }
        if last_index <= 1 {
            return None;
        }
        if let Ok(offset) = usize::try_from(target.get() - first.0.get())
            && let Some(&(candidate_id, candidate_required)) =
                contents_requirement_by_type.get(offset)
            && candidate_id == target
        {
            return Some(candidate_required);
        }
        contents_requirement_by_type[1..last_index]
            .binary_search_by_key(&target, |(id, _)| *id)
            .ok()
            .map(|offset| contents_requirement_by_type[offset + 1].1)
    }

    fn record_single_type_requirement(
        contents_requirement_by_type: &mut Vec<(StructuralTypeId, bool)>,
        structural_type: StructuralTypeId,
        required: bool,
    ) {
        if let Some(&(last, _)) = contents_requirement_by_type.last() {
            if last < structural_type {
                contents_requirement_by_type.push((structural_type, required));
                return;
            }
            if last == structural_type {
                return;
            }
        } else {
            contents_requirement_by_type.push((structural_type, required));
            return;
        }
        let last_index = contents_requirement_by_type.len() - 1;
        if last_index == 0 {
            contents_requirement_by_type.insert(0, (structural_type, required));
            return;
        }
        match contents_requirement_by_type[0].0.cmp(&structural_type) {
            std::cmp::Ordering::Equal => return,
            std::cmp::Ordering::Greater => {
                contents_requirement_by_type.insert(0, (structural_type, required));
                return;
            }
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            contents_requirement_by_type.insert(1, (structural_type, required));
            return;
        }
        if let Err(offset) = contents_requirement_by_type[1..last_index]
            .binary_search_by_key(&structural_type, |(id, _)| *id)
        {
            contents_requirement_by_type.insert(offset + 1, (structural_type, required));
        }
    }

    fn insert_visited_type(visited: &mut Vec<StructuralTypeId>, current: StructuralTypeId) -> bool {
        if let Some(&last) = visited.last() {
            if last < current {
                visited.push(current);
                return true;
            }
            if last == current {
                return false;
            }
            let last_index = visited.len() - 1;
            if last_index == 0 {
                visited.insert(0, current);
                return true;
            }
            let first = visited[0];
            if current < first {
                visited.insert(0, current);
                return true;
            }
            if current == first {
                return false;
            }
            if last_index <= 1 {
                visited.insert(1, current);
                return true;
            }
            match visited[1..last_index].binary_search(&current) {
                Ok(_) => false,
                Err(offset) => {
                    visited.insert(offset + 1, current);
                    true
                }
            }
        } else {
            visited.push(current);
            true
        }
    }

    fn merge_non_requiring_types(
        contents_requirement_by_type: &mut Vec<(StructuralTypeId, bool)>,
        visited: &[StructuralTypeId],
    ) {
        if visited.len() <= 1 {
            if let Some(&structural_type) = visited.first() {
                record_single_type_requirement(
                    contents_requirement_by_type,
                    structural_type,
                    false,
                );
            }
            return;
        }
        let mut merged = Vec::with_capacity(contents_requirement_by_type.len() + visited.len());
        let mut existing_index = 0usize;
        let mut visited_index = 0usize;
        while existing_index < contents_requirement_by_type.len() && visited_index < visited.len() {
            let existing = contents_requirement_by_type[existing_index];
            let candidate = visited[visited_index];
            match existing.0.cmp(&candidate) {
                std::cmp::Ordering::Less => {
                    merged.push(existing);
                    existing_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push((candidate, false));
                    visited_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(existing);
                    existing_index += 1;
                    visited_index += 1;
                }
            }
        }
        merged.extend_from_slice(&contents_requirement_by_type[existing_index..]);
        merged.extend(visited[visited_index..].iter().map(|&id| (id, false)));
        *contents_requirement_by_type = merged;
    }

    fn requires_contents(
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        root: StructuralTypeId,
        contents_requirement_by_type: &mut Vec<(StructuralTypeId, bool)>,
    ) -> bool {
        if let Some(required) = lookup_type_requirement(contents_requirement_by_type, root) {
            return required;
        }
        let mut pending = Vec::new();
        if inspect_type_contents_requirement(types, root, &mut pending) {
            record_single_type_requirement(contents_requirement_by_type, root, true);
            return true;
        }
        if pending.is_empty() {
            record_single_type_requirement(contents_requirement_by_type, root, false);
            return false;
        }
        let mut visited = vec![root];
        let mut required = false;
        while let Some(current) = pending.pop() {
            if let Some(cached) = lookup_type_requirement(contents_requirement_by_type, current) {
                if cached {
                    required = true;
                    break;
                }
                continue;
            }
            if !insert_visited_type(&mut visited, current) {
                continue;
            }
            if inspect_type_contents_requirement(types, current, &mut pending) {
                required = true;
                break;
            }
        }
        if required {
            record_single_type_requirement(contents_requirement_by_type, root, true);
        } else {
            // Every visited type in this closed subgraph cannot reach a required leaf.
            merge_non_requiring_types(contents_requirement_by_type, &visited);
        }
        required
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
