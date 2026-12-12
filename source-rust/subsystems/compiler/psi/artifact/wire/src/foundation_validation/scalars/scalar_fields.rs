use super::super::{CodecError, TerminalMachine, TerminalModule, malformed};
use semantic_vocabulary::{ScalarDomainId, ScalarQualificationSetId, StructuralFieldId, ValueId};
use terminal_psi::{
    OperationKind, RecordFieldValue, StructuralFieldDeclaration, StructuralTypeShape,
};
fn fields(module: &TerminalModule) -> impl Iterator<Item = &StructuralFieldDeclaration> {
    module
        .types
        .structural_types
        .iter()
        .flat_map(|owner| owner.shape.fields())
}

fn domains(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Result<&[ScalarDomainId], CodecError> {
    super::super::qualification_domains(module, set).ok_or(
        CodecError::MalformedStructuralFoundation(
            "stored scalar names an absent qualification set",
        ),
    )
}

fn required(
    module: &TerminalModule,
    field: StructuralFieldId,
) -> Result<&[ScalarDomainId], CodecError> {
    let field_rows = &module.types.scalar_qualifications.fields;
    let Some(first) = field_rows.first() else {
        return Ok(&[]);
    };
    if first.field == field {
        return domains(module, first.value_type.qualifications);
    }
    if field_rows.len() == 1 {
        return Ok(&[]);
    }
    let last_index = field_rows.len() - 1;
    let last = &field_rows[last_index];
    if last.field == field {
        return domains(module, last.value_type.qualifications);
    }
    let found = if field_rows.is_sorted_by_key(|row| row.field) {
        if field < first.field || field > last.field || last_index <= 1 {
            None
        } else {
            field_rows[1..last_index]
                .binary_search_by_key(&field, |row| row.field)
                .ok()
                .map(|offset| &field_rows[1 + offset])
        }
    } else {
        field_rows.iter().find(|row| row.field == field)
    };
    found.map_or(Ok(&[][..]), |row| {
        domains(module, row.value_type.qualifications)
    })
}

fn validate_write(
    module: &TerminalModule,
    machine: &TerminalMachine,
    field: StructuralFieldId,
    value: ValueId,
) -> Result<(), CodecError> {
    let required = required(module, field)?;
    if required.is_empty() {
        return Ok(());
    }
    let value = super::super::values(machine)
        .find(|row| row.id == value)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "scalar field write lost its exact SSA source",
        ))?;
    let actual = domains(module, value.qualifications)?;
    if required.iter().any(|domain| !actual.contains(domain)) {
        return malformed("scalar field write lacks its required domain identity");
    }
    Ok(())
}

pub(crate) fn validate_primitive_reference_presentation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
) -> Result<(), CodecError> {
    if access == terminal_psi::StructuralAccess::SharedBorrow {
        return Ok(());
    }
    if module.types.scalar_qualifications.fields.is_empty() {
        super::super::structural_place_type(machine, place).ok_or(
            CodecError::MalformedStructuralFoundation(
                "scalar storage reference lost its declaration",
            ),
        )?;
        return Ok(());
    }
    if let Some(field) = storage_field(module, machine, place, path)?
        && !required(module, field)?.is_empty()
    {
        return malformed("primitive reference loses scalar field membership");
    }
    Ok(())
}

fn storage_field(
    module: &TerminalModule,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Option<StructuralFieldId>, CodecError> {
    let root = super::super::structural_place_type(machine, place).ok_or(
        CodecError::MalformedStructuralFoundation("scalar storage reference lost its declaration"),
    )?;
    Ok(terminal_semantics::runtime_structural_field(
        module.types.structural_types.iter(),
        root,
        path,
    )
    .map(|field| field.id))
}

pub(crate) fn validate_storage_interpretation(
    module: &TerminalModule,
    source: semantic_vocabulary::StructuralTypeId,
    reference: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> Result<(), CodecError> {
    let Some(StructuralTypeShape::Reference { referent, .. }) =
        module.structural_type(reference).map(|row| &row.shape)
    else {
        return malformed("scalar field storage interpretation lost its reference type");
    };
    if contains_membership(module, *referent)? {
        return malformed("storage reinterpretation lacks scalar field membership correspondence");
    }
    let read_only = access == terminal_psi::StructuralAccess::SharedBorrow
        && terminal_semantics::shared_mutation(
            module.types.structural_types.iter(),
            *referent,
            &[],
        ) == terminal_semantics::SharedMutation::None;
    if !read_only && contains_membership(module, source)? {
        return malformed("storage reinterpretation lacks scalar field membership correspondence");
    }
    Ok(())
}

fn contains_membership(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
) -> Result<bool, CodecError> {
    let has_field_qualifications = !module.types.scalar_qualifications.fields.is_empty();
    let mut pending = vec![root];
    let mut visited: Vec<semantic_vocabulary::StructuralTypeId> = Vec::new();
    while let Some(current) = pending.pop() {
        if let Some(&last) = visited.last() {
            match last.cmp(&current) {
                std::cmp::Ordering::Less => visited.push(current),
                std::cmp::Ordering::Equal => continue,
                std::cmp::Ordering::Greater => {
                    let first = visited[0];
                    match current.cmp(&first) {
                        std::cmp::Ordering::Less => visited.insert(0, current),
                        std::cmp::Ordering::Equal => continue,
                        std::cmp::Ordering::Greater => {
                            let last_index = visited.len() - 1;
                            if last_index <= 1 {
                                visited.insert(1, current);
                            } else {
                                match visited[1..last_index].binary_search(&current) {
                                    Ok(_) => continue,
                                    Err(offset) => visited.insert(1 + offset, current),
                                }
                            }
                        }
                    }
                }
            }
        } else {
            visited.push(current);
        }
        let declaration =
            module
                .structural_type(current)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "scalar field storage interpretation lost a stored type",
                ))?;
        let (fields, cases) = match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), &[][..]),
            StructuralTypeShape::Mixed { fields, cases } => (fields.as_slice(), cases.as_slice()),
            StructuralTypeShape::Sum { cases } => (&[][..], cases.as_slice()),
            StructuralTypeShape::FixedArray { element, length } => {
                if length.literal() != Some(0) {
                    pending.push(*element);
                }
                continue;
            }
            _ => continue,
        };
        for field in fields
            .iter()
            .chain(cases.iter().flat_map(|case| &case.fields))
            .filter(|field| !field.relevance.is_erased())
        {
            if has_field_qualifications && !required(module, field.id)?.is_empty() {
                return Ok(true);
            }
            if let terminal_psi::StructuralFieldType::Structural(child) = field.field_type {
                pending.push(child);
            }
        }
    }
    Ok(false)
}

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    if module.types.scalar_qualifications.fields.is_empty() {
        return Ok(());
    }
    // The shared scalar qualification check already compares each read
    // with its complete field or primitive array element declaration.
    for row in &module.types.scalar_qualifications.fields {
        let mut matching = fields(module).filter(|field| field.id == row.field);
        let first = matching
            .next()
            .ok_or(CodecError::MalformedStructuralFoundation(
                "scalar field membership lost its declaration",
            ))?;
        for field in std::iter::once(first).chain(matching) {
            if field.relevance.is_erased()
                || matches!(
                    field.field_type,
                    terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                )
                || field.field_type.scalar_type() != Some(row.value_type.scalar_type)
                || row.value_type.qualifications.is_empty()
            {
                return malformed("scalar field membership changes its declared carrier");
            }
        }
        for domain in domains(module, row.value_type.qualifications)? {
            if super::super::scalar_domain(module, *domain)
                .is_none_or(|entry| entry.carrier != row.value_type.scalar_type)
            {
                return malformed("scalar field membership has a different domain carrier");
            }
        }
    }
    for machine in &module.machines {
        for operation in machine.operations() {
            match &operation.kind {
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    for field in fields {
                        if let RecordFieldValue::Scalar { value, .. } = field.value {
                            validate_write(module, machine, field.field, value)?;
                        }
                    }
                }
                OperationKind::StructuralScalarFieldStore { field, value, .. } => {
                    validate_write(module, machine, *field, *value)?;
                }
                OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    if let Some(field) = storage_field(module, machine, *destination, path)? {
                        validate_write(module, machine, field, *value)?;
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}
