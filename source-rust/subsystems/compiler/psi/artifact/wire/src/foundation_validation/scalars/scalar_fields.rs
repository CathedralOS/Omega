// Validates scalar field domain memberships on declarations, writes, primitive reference
// presentations, and storage reinterpretations.

use super::super::{CodecError, TerminalMachine, TerminalModule, malformed};
use semantic_vocabulary::{ScalarDomainId, ScalarQualificationSetId, StructuralFieldId, ValueId};
use terminal_psi::{
    OperationKind, RecordFieldValue, StructuralFieldDeclaration, StructuralTypeShape,
};
use terminal_semantics::StructuralDeclarations;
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
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
) -> Result<(), CodecError> {
    let module = analyses.module();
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
    if let Some(field) = storage_field(analyses, machine, place, path)?
        && !required(module, field)?.is_empty()
    {
        return malformed("primitive reference loses scalar field membership");
    }
    Ok(())
}

fn storage_field(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Option<StructuralFieldId>, CodecError> {
    let root = super::super::structural_place_type(machine, place).ok_or(
        CodecError::MalformedStructuralFoundation("scalar storage reference lost its declaration"),
    )?;
    Ok(
        terminal_semantics::runtime_structural_field(analyses.types(), root, path)
            .map(|field| field.id),
    )
}

pub(crate) fn validate_storage_interpretation(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    source: semantic_vocabulary::StructuralTypeId,
    reference: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let Some(StructuralTypeShape::Reference { referent, .. }) =
        types.find_declaration(reference).map(|row| &row.shape)
    else {
        return malformed("scalar field storage interpretation lost its reference type");
    };
    if contains_membership(module, *referent)? {
        return malformed("storage reinterpretation lacks scalar field membership correspondence");
    }
    // A shared view with no interior mutability cannot write back through the reinterpreted
    // view, so qualified source fields remain sound; any mutable or interior-mutable view must
    // also reject qualified source storage.
    let read_only = access == terminal_psi::StructuralAccess::SharedBorrow
        && terminal_semantics::shared_mutation_indexed(types, *referent, &[])
            == terminal_semantics::SharedMutation::None;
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
    let mut visited = arena::IdSet::<semantic_vocabulary::StructuralTypeId>::new();
    while let Some(current) = pending.pop() {
        if !visited.insert(current) {
            continue;
        }
        let declaration =
            module
                .structural_type(current)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "scalar field storage interpretation lost a stored type",
                ))?;
        let (fields, cases) = match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), &[][..]),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                (fields.as_slice(), cases.as_slice())
            }
            StructuralTypeShape::Sum { cases } => (&[][..], cases.as_slice()),
            StructuralTypeShape::FixedArray { element, length } => {
                if length.literal() != Some(0) {
                    pending.push(*element);
                }
                continue;
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => continue,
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

pub(crate) fn validate(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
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
            if !super::super::scalar_domain(module, *domain)
                .is_some_and(|entry| entry.carrier == row.value_type.scalar_type)
            {
                return malformed("scalar field membership has a different domain carrier");
            }
        }
    }
    for machine in &module.machines {
        for operation in machine.operations() {
            if let OperationKind::EstablishRecord { fields }
            | OperationKind::EstablishStructuralCase { fields, .. } = &operation.kind
            {
                for field in fields {
                    if let RecordFieldValue::Scalar { value, .. } = field.value {
                        validate_write(module, machine, field.field, value)?;
                    }
                }
            } else if let OperationKind::StructuralScalarFieldStore { field, value, .. } =
                &operation.kind
            {
                validate_write(module, machine, *field, *value)?;
            } else if let OperationKind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } = &operation.kind
                && let Some(field) = storage_field(analyses, machine, *destination, path)?
            {
                validate_write(module, machine, field, *value)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, QualifiedScalarType, ScalarType, StructuralCaseId,
        StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, ScalarFieldQualification, ScalarQualificationSet,
        StructuralCaseDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralSumStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    #[test]
    fn rejects_storage_reinterpretation_of_target_sum_with_qualified_scalar_field() {
        let mut module = TerminalModule::declarations();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let target_sum_id = StructuralTypeId::new(1).unwrap();
        let ref_target_id = StructuralTypeId::new(2).unwrap();
        let ref_id = StructuralTypeId::new(3).unwrap();
        let qualified_field_id = StructuralFieldId::new(10).unwrap();
        let domain_id = ScalarDomainId::new(1).unwrap();
        let set_id = ScalarQualificationSetId::new(1);
        module
            .types
            .scalar_qualifications
            .sets
            .push(ScalarQualificationSet {
                id: set_id,
                domains: vec![domain_id],
            });
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: qualified_field_id,
                value_type: QualifiedScalarType {
                    scalar_type: u64_scalar,
                    qualifications: set_id,
                },
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: target_sum_id,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(terminal_psi::LayoutApplicationId(1)),
                    fields: Vec::new(),
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(2),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: qualified_field_id,
                            identity: TerminalIdentityIndex(3),
                            field_type: StructuralFieldType::Scalar(u64_scalar),
                            relevance: BindingRelevance::Relevant,
                            storage: None,
                        }],
                    }],
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: ref_target_id,
                identity: TerminalIdentityIndex(4),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: ref_id,
                identity: TerminalIdentityIndex(5),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: ref_target_id,
                    access: terminal_psi::StructuralAccess::MutableBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        assert_eq!(contains_membership(&module, target_sum_id), Ok(true));
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        assert_eq!(
            validate_storage_interpretation(
                &analyses,
                target_sum_id,
                ref_id,
                terminal_psi::StructuralAccess::MutableBorrow,
            ),
            malformed("storage reinterpretation lacks scalar field membership correspondence")
        );
    }
}
