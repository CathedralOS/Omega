use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ResidentReferenceSource, StructuralAccess, StructuralTypeShape, TerminalAccessViewPlan,
    TerminalModule,
};

pub fn resident_reference_plan(
    module: &TerminalModule,
    source_type: StructuralTypeId,
    result_type: StructuralTypeId,
    access: StructuralAccess,
    resident: ResidentReferenceSource,
) -> Result<&TerminalAccessViewPlan, &'static str> {
    validate_resident_owner_geometry(module, source_type, resident.base, resident.length)?;
    let Some(StructuralTypeShape::Reference {
        referent,
        access: requested,
    }) = module.structural_type(result_type).map(|row| &row.shape)
    else {
        return Err("resident interpretation requires an ordinary reference result");
    };
    if !matches!(
        access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !matches!(
        requested,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !requested.admits(access)
    {
        return Err("resident interpretation cannot increase source borrow access");
    }
    if resident.granted == resident.resident
        || [resident.granted, resident.resident]
            .iter()
            .any(|identity| {
                module
                    .structural_domain(*identity)
                    .is_none_or(|domain| domain.carrier != source_type)
            })
    {
        return Err("resident interpretation lost distinct source-owner qualification roles");
    }
    let mut plans = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == *referent);
    let (Some(plan), None) = (plans.next(), plans.next()) else {
        return Err("resident interpretation requires one exact retained placement");
    };
    Ok(plan)
}

pub(crate) fn validate_resident_owner_geometry(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    let declaration = module
        .structural_type(carrier)
        .ok_or("placement extent carrier is absent")?;
    validate_resident_owner_fields(declaration, base, length)
}

pub fn validate_resident_owner_fields(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("placement extent carrier is not a record");
    };
    if !declaration.owns_linear_claim || base == length {
        return Err("placement extent lost linear custody or distinct geometry fields");
    }
    let mut base_type = None;
    let mut length_type = None;
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        if field.id == base && base_type.is_none() {
            base_type = field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer());
            if length_type.is_some() {
                break;
            }
        } else if field.id == length && length_type.is_none() {
            length_type = field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer());
            if base_type.is_some() {
                break;
            }
        }
    }
    if base_type.is_none_or(|integer| !integer.is_address())
        || length_type.is_none_or(|integer| {
            integer.is_address()
                || integer.sign() != semantic_vocabulary::IntegerSign::Unsigned
                || integer.bits() != Some(64)
        })
    {
        return Err("placement extent geometry roles have incorrect scalar types");
    }
    Ok(())
}
