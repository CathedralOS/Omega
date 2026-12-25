// Validates quotient representation declarations, nominal storage identities, and carrier storage
// eligibility.

use super::*;
use terminal_psi::ByteSequenceCarrier;
use terminal_psi::StructuralCaseDeclaration;
use terminal_psi::StructuralFieldDeclaration;
use terminal_psi::StructuralTypeShape;
pub(crate) fn validate_quotient_representations(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    catalog: &terminal_psi::TerminalQuotientCatalog,
) -> Result<(), &'static str> {
    for declaration in declarations {
        if let Some(carrier) = declaration.quotient_carrier {
            let mut rows = catalog
                .representations
                .iter()
                .filter(|row| row.quotient == declaration.id && row.carrier == carrier);
            if rows.next().is_none() || rows.next().is_some() {
                return Err("quotient declaration lost its unique formation row");
            }
        }
    }
    let mut active = Vec::new();
    for (index, row) in catalog.representations.iter().enumerate() {
        if row.quotient == row.carrier
            || catalog.representations[..index]
                .iter()
                .any(|prior| prior.quotient == row.quotient)
        {
            return Err("duplicate or reflexive quotient representation");
        }
        let quotient = declarations
            .iter()
            .find(|ty| ty.id == row.quotient)
            .ok_or("undeclared quotient representation")?;
        let carrier = declarations
            .iter()
            .find(|ty| ty.id == row.carrier)
            .ok_or("undeclared quotient carrier")?;
        active.clear();
        validate_carrier(declarations, row.carrier, &mut active)?;
        if quotient.quotient_carrier != Some(row.carrier) {
            return Err("quotient formation targets an ordinary declaration");
        }
        if row.formation.quotient_declaration.is_empty()
            || row.formation.relation.is_empty()
            || !same_carrier_shape(&quotient.shape, &carrier.shape)
            || quotient.scalar_restriction != carrier.scalar_restriction
            || quotient.descriptor_cleanup != carrier.descriptor_cleanup
            || quotient.owns_linear_claim != carrier.owns_linear_claim
            || quotient.no_code_affine_cleanup != carrier.no_code_affine_cleanup
        {
            return Err("quotient representation identity or retained shape mismatch");
        }
    }
    for (index, row) in catalog.adaptations.iter().enumerate() {
        if catalog
            .representations
            .get(row.representation as usize)
            .is_none()
            || catalog.adaptations[..index]
                .iter()
                .any(|other| other.machine == row.machine && other.copy == row.copy)
        {
            return Err("invalid or duplicate quotient adaptation reference");
        }
        let selected = match row.license {
            TerminalQuotientAdaptationLicense::Mint => None,
            TerminalQuotientAdaptationLicense::Input { operation, .. }
            | TerminalQuotientAdaptationLicense::Result { operation } => Some(operation),
        };
        if selected.is_some_and(|index| catalog.operations.get(index as usize).is_none()) {
            return Err("quotient adaptation references an absent operation");
        }
    }
    Ok(())
}

pub(crate) fn validate_quotient_representation_identities(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    catalog: &terminal_psi::TerminalQuotientCatalog,
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), &'static str> {
    for row in &catalog.representations {
        let quotient = declarations
            .iter()
            .find(|ty| ty.id == row.quotient)
            .ok_or("absent quotient declaration")?;
        let carrier = declarations
            .iter()
            .find(|ty| ty.id == row.carrier)
            .ok_or("absent quotient carrier")?;
        if quotient.identity != row.quotient_storage_identity
            || carrier.identity != row.carrier_storage_identity
            || !identities
                .text(row.quotient_storage_identity)
                .is_some_and(|value| !str::is_empty(value))
            || !identities
                .text(row.carrier_storage_identity)
                .is_some_and(|value| !str::is_empty(value))
        {
            return Err("quotient nominal identity drifted");
        }
    }
    Ok(())
}

fn validate_carrier(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> Result<(), &'static str> {
    use terminal_psi::{StructuralFieldType as F, StructuralTypeShape as S};
    if active.contains(&id) {
        return Err("cyclic quotient carrier storage");
    }
    let declaration = declarations
        .iter()
        .find(|ty| ty.id == id)
        .ok_or("quotient carrier storage is absent")?;
    if declaration.owns_linear_claim
        || declaration.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || declaration.nominal_cleanup.is_some()
        || declaration.descriptor_cleanup
        || declaration.no_code_affine_cleanup
    {
        return Err("quotient carrier owns an affine, linear, or cleanup obligation");
    }
    active.push(id);
    let has_custody = |fields: &[StructuralFieldDeclaration]| {
        fields.iter().any(|field| {
            matches!(field.field_type, F::Atomic(_))
                || field
                    .field_type
                    .byte_sequence_carrier()
                    .is_some_and(|carrier| {
                        !matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. })
                    })
        })
    };
    let check_children = |fields: &[StructuralFieldDeclaration],
                          active: &mut Vec<StructuralTypeId>|
     -> Result<(), &'static str> {
        for field in fields {
            if let F::Structural(child) = field.field_type {
                validate_carrier(declarations, child, active)?;
            }
        }
        Ok(())
    };
    match &declaration.shape {
        S::TypeParameter => return Err("quotient carrier requires specialized storage"),
        S::Opaque | S::BorrowingOpaque { .. } => {
            return Err("quotient carrier has no visible storage representation");
        }
        S::AtomicCell(_) => return Err("quotient carrier contains atomic storage"),
        S::Reference { .. }
        | S::ElementView { .. }
        | S::ByteSequence(
            ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
        ) => {
            return Err("quotient carrier contains reference or routed storage");
        }
        S::Record { fields, .. } => {
            if has_custody(fields) {
                return Err("quotient carrier contains borrowed or atomic field storage");
            }
            check_children(fields, active)?;
        }
        S::Sum { cases } => {
            if cases.iter().any(|case| has_custody(&case.fields)) {
                return Err("quotient carrier contains borrowed or atomic field storage");
            }
            for case in cases {
                check_children(&case.fields, active)?;
            }
        }
        S::Mixed { fields, cases } | S::TargetSum { fields, cases, .. } => {
            if has_custody(fields) || cases.iter().any(|case| has_custody(&case.fields)) {
                return Err("quotient carrier contains borrowed or atomic field storage");
            }
            check_children(fields, active)?;
            for case in cases {
                check_children(&case.fields, active)?;
            }
        }
        S::FixedArray { element, .. } => validate_carrier(declarations, *element, active)?,
        S::PrimitiveScalar(_) | S::ByteSequence(_) => {}
    }
    active.pop();
    Ok(())
}

fn same_carrier_shape(left: &StructuralTypeShape, right: &StructuralTypeShape) -> bool {
    use terminal_psi::StructuralTypeShape as S;
    fn fields(left: &[StructuralFieldDeclaration], right: &[StructuralFieldDeclaration]) -> bool {
        left.len() == right.len()
            && left.iter().zip(right).all(|(left_field, right_field)| {
                left_field.identity == right_field.identity
                    && left_field.relevance == right_field.relevance
                    && left_field.storage == right_field.storage
                    && left_field.field_type == right_field.field_type
            })
    }
    fn cases(left: &[StructuralCaseDeclaration], right: &[StructuralCaseDeclaration]) -> bool {
        left.len() == right.len()
            && left.iter().zip(right).all(|(left_case, right_case)| {
                left_case.identity == right_case.identity
                    && fields(&left_case.fields, &right_case.fields)
            })
    }
    match (left, right) {
        (
            S::Record {
                fields: left_fields,
                storage: left_storage,
            },
            S::Record {
                fields: right_fields,
                storage: right_storage,
            },
        ) => left_storage == right_storage && fields(left_fields, right_fields),
        (S::Sum { cases: left_cases }, S::Sum { cases: right_cases }) => {
            cases(left_cases, right_cases)
        }
        (
            S::Mixed {
                fields: left_fields,
                cases: left_cases,
            },
            S::Mixed {
                fields: right_fields,
                cases: right_cases,
            },
        ) => fields(left_fields, right_fields) && cases(left_cases, right_cases),
        _ => left == right,
    }
}
