use semantic_vocabulary::StructuralTypeId;
use std::collections::BTreeMap;
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralTypeDeclaration, StructuralTypeShape,
};

pub(crate) fn storage_cannot_retain_loan(
    types: &BTreeMap<StructuralTypeId, &StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    established: &mut BTreeMap<StructuralTypeId, bool>,
) -> bool {
    if let Some(result) = established.get(&structural_type) {
        return *result;
    }
    established.insert(structural_type, false);
    let Some(declaration) = types.get(&structural_type) else {
        return false;
    };
    let result = match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => true,
        StructuralTypeShape::ByteSequence(carrier) => !carrier.is_borrowed(),
        StructuralTypeShape::Record { fields, .. } => {
            fields_cannot_retain_loan(types, fields, established)
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            storage_cannot_retain_loan(types, *element, established)
        }
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .all(|case| fields_cannot_retain_loan(types, &case.fields, established)),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            fields_cannot_retain_loan(types, fields, established)
                && cases
                    .iter()
                    .all(|case| fields_cannot_retain_loan(types, &case.fields, established))
        }
        StructuralTypeShape::TypeParameter
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ElementView { .. } => false,
    };
    established.insert(structural_type, result);
    result
}

fn fields_cannot_retain_loan(
    types: &BTreeMap<StructuralTypeId, &StructuralTypeDeclaration>,
    fields: &[StructuralFieldDeclaration],
    established: &mut BTreeMap<StructuralTypeId, bool>,
) -> bool {
    fields.iter().all(|field| match &field.field_type {
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::IeeeFloat(_) => true,
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => !carrier.is_borrowed(),
        StructuralFieldType::Structural(child) => {
            storage_cannot_retain_loan(types, *child, established)
        }
        StructuralFieldType::Erased { .. } => field.relevance.is_erased(),
    })
}
