use crate::StructuralTypes;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

#[derive(Default)]
pub(crate) struct EstablishedLoanFreedom {
    rows: Vec<(StructuralTypeId, bool)>,
}

impl EstablishedLoanFreedom {
    fn get(&self, id: StructuralTypeId) -> Option<bool> {
        self.rows
            .binary_search_by_key(&id, |(candidate, _)| *candidate)
            .ok()
            .map(|position| self.rows[position].1)
    }

    fn set(&mut self, id: StructuralTypeId, value: bool) {
        match self
            .rows
            .binary_search_by_key(&id, |(candidate, _)| *candidate)
        {
            Ok(position) => self.rows[position].1 = value,
            Err(position) => self.rows.insert(position, (id, value)),
        }
    }
}

pub(crate) fn storage_cannot_retain_loan(
    types: &(impl StructuralTypes + ?Sized),
    structural_type: StructuralTypeId,
    established: &mut EstablishedLoanFreedom,
) -> bool {
    if let Some(result) = established.get(structural_type) {
        return result;
    }
    established.set(structural_type, false);
    let Some(declaration) = types.declaration(structural_type) else {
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
    established.set(structural_type, result);
    result
}

fn fields_cannot_retain_loan(
    types: &(impl StructuralTypes + ?Sized),
    fields: &[StructuralFieldDeclaration],
    established: &mut EstablishedLoanFreedom,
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
