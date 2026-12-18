// Checks proof-only aggregate constructors (`ProofTerm`) against the callee's declared structural type before any contract uses the supplied evidence.

use semantic_vocabulary::{MachineId, ProofTerm, ScalarTerm, ScalarType};
use terminal_psi::{
    ArrayExtent, ErasedProofFormal, ProofFormalSource, StructuralFieldType, StructuralTypeShape,
    TerminalModule,
};

pub fn aggregate_proof_matches(
    module: &TerminalModule,
    caller: MachineId,
    formal: &ErasedProofFormal,
    actual: &ProofTerm,
) -> bool {
    let mut declared = module
        .types
        .structural_types
        .iter()
        .filter(|ty| ty.identity == formal.type_identity);
    let Some(root) = declared.next() else {
        return false;
    };
    if declared.next().is_some() {
        return false;
    }
    let mut caller_formals: Option<Option<&[ErasedProofFormal]>> = None;
    let mut pending = vec![(root, actual)];
    while let Some((ty, term)) = pending.pop() {
        if let ProofTerm::InvocationFormal { position } = term {
            let formals = *caller_formals.get_or_insert_with(|| {
                module
                    .machine(caller)
                    .map(|owner| owner.contract.erased_proof_formals.as_slice())
            });
            if !formals
                .and_then(|list| list.get(*position as usize))
                .is_some_and(|source| {
                    matches!(source.source, ProofFormalSource::ValueParameter(_))
                        && source.type_identity == ty.identity
                })
            {
                return false;
            }
            continue;
        }
        if !ty.requires.is_empty()
            || ty.scalar_restriction.is_some()
            || ty.owns_linear_claim
            || ty.nominal_cleanup.is_some()
            || ty.quotient_carrier.is_some()
            || crate::scalar_qualifications::primitive_qualifications(module, ty.id)
                != semantic_vocabulary::ScalarQualificationSetId::ZERO
        {
            return false;
        }
        match (&ty.shape, term) {
            (
                StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Literal(length),
                },
                ProofTerm::Array {
                    type_identity,
                    elements,
                },
            ) if *length as usize == elements.len()
                && module.identities.text(ty.identity) == Some(type_identity.as_str()) =>
            {
                let Some(child) = module.structural_type(*element) else {
                    return false;
                };
                pending.reserve(elements.len());
                pending.extend(elements.iter().map(|term| (child, term)));
            }
            (
                StructuralTypeShape::Record { fields, .. },
                ProofTerm::Construction {
                    type_identity,
                    case_identity: None,
                    fields: supplied,
                },
            ) if fields.len() == supplied.len()
                && module.identities.text(ty.identity) == Some(type_identity.as_str()) =>
            {
                for (field, value) in fields.iter().zip(supplied) {
                    if crate::scalar_qualifications::field_qualifications(module, field.id)
                        != semantic_vocabulary::ScalarQualificationSetId::ZERO
                        || module.identities.text(field.identity)
                            != Some(value.field_identity.as_str())
                    {
                        return false;
                    }
                    match field.field_type {
                        StructuralFieldType::Scalar(scalar)
                            if scalar_literal(scalar, &value.term) => {}
                        StructuralFieldType::Structural(id) => {
                            let Some(child) = module.structural_type(id) else {
                                return false;
                            };
                            pending.push((child, &value.term));
                        }
                        _ => return false,
                    }
                }
            }
            (StructuralTypeShape::PrimitiveScalar(scalar), term)
                if scalar_literal(*scalar, term) => {}
            _ => return false,
        }
    }
    true
}

fn scalar_literal(expected: ScalarType, term: &ProofTerm) -> bool {
    matches!(term, ProofTerm::Scalar(value @ (ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. })) if value.scalar_type() == expected && value.validate().is_ok())
}
