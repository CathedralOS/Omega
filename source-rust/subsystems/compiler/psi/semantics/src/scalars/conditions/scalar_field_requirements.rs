// Builds and checks scalar field range/refinement requirements, literal
// admission, zero-initialization eligibility, and field-type entailment.

use proof_admission::check_predicate_denotations_with_value_equalities;
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId};
use terminal_psi::StructuralFieldType;

pub fn scalar_field_requires_evidence(field_type: &StructuralFieldType) -> bool {
    matches!(
        field_type,
        StructuralFieldType::BoundedInteger(_) | StructuralFieldType::RefinedScalar(_)
    )
}

pub fn scalar_field_requires_initialization_evidence(field: &StructuralFieldType) -> bool {
    scalar_field_requires_evidence(field)
        || matches!(field, StructuralFieldType::AtomicBoundedInteger(_))
}

pub fn scalar_field_requirement(
    field_type: &StructuralFieldType,
    value: ValueId,
) -> Option<Proposition> {
    if let StructuralFieldType::RefinedScalar(refinement) = field_type {
        return Some(refinement.instantiate(value));
    }
    let StructuralFieldType::BoundedInteger(bounds) = field_type else {
        return None;
    };
    Some(integer_range_requirement(**bounds, value))
}

pub(crate) fn atomic_resident_requirement(
    field: &StructuralFieldType,
    value: ValueId,
) -> Option<Proposition> {
    let StructuralFieldType::AtomicBoundedInteger(bounds) = field else {
        return None;
    };
    Some(integer_range_requirement(**bounds, value))
}

fn integer_range_requirement(
    bounds: semantic_vocabulary::BoundedIntegerType,
    value: ValueId,
) -> Proposition {
    let integer_type = bounds.integer_type();
    let subject = ScalarTerm::value(value, ScalarType::Integer(integer_type));
    let endpoint = |value| ScalarTerm::Integer {
        scalar_type: integer_type,
        value,
    };
    let lower = Proposition::LessOrEqual(endpoint(bounds.minimum()), subject.clone());
    let upper = Proposition::LessOrEqual(subject, endpoint(bounds.maximum()));
    // Keep conjuncts in canonical `Ord` order so structural proposition
    // comparisons match without re-sorting.
    let clauses = if lower <= upper {
        vec![lower, upper]
    } else {
        vec![upper, lower]
    };
    Proposition::Conjunction(clauses)
}

pub fn scalar_field_accepts_literal(
    field_type: &StructuralFieldType,
    literal: &ScalarTerm,
) -> bool {
    if !matches!(
        literal,
        ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. } | ScalarTerm::IeeeFloatLiteral(_)
    ) || field_type.scalar_type() != Some(literal.scalar_type())
    {
        return false;
    }
    let Ok(context) =
        PropositionContext::from_value_types([(ValueId::FIRST, literal.scalar_type())])
    else {
        return false;
    };
    let equation = Proposition::Equal(
        ScalarTerm::value(ValueId::FIRST, literal.scalar_type()),
        literal.clone(),
    );
    if context.validate(&equation).is_err() {
        return false;
    }
    let Some(requirement) = scalar_field_requirement(field_type, ValueId::FIRST)
        .or_else(|| atomic_resident_requirement(field_type, ValueId::FIRST))
    else {
        return true;
    };
    check_predicate_denotations_with_value_equalities(&context, &requirement, &[], &[equation])
        .is_ok_and(|checked| *checked.goal() == Proposition::Truth)
}

pub(crate) fn scalar_field_accepts_zero(field_type: &StructuralFieldType) -> bool {
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    let Some(carrier) = field_type.scalar_type() else {
        return false;
    };
    // Callable function handles and unsized Booleans have no valid zero storage value.
    if matches!(
        carrier,
        ScalarType::UnsizedBoolean | ScalarType::Callable(_)
    ) {
        return false;
    }
    if !scalar_field_requires_initialization_evidence(field_type) {
        return true;
    }
    let zero = match carrier {
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => unreachable!("checked above"),
        ScalarType::BooleanBits(_) => ScalarTerm::Boolean(false),
        ScalarType::Integer(integer) => ScalarTerm::Integer {
            scalar_type: integer,
            value: integer.zero(),
        },
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => {
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0))
        }
    };
    scalar_field_accepts_literal(field_type, &zero)
}

pub(crate) fn scalar_field_entails(
    established: &StructuralFieldType,
    required: &StructuralFieldType,
) -> bool {
    if established == required {
        return true;
    }
    let Some(carrier) = established
        .scalar_type()
        .filter(|carrier| Some(*carrier) == required.scalar_type())
    else {
        return false;
    };
    let Some(goal) = scalar_field_requirement(required, ValueId::FIRST) else {
        return true;
    };
    let Ok(context) = PropositionContext::from_value_types([(ValueId::FIRST, carrier)]) else {
        return false;
    };
    let premise = scalar_field_requirement(established, ValueId::FIRST);
    let Ok(checked) =
        check_predicate_denotations_with_value_equalities(&context, &goal, premise.as_slice(), &[])
    else {
        return false;
    };
    crate::descriptors::descriptor_results::prove_payload_predicate(
        &context,
        checked.goal(),
        checked.requirements(),
        0,
    )
    .is_some_and(|proof| checked.check_proof_evidence(&context, &proof).is_ok())
}

/// Whether a scalar domain holds of its carrier's zero. Every atomic cell
/// starts at zero (concurrency.md, "Atomic operations": "Zero-initialization
/// and construction must prove the initial value satisfies `T`'s domain"),
/// so a resident domain must. A routed domain is issued, never held by a
/// value alone, and an absent predicate always holds.
pub fn scalar_domain_admits_zero(domain: &terminal_psi::ScalarDomainDeclaration) -> bool {
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    if domain.establishment_routes.is_some() {
        return false;
    }
    let zero = match domain.carrier {
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => return false,
        ScalarType::BooleanBits(_) => ScalarTerm::Boolean(false),
        ScalarType::Integer(integer) => ScalarTerm::Integer {
            scalar_type: integer,
            value: integer.zero(),
        },
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => {
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0))
        }
    };
    let Some(predicate) = &domain.predicate else {
        return true;
    };
    let Ok(context) = PropositionContext::from_value_types([(predicate.subject, domain.carrier)])
    else {
        return false;
    };
    let equation = Proposition::Equal(ScalarTerm::value(predicate.subject, domain.carrier), zero);
    check_predicate_denotations_with_value_equalities(
        &context,
        &predicate.proposition,
        &[],
        &[equation],
    )
    .is_ok_and(|checked| *checked.goal() == Proposition::Truth)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        CallableContractId, DomainSemanticId, IeeeFloatFormat, IntegerSign, IntegerType,
        IntegerValue, ScalarDomainId,
    };
    use terminal_psi::{ScalarDomainDeclaration, ScalarDomainPredicate, TerminalIdentityIndex};

    fn scalar_domain(
        carrier: ScalarType,
        establishment_routes: Option<Vec<terminal_psi::ScalarDomainEstablishmentRoute>>,
        predicate: Option<ScalarDomainPredicate>,
    ) -> ScalarDomainDeclaration {
        ScalarDomainDeclaration {
            id: ScalarDomainId::new(1).unwrap(),
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            carrier,
            required_memberships: None,
            predicate,
            establishment_routes,
            access_policy: None,
        }
    }

    #[test]
    fn scalar_domain_admits_zero_rejects_closed_routes_and_callable_carriers() {
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let callable_scalar = ScalarType::Callable(CallableContractId::new(1).unwrap());
        let f32_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);

        assert!(scalar_domain_admits_zero(&scalar_domain(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            None,
            None,
        )));
        assert!(scalar_domain_admits_zero(&scalar_domain(
            u32_scalar, None, None,
        )));
        assert!(scalar_domain_admits_zero(&scalar_domain(
            f32_scalar, None, None,
        )));
        assert!(!scalar_domain_admits_zero(&scalar_domain(
            u32_scalar,
            Some(Vec::new()),
            None,
        )));
        assert!(!scalar_domain_admits_zero(&scalar_domain(
            callable_scalar,
            None,
            None,
        )));

        let nonzero = ScalarDomainPredicate {
            subject: ValueId::FIRST,
            proposition: Proposition::LessThan(
                ScalarTerm::Integer {
                    scalar_type: u32_type,
                    value: IntegerValue::Unsigned(0u64.into()),
                },
                ScalarTerm::value(ValueId::FIRST, u32_scalar),
            ),
        };
        let nonnegative = ScalarDomainPredicate {
            subject: ValueId::FIRST,
            proposition: Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: u32_type,
                    value: IntegerValue::Unsigned(0u64.into()),
                },
                ScalarTerm::value(ValueId::FIRST, u32_scalar),
            ),
        };
        assert!(!scalar_domain_admits_zero(&scalar_domain(
            u32_scalar,
            None,
            Some(nonzero),
        )));
        assert!(scalar_domain_admits_zero(&scalar_domain(
            u32_scalar,
            None,
            Some(nonnegative),
        )));
    }
}
