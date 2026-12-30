// Shared declarative term, proposition, proof-node, and verification builders for `proof-admission` unit tests.

use std::sync::Arc;

use mathematical_kernel::{Budget, Term, proof_evidence_assumption_closure};
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition,
    PropositionContext, ScalarTerm, ScalarType, ValueId,
};
use terminal_psi::{IntegerAffineWitness, PrimitiveJudgment, ProofNode, ProofRule};

use crate::bounded_denotation::{
    BoundedDenotation, denote_bounded_proof_evidence, verify_bounded_proof_evidence,
};
use crate::proof::{assumption_proof, semantic_axiom_proof};
use crate::{affine_witness, value_context};

pub(crate) fn signed_type(bits: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Signed, bits).expect("valid signed integer width")
}

pub(crate) fn unsigned_type(bits: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, bits).expect("valid unsigned integer width")
}

pub(crate) fn value_id(raw: u64) -> ValueId {
    ValueId::new(raw).expect("nonzero value id")
}

pub(crate) fn int_var(raw: u64, integer_type: IntegerType) -> ScalarTerm {
    ScalarTerm::value(value_id(raw), ScalarType::Integer(integer_type))
}

pub(crate) fn bool_var(raw: u64) -> ScalarTerm {
    ScalarTerm::value(
        value_id(raw),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    )
}

pub(crate) fn float_var(raw: u64, format: IeeeFloatFormat) -> ScalarTerm {
    ScalarTerm::value(value_id(raw), ScalarType::IeeeFloat(format))
}

pub(crate) fn signed_lit(integer_type: IntegerType, value: i128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Signed(value)).expect("valid signed literal")
}

pub(crate) fn unsigned_lit(integer_type: IntegerType, value: u128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Unsigned(value))
        .expect("valid unsigned literal")
}

pub(crate) fn int_context(count: u64, integer_type: IntegerType) -> PropositionContext {
    value_context(ScalarType::Integer(integer_type), count)
}

pub(crate) fn typed_context(entries: &[(u64, ScalarType)]) -> PropositionContext {
    PropositionContext::from_value_types(
        entries
            .iter()
            .map(|&(raw, scalar_type)| (value_id(raw), scalar_type)),
    )
    .expect("valid proposition context")
}

macro_rules! binary_scalar_builder {
    ($name:ident => $variant:ident) => {
        pub(crate) fn $name(
            scalar_type: IntegerType,
            left: ScalarTerm,
            right: ScalarTerm,
        ) -> ScalarTerm {
            ScalarTerm::$variant {
                scalar_type,
                left: Box::new(left),
                right: Box::new(right),
            }
        }
    };
}

binary_scalar_builder!(exact_add => ExactIntegerAdd);
binary_scalar_builder!(exact_sub => ExactIntegerSubtract);
binary_scalar_builder!(exact_mul => ExactIntegerMultiply);
binary_scalar_builder!(exact_div => ExactIntegerDivide);
binary_scalar_builder!(exact_rem => ExactIntegerRemainder);
binary_scalar_builder!(wrapping_add => WrappingIntegerAdd);
binary_scalar_builder!(wrapping_sub => WrappingIntegerSubtract);
binary_scalar_builder!(wrapping_mul => WrappingIntegerMultiply);
binary_scalar_builder!(wrapping_div => WrappingIntegerDivide);
binary_scalar_builder!(wrapping_rem => WrappingIntegerRemainder);
binary_scalar_builder!(saturating_add => SaturatingIntegerAdd);
binary_scalar_builder!(saturating_sub => SaturatingIntegerSubtract);
binary_scalar_builder!(saturating_mul => SaturatingIntegerMultiply);
binary_scalar_builder!(saturating_div => SaturatingIntegerDivide);
binary_scalar_builder!(saturating_rem => SaturatingIntegerRemainder);
binary_scalar_builder!(bit_and => IntegerBitwiseAnd);
binary_scalar_builder!(bit_or => IntegerBitwiseOr);
binary_scalar_builder!(bit_xor => IntegerBitwiseXor);
binary_scalar_builder!(int_eq_term => IntegerEqual);
binary_scalar_builder!(int_lt_term => IntegerLessThan);
binary_scalar_builder!(int_le_term => IntegerLessOrEqual);

macro_rules! shift_scalar_builder {
    ($name:ident => $variant:ident) => {
        pub(crate) fn $name(
            value_type: IntegerType,
            count_type: IntegerType,
            value: ScalarTerm,
            count: ScalarTerm,
        ) -> ScalarTerm {
            ScalarTerm::$variant {
                value_type,
                count_type,
                value: Box::new(value),
                count: Box::new(count),
            }
        }
    };
}

shift_scalar_builder!(exact_shl => ExactIntegerShiftLeft);
shift_scalar_builder!(exact_shr => ExactIntegerShiftRight);
shift_scalar_builder!(wrapping_shl => WrappingIntegerShiftLeft);
shift_scalar_builder!(wrapping_shr => WrappingIntegerShiftRight);

pub(crate) fn exact_cast(
    source_type: IntegerType,
    target_type: IntegerType,
    operand: ScalarTerm,
) -> ScalarTerm {
    ScalarTerm::IntegerExactCast {
        source_type,
        target_type,
        operand: Box::new(operand),
    }
}

pub(crate) fn widen(
    source_type: IntegerType,
    target_type: IntegerType,
    operand: ScalarTerm,
) -> ScalarTerm {
    ScalarTerm::IntegerWiden {
        source_type,
        target_type,
        operand: Box::new(operand),
    }
}

pub(crate) fn bool_not(operand: ScalarTerm) -> ScalarTerm {
    ScalarTerm::BooleanNot {
        operand: Box::new(operand),
    }
}

pub(crate) fn bool_eq(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::BooleanEqual {
        left: Box::new(left),
        right: Box::new(right),
    }
}

pub(crate) fn math_var(raw: u64, source_type: IntegerType) -> IntegerMathTerm {
    IntegerMathTerm::MathValue {
        source_type,
        value: value_id(raw),
    }
}

pub(crate) fn math_signed(value: i128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Signed(value))
}

pub(crate) fn math_unsigned(value: u128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Unsigned(value))
}

pub(crate) fn math_add(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Add(Box::new(left), Box::new(right))
}

pub(crate) fn math_sub(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Subtract(Box::new(left), Box::new(right))
}

pub(crate) fn math_mul(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
}

pub(crate) fn math_quot(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Quotient(Box::new(left), Box::new(right))
}

pub(crate) fn math_rem(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Remainder(Box::new(left), Box::new(right))
}

pub(crate) fn math_shl(value: IntegerMathTerm, count: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::ShiftLeft {
        value: Box::new(value),
        count: Box::new(count),
    }
}

pub(crate) fn math_embed(term: ScalarTerm) -> IntegerMathTerm {
    IntegerMathTerm::embed(term).expect("valid embedded integer math term")
}

pub(crate) fn prop_eq(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    Proposition::Equal(left, right)
}

pub(crate) fn prop_lt(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    Proposition::LessThan(left, right)
}

pub(crate) fn prop_le(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    Proposition::LessOrEqual(left, right)
}

pub(crate) fn math_eq(left: IntegerMathTerm, right: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathEqual(left, right)
}

pub(crate) fn math_lt(left: IntegerMathTerm, right: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessThan(left, right)
}

pub(crate) fn math_le(left: IntegerMathTerm, right: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessOrEqual(left, right)
}

pub(crate) fn conjunction(parts: impl Into<Vec<Proposition>>) -> Proposition {
    Proposition::Conjunction(parts.into())
}

pub(crate) fn disjunction(parts: impl Into<Vec<Proposition>>) -> Proposition {
    Proposition::Disjunction(parts.into())
}

pub(crate) fn implication(premise: Proposition, conclusion: Proposition) -> Proposition {
    Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    }
}

pub(crate) fn proof_of(conclusion: Proposition, rule: ProofRule) -> ProofNode {
    ProofNode { conclusion, rule }
}

pub(crate) fn truth_proof() -> ProofNode {
    proof_of(
        Proposition::Truth,
        ProofRule::Primitive(PrimitiveJudgment::Truth),
    )
}

pub(crate) fn closed_int_proof(conclusion: Proposition) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
    )
}

pub(crate) fn assume_arc(conclusion: Proposition, index: usize) -> Arc<ProofNode> {
    Arc::new(assumption_proof(conclusion, index))
}

pub(crate) fn axiom_arc(conclusion: Proposition, index: usize) -> Arc<ProofNode> {
    Arc::new(semantic_axiom_proof(conclusion, index))
}

pub(crate) fn axiom_arcs(equations: &[Proposition]) -> Vec<Arc<ProofNode>> {
    equations
        .iter()
        .enumerate()
        .map(|(index, equation)| axiom_arc(equation.clone(), index))
        .collect()
}

pub(crate) fn direct_affine_witness(root: ScalarTerm, target: ScalarTerm) -> IntegerAffineWitness {
    affine_witness(root, target, Vec::new(), Vec::new())
}

pub(crate) fn affine_bound_proof(
    conclusion: &Proposition,
    root_bound: ProofNode,
    witness: IntegerAffineWitness,
) -> ProofNode {
    proof_of(
        conclusion.clone(),
        ProofRule::IntegerAffineBound {
            root_bound: Arc::new(root_bound),
            witness: Arc::new(witness),
        },
    )
}

pub(crate) fn transport_proof(
    conclusion: Proposition,
    premise: ProofNode,
    equalities: Vec<Arc<ProofNode>>,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::ValueEqualityTransport {
            premise: Arc::new(premise),
            equalities,
        },
    )
}

pub(crate) fn predicate_denotation_proof(conclusion: Proposition, premise: ProofNode) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::PredicateDenotation {
            premise: Arc::new(premise),
        },
    )
}

pub(crate) fn order_subst_proof(
    conclusion: Proposition,
    relation: ProofNode,
    equality: ProofNode,
    endpoint: usize,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::IntegerOrderSubstitution {
            relation: Arc::new(relation),
            equality: Arc::new(equality),
            endpoint,
        },
    )
}

pub(crate) fn order_antisym_proof(
    conclusion: Proposition,
    forward: ProofNode,
    backward: ProofNode,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::IntegerOrderAntisymmetry {
            forward: Arc::new(forward),
            backward: Arc::new(backward),
        },
    )
}

pub(crate) fn eq_trans_proof(
    conclusion: Proposition,
    left_equals_middle: ProofNode,
    middle_equals_right: ProofNode,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::EqualityTransitivity {
            left_equals_middle: Arc::new(left_equals_middle),
            middle_equals_right: Arc::new(middle_equals_right),
        },
    )
}

pub(crate) fn sub_antitone_proof(
    conclusion: Proposition,
    smaller: ProofNode,
    larger: ProofNode,
    order: ProofNode,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::IntegerSubtractAntitone {
            smaller: Arc::new(smaller),
            larger: Arc::new(larger),
            order: Arc::new(order),
        },
    )
}

pub(crate) fn mul_order_proof(
    conclusion: Proposition,
    nonnegative: ProofNode,
    relation: ProofNode,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::IntegerMultiplyOrder {
            nonnegative: Arc::new(nonnegative),
            relation: Arc::new(relation),
        },
    )
}

pub(crate) fn disj_intro_proof(
    conclusion: Proposition,
    disjunct: ProofNode,
    index: usize,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::DisjunctionIntroduction {
            disjunct: Arc::new(disjunct),
            index,
        },
    )
}

pub(crate) fn closure_len(denoted: &BoundedDenotation) -> usize {
    proof_evidence_assumption_closure(&denoted.arena, &denoted.proof_evidence).len()
}

pub(crate) fn assert_closure_has_no_pi(label: &str, denoted: &BoundedDenotation) {
    for &declaration_index in
        &proof_evidence_assumption_closure(&denoted.arena, &denoted.proof_evidence)
    {
        let declaration = &denoted.proof_evidence.signature[declaration_index as usize];
        assert!(
            !matches!(denoted.arena.get(declaration.ty), Term::Pi { .. }),
            "{label}: unexpected rule_instance Pi assumption at decl {declaration_index}"
        );
    }
}

pub(crate) fn verify_affine_from_premise(
    context: &PropositionContext,
    premise: Option<&Proposition>,
    axioms: &[Proposition],
    witness: IntegerAffineWitness,
    goal: &Proposition,
) -> Result<BoundedDenotation, crate::BoundedDenotationError> {
    let (assumptions, root_proof) = match premise {
        Some(premise) => (
            std::slice::from_ref(premise),
            assumption_proof(premise.clone(), 0),
        ),
        None => (&[][..], truth_proof()),
    };
    let proof = affine_bound_proof(goal, root_proof, witness);
    verify_bounded_proof_evidence(
        context,
        goal,
        assumptions,
        axioms,
        &proof,
        &mut Budget::default(),
    )
}

pub(crate) fn denote_transport_ok(
    context: &PropositionContext,
    premise: Option<&Proposition>,
    axioms: &[Proposition],
    goal: &Proposition,
    premise_proof: ProofNode,
    equality_proofs: Vec<Arc<ProofNode>>,
    label: &str,
) -> BoundedDenotation {
    let assumptions = premise.map_or(&[][..], std::slice::from_ref);
    let proof = transport_proof(goal.clone(), premise_proof, equality_proofs);
    denote_bounded_proof_evidence(context, goal, assumptions, axioms, &proof)
        .unwrap_or_else(|error| panic!("{label}: {error:?}"))
}
