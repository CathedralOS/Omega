// Shared kernel-term, surface-proposition, and proof-node DSL builders for the
// bounded proof integration suite.
//
// Kernel-term helpers wrap `TermArena::insert` around fixed declaration slots
// (`NAT = 0`, `NAT_ZERO = 1`, `NAT_SUCC = 2`, `ELEM = 3`). Surface helpers build
// `Proposition`, `ScalarTerm`, `IntegerMathTerm`, and `ProofNode` trees without
// repeating verbose struct literals across integration test modules.

#![allow(dead_code)]

use std::sync::Arc;

use proof_admission::{
    Budget, Context, DEFAULT_CONVERSION_STEPS, Declaration, IntegerAffineWitness, Level,
    PrimitiveJudgment, ProofNode, ProofRule, Sort, Term, TermArena, TermHandle,
    argument_error_pair_pattern, check_type, declare_inductive_family, infer_type,
};
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition,
    PropositionContext, ScalarTerm, ScalarType, ValueId,
};

pub(crate) const NAT: u32 = 0;
pub(crate) const NAT_ZERO: u32 = 1;
pub(crate) const NAT_SUCC: u32 = 2;
pub(crate) const ELEM: u32 = 3;

pub(crate) fn budget() -> Budget {
    Budget::new(DEFAULT_CONVERSION_STEPS)
}

pub(crate) fn measure_budget() -> Budget {
    Budget::new(1 << 18)
}

pub(crate) fn variable(arena: &mut TermArena, index: u32) -> TermHandle {
    arena.insert(Term::Variable(index))
}

pub(crate) fn pi(arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    arena.insert(Term::Pi { domain, codomain })
}

pub(crate) fn pi_chain(
    arena: &mut TermArena,
    domains: &[TermHandle],
    mut body: TermHandle,
) -> TermHandle {
    for &domain in domains.iter().rev() {
        body = pi(arena, domain, body);
    }
    body
}

pub(crate) fn lambda(arena: &mut TermArena, domain: TermHandle, body: TermHandle) -> TermHandle {
    arena.insert(Term::Lambda { domain, body })
}

pub(crate) fn lambda_chain(
    arena: &mut TermArena,
    domains: &[TermHandle],
    mut body: TermHandle,
) -> TermHandle {
    for &domain in domains.iter().rev() {
        body = lambda(arena, domain, body);
    }
    body
}

pub(crate) fn apply(
    arena: &mut TermArena,
    function: TermHandle,
    argument: TermHandle,
) -> TermHandle {
    arena.insert(Term::Apply { function, argument })
}

pub(crate) fn apps(
    arena: &mut TermArena,
    mut head: TermHandle,
    arguments: &[TermHandle],
) -> TermHandle {
    for &argument in arguments {
        head = apply(arena, head, argument);
    }
    head
}

pub(crate) fn pair(arena: &mut TermArena, first: TermHandle, second: TermHandle) -> TermHandle {
    arena.insert(Term::Pair { first, second })
}

pub(crate) fn fst(arena: &mut TermArena, pair: TermHandle) -> TermHandle {
    arena.insert(Term::Fst { pair })
}

pub(crate) fn snd(arena: &mut TermArena, pair: TermHandle) -> TermHandle {
    arena.insert(Term::Snd { pair })
}

pub(crate) fn sigma(arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    arena.insert(Term::Sigma { domain, codomain })
}

pub(crate) fn sort_level(arena: &mut TermArena, level: Level) -> TermHandle {
    arena.insert(Term::Sort(Sort::Type(level)))
}

pub(crate) fn strict_level(arena: &mut TermArena, level: Level) -> TermHandle {
    arena.insert(Term::Sort(Sort::Strict(level)))
}

pub(crate) fn type_sort(arena: &mut TermArena, level: u32) -> TermHandle {
    sort_level(arena, Level::Constant(level))
}

pub(crate) fn strict_sort(arena: &mut TermArena, level: u32) -> TermHandle {
    strict_level(arena, Level::Constant(level))
}

pub(crate) fn two(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::Two)
}

pub(crate) fn two_zero(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::TwoZero)
}

pub(crate) fn two_one(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::TwoOne)
}

pub(crate) fn case_two(
    arena: &mut TermArena,
    motive: TermHandle,
    zero_branch: TermHandle,
    one_branch: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::CaseTwo {
        motive,
        zero_branch,
        one_branch,
        scrutinee,
    })
}

pub(crate) fn id(
    arena: &mut TermArena,
    ty: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.insert(Term::Id { ty, left, right })
}

pub(crate) fn constant(arena: &mut TermArena, declaration: u32, levels: Vec<Level>) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels,
    })
}

pub(crate) fn nat(arena: &mut TermArena) -> TermHandle {
    constant(arena, NAT, Vec::new())
}

pub(crate) fn nat_zero(arena: &mut TermArena) -> TermHandle {
    constant(arena, NAT_ZERO, Vec::new())
}

pub(crate) fn nat_succ(arena: &mut TermArena, predecessor: TermHandle) -> TermHandle {
    let succ = constant(arena, NAT_SUCC, Vec::new());
    apply(arena, succ, predecessor)
}

pub(crate) fn elem(arena: &mut TermArena) -> TermHandle {
    constant(arena, ELEM, Vec::new())
}

pub(crate) fn refl(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::Refl { ty, value })
}

pub(crate) fn squash(arena: &mut TermArena, ty: TermHandle) -> TermHandle {
    arena.insert(Term::Squash { ty })
}

pub(crate) fn squash_intro(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::SquashIntro { ty, value })
}

pub(crate) fn squash_eliminate(
    arena: &mut TermArena,
    proposition: TermHandle,
    function: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::SquashEliminate {
        proposition,
        function,
        scrutinee,
    })
}

pub(crate) fn boxed(arena: &mut TermArena, ty: TermHandle) -> TermHandle {
    arena.insert(Term::Box { ty })
}

pub(crate) fn box_intro(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::BoxIntro { ty, value })
}

pub(crate) fn box_eliminate(
    arena: &mut TermArena,
    motive: TermHandle,
    body: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::BoxEliminate {
        motive,
        body,
        scrutinee,
    })
}

pub(crate) fn pi_domains(arena: &TermArena, mut body: TermHandle) -> (Vec<TermHandle>, TermHandle) {
    let mut domains = Vec::new();
    while let Term::Pi { domain, codomain } = arena.get(body) {
        domains.push(domain);
        body = codomain;
    }
    (domains, body)
}

pub(crate) fn value(identity: u64) -> ScalarTerm {
    ScalarTerm::value(
        value_id(identity),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    )
}

/// The `Nat`, `zeroN`, and `succN` assumptions shared by Nat-indexed test
/// families at positions 0, 1, 2.
pub(crate) fn nat_succ_declarations(arena: &mut TermArena) -> Vec<Declaration> {
    let mut declarations = Vec::new();
    declarations.push(Declaration::assumption(0, type_sort(arena, 0))); // 0: Nat
    declarations.push(Declaration::assumption(0, nat(arena))); // 1: zeroN
    let succ_domain = nat(arena);
    let succ_codomain = nat(arena);
    declarations.push(Declaration::assumption(
        0,
        pi(arena, succ_domain, succ_codomain),
    )); // 2: succN
    declarations
}

/// Declare the native length-indexed vector family at `base`:
/// - `base + 0`: `Vec : Π(n : Nat). Type 0`
/// - `base + 1`: `nil : Vec zeroN`
/// - `base + 2`: `cons : Π(e : Elem). Π(n : Nat). Π(t : Vec n). Vec (succN n)`
/// - `base + 3`: `Vec.rec`
pub(crate) fn declare_vector_family(arena: &mut TermArena, base: u32) -> Vec<Declaration> {
    let natural_number_type = nat(arena);
    let type0 = type_sort(arena, 0);
    let vec_type = pi(arena, natural_number_type, type0);
    let vec_c = constant(arena, base, Vec::new());
    let zero = nat_zero(arena);
    let nil_type = apply(arena, vec_c, zero);

    let elem_ty = elem(arena);
    let n0 = variable(arena, 0);
    let tail_ty = apply(arena, vec_c, n0);
    let n1 = variable(arena, 1);
    let succ_n = nat_succ(arena, n1);
    let result_ty = apply(arena, vec_c, succ_n);
    let cons_type = pi_chain(arena, &[elem_ty, natural_number_type, tail_ty], result_ty);

    declare_inductive_family(arena, base, 0, 0, vec_type, &[nil_type, cons_type])
}

/// Infer `term`'s type and require the type-mismatch family.
pub(crate) fn assert_type_mismatch(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
) {
    let error = infer_type(arena, context, term, budget).unwrap_err();
    assert!(matches!(error, argument_error_pair_pattern!()));
}

/// The same rejection asserted through `check_type` against `expected`.
pub(crate) fn assert_check_type_mismatch(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) {
    let error = check_type(arena, context, term, expected, budget).unwrap_err();
    assert!(matches!(error, argument_error_pair_pattern!()));
}

// ── Surface Proposition / ProofNode DSL ────────────────────────────

pub(crate) fn value_id(raw: u64) -> ValueId {
    ValueId::new(raw).expect("nonzero value id")
}

pub(crate) fn place_id(raw: u64) -> PlaceId {
    PlaceId::new(raw).expect("nonzero place id")
}

pub(crate) fn int_type(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).expect("valid integer type")
}

pub(crate) fn signed_type(bits: u16) -> IntegerType {
    int_type(IntegerSign::Signed, bits)
}

pub(crate) fn unsigned_type(bits: u16) -> IntegerType {
    int_type(IntegerSign::Unsigned, bits)
}

pub(crate) fn int_var(raw: u64, integer_type: IntegerType) -> ScalarTerm {
    ScalarTerm::value(value_id(raw), ScalarType::Integer(integer_type))
}

pub(crate) fn float_var(raw: u64, format: IeeeFloatFormat) -> ScalarTerm {
    ScalarTerm::value(value_id(raw), ScalarType::IeeeFloat(format))
}

pub(crate) fn typed_lit(integer_type: IntegerType, number: i128) -> ScalarTerm {
    ScalarTerm::integer(
        integer_type,
        IntegerValue::for_sign(integer_type.sign(), number).expect("value fits sign"),
    )
    .expect("literal fits carrier")
}

pub(crate) fn int_lit(integer_type: IntegerType, value: IntegerValue) -> ScalarTerm {
    ScalarTerm::integer(integer_type, value).expect("literal fits carrier")
}

pub(crate) fn int_context(ids: &[u64], integer_type: IntegerType) -> PropositionContext {
    PropositionContext::from_value_types(
        ids.iter()
            .map(|&raw| (value_id(raw), ScalarType::Integer(integer_type))),
    )
    .expect("valid integer context")
}

pub(crate) fn typed_context(entries: &[(u64, ScalarType)]) -> PropositionContext {
    PropositionContext::from_value_types(
        entries
            .iter()
            .map(|&(raw, scalar_type)| (value_id(raw), scalar_type)),
    )
    .expect("valid typed context")
}

pub(crate) fn byte_range(sign: IntegerSign) -> (i128, i128) {
    match sign {
        IntegerSign::Signed => (i128::from(i8::MIN), i128::from(i8::MAX)),
        IntegerSign::Unsigned => (0, i128::from(u8::MAX)),
    }
}

macro_rules! binary_int_builder {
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

binary_int_builder!(exact_add => ExactIntegerAdd);
binary_int_builder!(exact_mul => ExactIntegerMultiply);
binary_int_builder!(exact_div => ExactIntegerDivide);
binary_int_builder!(exact_rem => ExactIntegerRemainder);
binary_int_builder!(wrapping_add => WrappingIntegerAdd);
binary_int_builder!(wrapping_mul => WrappingIntegerMultiply);
binary_int_builder!(wrapping_div => WrappingIntegerDivide);
binary_int_builder!(wrapping_rem => WrappingIntegerRemainder);
binary_int_builder!(saturating_mul => SaturatingIntegerMultiply);
binary_int_builder!(bit_and => IntegerBitwiseAnd);
binary_int_builder!(bit_or => IntegerBitwiseOr);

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

pub(crate) fn math_lit(value: IntegerValue) -> IntegerMathTerm {
    IntegerMathTerm::literal(value)
}

pub(crate) fn math_add(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Add(Box::new(left), Box::new(right))
}

pub(crate) fn math_mul(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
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

pub(crate) fn math_le(left: IntegerMathTerm, right: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessOrEqual(left, right)
}

pub(crate) fn canonical_math_eq(
    mut left: IntegerMathTerm,
    mut right: IntegerMathTerm,
) -> Proposition {
    if left > right {
        std::mem::swap(&mut left, &mut right);
    }
    Proposition::IntegerMathEqual(left, right)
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

pub(crate) fn assumption_proof(conclusion: Proposition, index: usize) -> ProofNode {
    proof_of(conclusion, ProofRule::Assumption { index })
}

pub(crate) fn axiom_proof(conclusion: Proposition, index: usize) -> ProofNode {
    proof_of(conclusion, ProofRule::SemanticAxiom { index })
}

pub(crate) fn assume_arc(conclusion: Proposition, index: usize) -> Arc<ProofNode> {
    Arc::new(assumption_proof(conclusion, index))
}

pub(crate) fn axiom_arc(conclusion: Proposition, index: usize) -> Arc<ProofNode> {
    Arc::new(axiom_proof(conclusion, index))
}

pub(crate) fn axiom_arcs(equations: &[Proposition]) -> Vec<Arc<ProofNode>> {
    equations
        .iter()
        .enumerate()
        .map(|(index, equation)| axiom_arc(equation.clone(), index))
        .collect()
}

pub(crate) fn conj_intro_proof(parts: Vec<ProofNode>) -> ProofNode {
    let conclusion = conjunction(
        parts
            .iter()
            .map(|part| part.conclusion.clone())
            .collect::<Vec<_>>(),
    );
    proof_of(
        conclusion,
        ProofRule::ConjunctionIntroduction(parts.into_iter().map(Arc::new).collect()),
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

pub(crate) fn affine_witness(
    root: ScalarTerm,
    target: ScalarTerm,
    definition_axioms: Vec<usize>,
    literal_axioms: Vec<Option<usize>>,
) -> IntegerAffineWitness {
    IntegerAffineWitness {
        root,
        target,
        definition_axioms,
        literal_axioms,
    }
}

pub(crate) fn direct_affine_witness(root: ScalarTerm, target: ScalarTerm) -> IntegerAffineWitness {
    affine_witness(root, target, Vec::new(), Vec::new())
}

pub(crate) fn affine_bound_proof(
    conclusion: Proposition,
    root_bound: ProofNode,
    witness: IntegerAffineWitness,
) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::IntegerAffineBound {
            root_bound: Arc::new(root_bound),
            witness: Arc::new(witness),
        },
    )
}

/// `[dividend >= left_val, dividend <= left_val, divisor >= right_val, divisor <= right_val]`.
pub(crate) fn pin_pair(
    integer_type: IntegerType,
    dividend_id: u64,
    divisor_id: u64,
    dividend_val: i128,
    divisor_val: i128,
) -> [Proposition; 4] {
    let left_lit = typed_lit(integer_type, dividend_val);
    let right_lit = typed_lit(integer_type, divisor_val);
    let dividend = int_var(dividend_id, integer_type);
    let divisor = int_var(divisor_id, integer_type);
    [
        prop_le(left_lit.clone(), dividend.clone()),
        prop_le(dividend, left_lit),
        prop_le(right_lit.clone(), divisor.clone()),
        prop_le(divisor, right_lit),
    ]
}
