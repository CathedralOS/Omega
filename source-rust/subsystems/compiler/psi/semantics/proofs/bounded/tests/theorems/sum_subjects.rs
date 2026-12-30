// Integration tests for sum-type theorem subjects, covering recursor-backed case tests,
// payload reads, carrier bounds, structural identity, and case exhaustion.

use crate::common::*;
use proof_admission::{
    BoundedImplicationType, BoundedTheoremError, Budget, Context, DataFieldShape, DataSubject,
    DataSubjectShape, DeclarationKind, PrimitiveJudgment, ProofRule, Signature, Term, TermHandle,
    accept_proof_evidence, check_signature, convertible, denote_bounded_implication_type,
    infer_sort, instantiate, verify_bounded_theorem,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue,
    IeeeFloatFormat, IeeeFloatValue, Proposition, PropositionContext, ScalarReadProjection,
    ScalarTerm, ScalarType, StructuralCaseId, StructuralCaseSubject, StructuralFieldId,
    StructuralPlaceKind, StructuralTypeId,
};

fn u8_scalar() -> ScalarType {
    ScalarType::Integer(unsigned_type(8))
}

fn case_id(raw: u64) -> StructuralCaseId {
    StructuralCaseId::new(raw).unwrap()
}

fn field_id(raw: u64) -> StructuralFieldId {
    StructuralFieldId::new(raw).unwrap()
}

/// `data Choice { case One(x: u8); case Two(y: u8); }`
fn choice(payload: ScalarType) -> DataSubjectShape {
    DataSubjectShape {
        structural_type: StructuralTypeId::new(7).unwrap(),
        cases: vec![
            (
                case_id(1),
                vec![(field_id(1), DataFieldShape::Scalar(payload))],
            ),
            (
                case_id(2),
                vec![(field_id(2), DataFieldShape::Scalar(payload))],
            ),
        ],
    }
}

/// `data Nat { case Zero; case Next(previous: Nat); }`
fn nat_shape() -> DataSubjectShape {
    DataSubjectShape {
        structural_type: StructuralTypeId::new(8).unwrap(),
        cases: vec![
            (case_id(3), Vec::new()),
            (case_id(4), vec![(field_id(3), DataFieldShape::Recursive)]),
        ],
    }
}

/// `data Three { case A; case B(b: u8); case C(c: u8); }`
fn three_shape() -> DataSubjectShape {
    DataSubjectShape {
        structural_type: StructuralTypeId::new(9).unwrap(),
        cases: vec![
            (case_id(5), Vec::new()),
            (
                case_id(6),
                vec![(field_id(4), DataFieldShape::Scalar(u8_scalar()))],
            ),
            (
                case_id(7),
                vec![(field_id(5), DataFieldShape::Scalar(u8_scalar()))],
            ),
        ],
    }
}

fn subject(raw: u64, shape: DataSubjectShape) -> DataSubject {
    DataSubject {
        place: place_id(raw),
        shape,
    }
}

fn is_case(raw: u64, tested: StructuralCaseId) -> Proposition {
    Proposition::StructuralCaseMembership {
        subject: StructuralCaseSubject::new(place_id(raw), Vec::new()),
        case: tested,
    }
}

fn read(
    raw: u64,
    of: StructuralCaseId,
    at: StructuralFieldId,
    scalar_type: ScalarType,
) -> ScalarTerm {
    ScalarTerm::StructuralRead {
        version: semantic_vocabulary::ContentPlaceVersion::Current,
        root: place_id(raw),
        path: vec![
            ScalarReadProjection::Static(CanonicalStructuralPathSegment::Case(of)),
            ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(at)),
        ],
        scalar_type,
    }
}

fn nonzero(term: ScalarTerm) -> Proposition {
    prop_lt(typed_lit(unsigned_type(8), 0), term)
}

fn identity(left: u64, right: u64, structural_type: StructuralTypeId) -> Proposition {
    let input = |raw| ClauseValue {
        carrier: ClauseCarrier::Structural(structural_type),
        operand: ClauseOperand::Input(StructuralCaseSubject::new(place_id(raw), Vec::new())),
    };
    Proposition::DeclarationIdentity(ClauseIdentity {
        values: vec![input(left), input(right)],
        left: 0,
        right: 1,
    })
}

fn denote(
    data: &[DataSubject],
    premises: &[Proposition],
    conclusion: &Proposition,
) -> Result<BoundedImplicationType, BoundedTheoremError> {
    denote_bounded_implication_type(&[], data, &[], premises, conclusion, &mut Budget::default())
}

fn assert_well_formed(mut implication: BoundedImplicationType, binders: usize) {
    check_signature(
        &mut implication.arena,
        &implication.signature,
        &mut Budget::default(),
    )
    .expect("the sum's declaration is a checked inductive block");
    let context = Context::empty()
        .with_signature(Signature::from_declarations(implication.signature.clone()));
    assert!(
        infer_sort(
            &mut implication.arena,
            &context,
            implication.ty,
            &mut Budget::default()
        )
        .expect("the implication is a type")
        .is_strict()
    );
    assert_eq!(
        pi_domains(&implication.arena, implication.ty).0.len(),
        binders
    );
}

fn refusal(result: Result<BoundedImplicationType, BoundedTheoremError>) -> String {
    format!("{:?}", result.err().expect("expected refusal"))
}

fn constructor(implication: &mut BoundedImplicationType, index: u32) -> TermHandle {
    let declaration = implication
        .signature
        .iter()
        .position(|declaration| {
            matches!(declaration.kind, DeclarationKind::Constructor { constructor_index, .. } if constructor_index == index)
        })
        .expect("the sum's constructor") as u32;
    constant(&mut implication.arena, declaration, Vec::new())
}

fn premise_is(
    implication: &mut BoundedImplicationType,
    value: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> bool {
    let Term::Pi { codomain, .. } = implication.arena.get(implication.ty) else {
        panic!("the sum input is bound first");
    };
    let Term::Pi { domain, .. } = implication.arena.get(codomain) else {
        panic!("the premise is bound next");
    };
    let Term::Squash { ty: proposition } = implication.arena.get(domain) else {
        panic!("a premise is a squashed proposition");
    };
    let at = instantiate(&mut implication.arena, proposition, &[value]);
    let bool_ty = two(&mut implication.arena);
    let expected = id(&mut implication.arena, bool_ty, left, right);
    let universe = type_sort(&mut implication.arena, 0);
    let signature = check_signature(
        &mut implication.arena,
        &implication.signature,
        &mut Budget::default(),
    )
    .expect("the sum's declaration is a checked inductive block");
    let context = Context::empty().with_signature(signature);
    convertible(
        &mut implication.arena,
        &context,
        at,
        expected,
        universe,
        &mut Budget::default(),
    )
    .unwrap()
}

fn carrier_proof(goal: &Proposition) -> Result<usize, String> {
    let proof = proof_of(
        goal.clone(),
        ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    );
    let theorem = verify_bounded_theorem(
        &[],
        &[subject(1, choice(u8_scalar()))],
        &[],
        goal,
        &[is_case(1, case_id(1))],
        &[],
        &proof,
        &mut Budget::default(),
    )
    .map_err(|error| format!("{error:?}"))?;
    assert!(theorem.denotation.proof_evidence.context.is_empty());
    Ok(pi_domains(
        &theorem.denotation.arena,
        theorem.denotation.proof_evidence.expected,
    )
    .0
    .len())
}

fn exhaust(shape: DataSubjectShape, tested: &[StructuralCaseId]) -> Result<(), String> {
    let goal = match tested {
        [one] => is_case(1, *one),
        many => disjunction(many.iter().map(|at| is_case(1, *at)).collect::<Vec<_>>()),
    };
    let proof = proof_of(goal.clone(), ProofRule::StructuralCaseExhaustion);
    verify_bounded_theorem(
        &[],
        &[subject(1, shape)],
        &[],
        &goal,
        &[],
        &[],
        &proof,
        &mut Budget::default(),
    )
    .map(drop)
    .map_err(|error| format!("{error:?}"))
}

#[test]
fn a_case_test_and_its_payload_read_form_one_implication_over_the_sum() {
    let implication = denote(
        &[subject(1, choice(u8_scalar()))],
        &[is_case(1, case_id(1))],
        &nonzero(read(1, case_id(1), field_id(1), u8_scalar())),
    )
    .unwrap();
    // The input, two bounds on each of `x` and `y`, and the premise.
    assert_well_formed(implication, 6);
}

#[test]
fn a_payload_read_names_a_field_of_its_own_case() {
    let refused = refusal(denote(
        &[subject(1, choice(u8_scalar()))],
        &[is_case(1, case_id(1))],
        &nonzero(read(1, case_id(1), field_id(2), u8_scalar())),
    ));
    assert!(refused.contains("a field its case lacks"), "{refused}");
}

#[test]
fn a_boolean_payload_is_read_at_its_carrier() {
    let conclusion = prop_eq(
        read(
            1,
            case_id(2),
            field_id(2),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        ScalarTerm::Boolean(true),
    );
    assert_well_formed(
        denote(
            &[subject(
                1,
                choice(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            )],
            &[],
            &conclusion,
        )
        .unwrap(),
        1,
    );
}

#[test]
fn a_payload_read_is_its_field_in_its_case() {
    let premise = prop_eq(
        read(
            1,
            case_id(2),
            field_id(2),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        ScalarTerm::Boolean(true),
    );
    let mut implication = denote(
        &[subject(
            1,
            choice(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )],
        &[premise],
        &Proposition::Truth,
    )
    .unwrap();
    let (one, two_ctor) = (
        constructor(&mut implication, 0),
        constructor(&mut implication, 1),
    );
    let (zero, set) = (
        two_zero(&mut implication.arena),
        two_one(&mut implication.arena),
    );
    let two_set = apply(&mut implication.arena, two_ctor, set);
    let one_set = apply(&mut implication.arena, one, set);
    assert!(premise_is(&mut implication, two_set, set, set));
    assert!(!premise_is(&mut implication, two_set, zero, set));
    assert!(premise_is(&mut implication, one_set, zero, set));
    assert!(!premise_is(&mut implication, one_set, set, set));
}

#[test]
fn a_payload_read_at_another_carrier_is_refused() {
    let refused = refusal(denote(
        &[subject(
            1,
            choice(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )],
        &[],
        &nonzero(read(1, case_id(2), field_id(2), u8_scalar())),
    ));
    assert!(refused.contains("its field's scalar carrier"), "{refused}");
}

#[test]
fn a_float_payload_is_read_at_its_carrier() {
    let float = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let premise = prop_eq(
        read(1, case_id(1), field_id(1), float),
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x3f80_0000)),
    );
    assert_well_formed(
        denote(
            &[subject(1, choice(float))],
            &[premise],
            &is_case(1, case_id(1)),
        )
        .unwrap(),
        2,
    );
}

#[test]
fn a_float_payload_read_at_another_format_is_refused() {
    let premise = prop_eq(
        read(
            1,
            case_id(1),
            field_id(1),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ),
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3ff0_0000_0000_0000)),
    );
    let refused = refusal(denote(
        &[subject(
            1,
            choice(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        )],
        &[premise],
        &is_case(1, case_id(1)),
    ));
    assert!(refused.contains("its field's scalar carrier"), "{refused}");
}

#[test]
fn a_recursive_sum_is_one_value_of_its_inductive_declaration() {
    let implication = denote(
        &[subject(1, nat_shape())],
        &[is_case(1, case_id(4))],
        &is_case(1, case_id(4)),
    )
    .unwrap();
    assert_well_formed(implication, 2);
}

#[test]
fn a_case_test_computes_through_the_recursor() {
    let mut implication = denote(
        &[subject(1, nat_shape())],
        &[is_case(1, case_id(3))],
        &Proposition::Truth,
    )
    .unwrap();
    let zero_value = constructor(&mut implication, 0);
    let next = constructor(&mut implication, 1);
    let one_value = apply(&mut implication.arena, next, zero_value);
    let (holds, fails) = (
        two_zero(&mut implication.arena),
        two_one(&mut implication.arena),
    );
    assert!(premise_is(&mut implication, zero_value, holds, holds));
    assert!(!premise_is(&mut implication, zero_value, fails, holds));
    assert!(premise_is(&mut implication, one_value, fails, holds));
    assert!(!premise_is(&mut implication, one_value, holds, holds));
}

#[test]
fn a_case_test_names_a_case_of_the_declaration() {
    let refused = refusal(denote(
        &[subject(1, nat_shape())],
        &[],
        &is_case(1, case_id(1)),
    ));
    assert!(
        refused.contains("a case its declaration lacks"),
        "{refused}"
    );
}

#[test]
fn a_field_of_a_recursive_case_is_not_a_scalar_payload() {
    let refused = refusal(denote(
        &[subject(1, nat_shape())],
        &[],
        &nonzero(read(1, case_id(4), field_id(3), u8_scalar())),
    ));
    assert!(refused.contains("its field's scalar carrier"), "{refused}");
}

#[test]
fn two_inputs_of_one_sum_share_its_declaration_and_compare_by_identity() {
    let shape = choice(u8_scalar());
    let ty_id = shape.structural_type;
    let implication = denote(
        &[subject(1, shape.clone()), subject(2, shape)],
        &[identity(1, 2, ty_id)],
        &identity(2, 1, ty_id),
    )
    .unwrap();
    assert_well_formed(implication, 11);
}

#[test]
fn an_identity_of_inputs_of_two_sums_is_refused() {
    let left = choice(u8_scalar());
    let refused = refusal(denote(
        &[subject(1, left.clone()), subject(2, nat_shape())],
        &[],
        &identity(1, 2, left.structural_type),
    ));
    assert!(
        refused.contains("at other than their one declaration"),
        "{refused}"
    );
}

#[test]
fn different_sums_give_different_implications() {
    let conclusion = is_case(1, case_id(1));
    let one = denote(&[subject(1, choice(u8_scalar()))], &[], &conclusion).unwrap();
    let other = denote(
        &[subject(
            1,
            choice(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )],
        &[],
        &conclusion,
    )
    .unwrap();
    let same = denote(&[subject(1, choice(u8_scalar()))], &[], &conclusion).unwrap();
    assert_eq!(
        format!("{:?}", one.signature),
        format!("{:?}", same.signature)
    );
    assert_ne!(
        format!("{:?}", one.signature),
        format!("{:?}", other.signature)
    );
}

#[test]
fn a_sum_input_is_named_once() {
    let refused = refusal(denote(
        &[subject(1, nat_shape()), subject(1, nat_shape())],
        &[],
        &is_case(1, case_id(3)),
    ));
    assert!(!refused.is_empty(), "one place is one input");
}

#[test]
fn a_payload_read_has_its_carrier_bounds() {
    let payload = read(1, case_id(1), field_id(1), u8_scalar());
    assert_eq!(
        carrier_proof(&prop_le(typed_lit(unsigned_type(8), 0), payload.clone())),
        Ok(6)
    );
    assert_eq!(
        carrier_proof(&prop_le(payload, typed_lit(unsigned_type(8), 255))),
        Ok(6)
    );
}

#[test]
fn a_payload_read_has_no_bound_inside_its_carrier() {
    let payload = read(1, case_id(1), field_id(1), u8_scalar());
    let refused = carrier_proof(&prop_le(typed_lit(unsigned_type(8), 1), payload)).unwrap_err();
    assert!(
        refused.contains("JudgmentDoesNotEstablishGoal"),
        "{refused}"
    );
}

#[test]
fn a_sum_input_is_in_one_of_its_cases() {
    exhaust(choice(u8_scalar()), &[case_id(1), case_id(2)]).unwrap();
    exhaust(choice(u8_scalar()), &[case_id(2), case_id(1)]).unwrap();
    exhaust(nat_shape(), &[case_id(3), case_id(4)]).unwrap();
    for order in [
        [case_id(5), case_id(6), case_id(7)],
        [case_id(7), case_id(5), case_id(6)],
        [case_id(6), case_id(7), case_id(5)],
    ] {
        exhaust(three_shape(), &order).unwrap_or_else(|error| panic!("{order:?}: {error}"));
    }
}

#[test]
fn a_sum_input_is_not_shown_in_fewer_than_all_of_its_cases() {
    for (shape, cases, expected) in [
        (
            three_shape(),
            vec![case_id(5), case_id(7)],
            "a case exhaustion that omits a case",
        ),
        (
            choice(u8_scalar()),
            vec![case_id(1)],
            "a case exhaustion that omits a case",
        ),
        (
            choice(u8_scalar()),
            vec![case_id(1), case_id(1)],
            "structural case exhaustion",
        ),
        (
            choice(u8_scalar()),
            vec![case_id(1), case_id(3)],
            "names a case its declaration lacks",
        ),
    ] {
        let error = exhaust(shape, &cases).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn a_sum_input_of_one_case_is_in_it() {
    let single = DataSubjectShape {
        structural_type: StructuralTypeId::new(10).unwrap(),
        cases: vec![(
            case_id(8),
            vec![(field_id(6), DataFieldShape::Scalar(u8_scalar()))],
        )],
    };
    exhaust(single.clone(), &[case_id(8)]).unwrap();
    let error = exhaust(single, &[case_id(1)]).unwrap_err();
    assert!(
        error.contains("names a case its declaration lacks"),
        "{error}"
    );
}

#[test]
fn a_case_exhaustion_needs_its_sum_declaration() {
    let goal = disjunction([is_case(1, case_id(1)), is_case(1, case_id(2))]);
    let proof = proof_of(goal.clone(), ProofRule::StructuralCaseExhaustion);
    let context = PropositionContext::from_value_types_and_places(
        [],
        [(place_id(1), StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let shown = format!(
        "{:?}",
        accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap_err()
    );
    assert!(
        shown.contains("a case exhaustion of other than a theorem's sum input"),
        "{shown}"
    );
}
