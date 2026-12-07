use super::*;
use crate::{
    AcceptedProofRule, MathematicalCoreDecision, ProofNode, ProofRule, accept_certificate,
};
use semantic_vocabulary::{
    ContentPlaceVersion, PlaceId, PropositionContext, ScalarType, StructuralPlaceKind, ValueId,
};

#[path = "model.rs"]
mod model;

fn value(raw: u64, format: IeeeFloatFormat) -> ScalarTerm {
    ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::IeeeFloat(format))
}

fn widening(source: ScalarTerm, wide: ScalarTerm) -> Proposition {
    let convert = Normalization::new().unwrap().convert;
    Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(wide, convert, IeeeFloatFormat::Binary64, [source])
            .unwrap(),
    )
}

fn goal(source: ScalarTerm, through: IeeeFloatFormat) -> Proposition {
    Proposition::DeclarationIdentity(
        ClauseIdentity::float_conversion_roundtrip(source, through).unwrap(),
    )
}

fn certificate(goal: &Proposition, equations: &[Proposition]) -> ProofNode {
    ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::FloatMeaningNormalization(
            equations
                .iter()
                .enumerate()
                .map(|(index, equation)| ProofNode {
                    conclusion: equation.clone(),
                    rule: ProofRule::SemanticAxiom { index },
                })
                .collect(),
        ),
    }
}

fn context() -> PropositionContext {
    PropositionContext::from_value_types([
        (
            ValueId::new(1).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ),
        (
            ValueId::new(2).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ),
        (
            ValueId::new(3).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ),
    ])
    .unwrap()
}

fn literal_equality(left: IeeeFloatValue, right: IeeeFloatValue) -> Proposition {
    let projection = |value: IeeeFloatValue| {
        let operation = match value.format() {
            IeeeFloatFormat::Binary32 => {
                numerics::float_projection::FloatProjectionOperation::Meaning32
            }
            IeeeFloatFormat::Binary64 => {
                numerics::float_projection::FloatProjectionOperation::Meaning64
            }
        };
        FloatMeaningClauseValue::Projection {
            source: ScalarTerm::IeeeFloatLiteral(value),
            contract: operation.contract_identity(),
        }
    };
    Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(
        vec![projection(left), projection(right)],
        0,
        1,
    ))
}

#[test]
fn meaning_identity_chains_need_only_the_assumptions_of_the_cited_equations() {
    let format = IeeeFloatFormat::Binary32;
    let context = PropositionContext::from_value_types(
        (1..=6).map(|n| (ValueId::new(n).unwrap(), ScalarType::IeeeFloat(format))),
    )
    .unwrap();
    let equation = |a, b| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_projection_equality(value(a, format), value(b, format)).unwrap(),
        )
    };
    // Unordered, mixed orientations, with a cycle at 2-3-6.
    let equations = [
        equation(5, 4),
        equation(2, 6),
        equation(1, 2),
        equation(3, 2),
        equation(6, 3),
        equation(3, 4),
    ];
    let closure = |goal: &Proposition, proof: &ProofNode| {
        let accepted = accept_certificate(&context, goal, &[], &equations, proof).unwrap();
        let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
        receipt.assumption_closure
    };
    let cited = closure(
        &equations[0],
        &ProofNode {
            conclusion: equations[0].clone(),
            rule: ProofRule::SemanticAxiom { index: 0 },
        },
    );
    for goal in [
        equation(1, 1),
        equation(4, 5),
        equation(1, 5),
        equation(5, 1),
    ] {
        assert_eq!(closure(&goal, &certificate(&goal, &equations)), cited);
    }
    let goal = equation(1, 5);
    let disconnected = &equations[..5];
    assert!(
        accept_certificate(
            &context,
            &goal,
            &[],
            disconnected,
            &certificate(&goal, disconnected)
        )
        .is_err()
    );
}

fn assert_cited_closure(context: &PropositionContext, goal: &Proposition, facts: &[Proposition]) {
    let receipt = |goal: &Proposition, facts: &[Proposition], node: &ProofNode| {
        let certificate = accept_certificate(context, goal, &[], facts, node).unwrap();
        let MathematicalCoreDecision::Judged(receipt) = certificate.mathematical_core;
        receipt.assumption_closure
    };
    let mut cited = facts.to_vec();
    cited.push(goal.clone());
    let direct = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::SemanticAxiom { index: facts.len() },
    };
    assert_eq!(
        receipt(goal, facts, &certificate(goal, facts)),
        receipt(goal, &cited, &direct),
    );
}

#[test]
fn meaning_applications_use_only_the_cited_equalities() {
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind::Meaning};

    let format = IeeeFloatFormat::Binary32;
    let context = PropositionContext::from_value_types(
        (1..=5).map(|id| (ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format))),
    )
    .unwrap();
    let minimum = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "minimum",
        &[Meaning, Meaning],
        Meaning,
    )
    .unwrap()
    .contract_identity();
    let result_is_minimum = |left, right| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                value(1, format),
                minimum,
                format,
                [value(left, format), value(right, format)],
            )
            .unwrap(),
        )
    };
    let equal = |left, right| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_projection_equality(value(left, format), value(right, format))
                .unwrap(),
        )
    };
    let goal = result_is_minimum(3, 5);
    let facts = [result_is_minimum(2, 4), equal(3, 2), equal(4, 5)];
    assert_cited_closure(&context, &goal, &facts);
    for omitted in 0..facts.len() {
        let remaining: Vec<_> = facts
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != omitted)
            .map(|(_, fact)| fact.clone())
            .collect();
        assert!(
            accept_certificate(
                &context,
                &goal,
                &[],
                &remaining,
                &certificate(&goal, &remaining)
            )
            .is_err()
        );
    }
}

#[test]
fn meaning_application_transports_a_chain_at_the_value_limit() {
    use numerics::float_projection::FloatProjectionOperation;
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind::Meaning};
    use semantic_vocabulary::FloatMeaningSlot;

    let format = IeeeFloatFormat::Binary32;
    // Two application rows leave the remaining rows for distinct projections.
    let last = (VALUE_LIMIT - 2) as u64;
    let context = PropositionContext::from_value_types(
        (1..=last).map(|id| (ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format))),
    )
    .unwrap();
    let facts: Vec<_> = (1..last)
        .rev()
        .map(|id| {
            let (a, b) = if id % 2 == 0 {
                (id, id + 1)
            } else {
                (id + 1, id)
            };
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_projection_equality(value(a, format), value(b, format))
                    .unwrap(),
            )
        })
        .collect();
    let mut rows: Vec<_> = [1, last]
        .into_iter()
        .map(|id| FloatMeaningClauseValue::Projection {
            source: value(id, format),
            contract: FloatProjectionOperation::Meaning32.contract_identity(),
        })
        .collect();
    let minimum = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "minimum",
        &[Meaning, Meaning],
        Meaning,
    )
    .unwrap();
    for index in [0, 1] {
        rows.push(FloatMeaningClauseValue::Application {
            contract: minimum.contract_identity(),
            format,
            operands: [index, 0]
                .map(|i| FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(i)))
                .to_vec(),
        });
    }
    let goal = Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(rows, 2, 3));
    assert_cited_closure(&context, &goal, &facts);
}

#[test]
fn conversion_roundtrips_use_only_the_cited_inputs_and_results() {
    use IeeeFloatFormat::{Binary32, Binary64};
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };

    let context = PropositionContext::from_value_types(
        [(1, Binary32), (2, Binary64), (3, Binary32)]
            .into_iter()
            .map(|(id, format)| (ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format))),
    )
    .unwrap();
    let original = value(1, Binary32);
    let wide = value(2, Binary64);
    let returned = value(3, Binary32);
    let convert = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "convert",
        &[Format, Meaning],
        Meaning,
    )
    .unwrap()
    .contract_identity();
    let widened = widening(original.clone(), wide.clone());
    let narrowed = Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(returned.clone(), convert, Binary32, [wide.clone()])
            .unwrap(),
    );
    let same_source = Proposition::DeclarationIdentity(
        ClauseIdentity::float_projection_equality(original.clone(), returned).unwrap(),
    );
    let closure = |goal: &Proposition, facts: &[Proposition]| {
        let accepted =
            accept_certificate(&context, goal, &[], facts, &certificate(goal, facts)).unwrap();
        let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
        receipt.assumption_closure
    };
    // Each projected input or captured result contributes its source declaration.
    // The conversion functions and the cancellation theorem are kernel definitions.
    assert_eq!(closure(&goal(original, Binary64), &[]), 1);
    assert_eq!(
        closure(&goal(wide, Binary32), std::slice::from_ref(&widened)),
        2
    );
    assert_eq!(
        closure(&same_source, &[narrowed.clone(), widened.clone()]),
        3
    );
    for premise in [widened, narrowed] {
        let one = [premise];
        assert!(
            accept_certificate(
                &context,
                &same_source,
                &[],
                &one,
                &certificate(&same_source, &one)
            )
            .is_err()
        );
    }
}

#[test]
fn roundtrip_certificate_cites_only_the_live_equation_and_refuses_forged_children() {
    let narrow = value(1, IeeeFloatFormat::Binary32);
    let wide = value(2, IeeeFloatFormat::Binary64);
    let equation = widening(narrow, wide.clone());
    let desired = goal(wide.clone(), IeeeFloatFormat::Binary32);
    let proof = certificate(&desired, std::slice::from_ref(&equation));
    let axioms = [equation.clone(), Proposition::Truth];
    let accepted = accept_certificate(&context(), &desired, &[], &axioms, &proof).unwrap();
    assert_eq!(accepted.semantic_axioms.len(), 1);
    assert_eq!(accepted.semantic_axioms[0].index, 0);
    assert!(accepted.assumptions.is_empty());
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::FloatMeaningNormalization)
    );
    assert!(AcceptedProofRule::FloatMeaningNormalization.is_provisional());
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    let missing = certificate(&desired, &[]);
    assert!(accept_certificate(&context(), &desired, &[], &axioms, &missing).is_err());
    let mut forged = proof.clone();
    let ProofRule::FloatMeaningNormalization(children) = &mut forged.rule else {
        unreachable!()
    };
    children[0].rule = ProofRule::SemanticAxiom { index: 1 };
    assert!(accept_certificate(&context(), &desired, &[], &axioms, &forged).is_err());
    let mut unrelated = proof.clone();
    unrelated.conclusion = goal(
        value(3, IeeeFloatFormat::Binary64),
        IeeeFloatFormat::Binary32,
    );
    assert!(
        accept_certificate(&context(), &unrelated.conclusion, &[], &axioms, &unrelated).is_err()
    );
    let arbitrary_wide = widening(value(3, IeeeFloatFormat::Binary64), wide);
    assert!(
        accept_certificate(
            &context(),
            &desired,
            &[],
            std::slice::from_ref(&arbitrary_wide),
            &certificate(&desired, std::slice::from_ref(&arbitrary_wide))
        )
        .is_err()
    );
    let wrong_type = goal(
        value(2, IeeeFloatFormat::Binary32),
        IeeeFloatFormat::Binary64,
    );
    assert!(
        accept_certificate(
            &context(),
            &wrong_type,
            &[],
            &[],
            &certificate(&wrong_type, &[])
        )
        .is_err()
    );
    let mut wrong_catalog = equation;
    let Proposition::DeclarationIdentity(clause) = &mut wrong_catalog else {
        unreachable!()
    };
    for row in clause.float_meaning_rows_mut() {
        if let FloatMeaningClauseValue::Application { contract, .. } = row {
            contract.commitment[0] ^= 1;
        }
    }
    assert!(check_float_meaning_normalization(&desired, [&wrong_catalog]).is_err());
}

#[test]
fn meaning_normalization_keeps_storage_versions_and_ieee_relations_separate() {
    let root = PlaceId::new(1).unwrap();
    let field = |version| ScalarTerm::IeeeFloatField {
        version,
        root,
        path: Vec::new(),
        format: IeeeFloatFormat::Binary64,
    };
    let current = field(ContentPlaceVersion::Current);
    let entry = field(ContentPlaceVersion::Entry);
    let equation = widening(value(1, IeeeFloatFormat::Binary32), current.clone());
    let context = PropositionContext::from_value_types_and_places(
        [(
            ValueId::new(1).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        )],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let current_goal = goal(current, IeeeFloatFormat::Binary32);
    assert!(
        accept_certificate(
            &context,
            &current_goal,
            &[],
            std::slice::from_ref(&equation),
            &certificate(&current_goal, std::slice::from_ref(&equation))
        )
        .is_ok()
    );
    let entry_goal = goal(entry, IeeeFloatFormat::Binary32);
    assert!(
        accept_certificate(
            &context,
            &entry_goal,
            &[],
            std::slice::from_ref(&equation),
            &certificate(&entry_goal, std::slice::from_ref(&equation))
        )
        .is_err()
    );

    // The exact source value is finite and in f32's range, but loses 2^-30.
    let lossy = goal(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3ff8_0000_0040_0000)),
        IeeeFloatFormat::Binary32,
    );
    assert!(
        accept_certificate(
            &PropositionContext::default(),
            &lossy,
            &[],
            &[],
            &certificate(&lossy, &[])
        )
        .is_err()
    );
    let exact = goal(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3ff8_0000_0000_0000)),
        IeeeFloatFormat::Binary32,
    );
    assert!(
        accept_certificate(
            &PropositionContext::default(),
            &exact,
            &[],
            &[],
            &certificate(&exact, &[])
        )
        .is_ok()
    );
    let ieee = Proposition::ScalarIeeeFloatComparison {
        kind: semantic_vocabulary::IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary64,
        left: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0)),
        right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1 << 63)),
    };
    assert!(check_float_meaning_normalization(&exact, [&ieee]).is_err());
    let raw = Proposition::Equal(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0)),
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1 << 63)),
    );
    assert!(check_float_meaning_normalization(&exact, [&raw]).is_err());
    let different_zeros = literal_equality(
        IeeeFloatValue::Binary64(0),
        IeeeFloatValue::Binary64(1 << 63),
    );
    assert!(
        accept_certificate(
            &PropositionContext::default(),
            &different_zeros,
            &[],
            &[],
            &certificate(&different_zeros, &[])
        )
        .is_err()
    );
    for (left, right) in [
        (
            IeeeFloatValue::Binary32(0x7f80_0001),
            IeeeFloatValue::Binary32(0xffc0_0042),
        ),
        (
            IeeeFloatValue::Binary64(0x7ff0_0000_0000_0001),
            IeeeFloatValue::Binary64(0xfff8_0000_0000_0003),
        ),
    ] {
        let nan_meanings = literal_equality(left, right);
        let accepted = accept_certificate(
            &PropositionContext::default(),
            &nan_meanings,
            &[],
            &[],
            &certificate(&nan_meanings, &[]),
        )
        .unwrap();
        let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
        assert_eq!(receipt.assumption_closure, 0);
    }
    let nan_equal = Proposition::ScalarIeeeFloatComparison {
        kind: semantic_vocabulary::IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary64,
        left: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001)),
        right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001)),
    };
    assert!(
        accept_certificate(
            &PropositionContext::default(),
            &nan_equal,
            &[],
            &[],
            &certificate(&nan_equal, &[])
        )
        .is_err()
    );
}

#[test]
fn normalization_budget_never_publishes_a_partial_success() {
    let wide = value(2, IeeeFloatFormat::Binary64);
    let equation = widening(value(1, IeeeFloatFormat::Binary32), wide.clone());
    let desired = goal(wide, IeeeFloatFormat::Binary32);
    assert_eq!(
        check_float_meaning_normalization(&desired, std::iter::repeat_n(&equation, WORK_LIMIT)),
        Err(FloatMeaningNormalizationError::WorkLimit)
    );
}

#[test]
fn integer_operands_keep_unknown_value_identity_and_exact_carriers() {
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::IntegerType;

    let signed32 = IntegerType::from_fixed(FixedInteger::signed(32)).unwrap();
    let signed64 = IntegerType::from_fixed(FixedInteger::signed(64)).unwrap();
    let unsigned32 = IntegerType::from_fixed(FixedInteger::unsigned(32)).unwrap();
    let input =
        |raw, carrier| ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Integer(carrier));
    let equation = |source: ScalarTerm, carrier| {
        use FloatSemanticValueKind::{Format, Integer, Meaning};
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "from_integer",
            &[Format, Integer(carrier)],
            Meaning,
        )
        .unwrap();
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                value(2, IeeeFloatFormat::Binary64),
                operation.contract_identity(),
                IeeeFloatFormat::Binary64,
                [source],
            )
            .unwrap(),
        )
    };
    let premise = equation(input(1, signed32), FixedInteger::signed(32));
    assert!(check_float_meaning_normalization(&premise, [&premise]).is_ok());
    for (different, carrier) in [
        (input(3, signed32), FixedInteger::signed(32)),
        (input(1, signed64), FixedInteger::signed(64)),
        (input(1, unsigned32), FixedInteger::unsigned(32)),
    ] {
        assert_eq!(
            check_float_meaning_normalization(&equation(different, carrier), [&premise]),
            Err(FloatMeaningNormalizationError::NotEstablished),
        );
    }
    let mut forged = premise.clone();
    let Proposition::DeclarationIdentity(clause) = &mut forged else {
        unreachable!()
    };
    for row in clause.float_meaning_rows_mut() {
        if let FloatMeaningClauseValue::Application { operands, .. } = row {
            operands[1] = FloatMeaningClauseOperand::Integer(input(1, unsigned32));
        }
    }
    assert_eq!(
        check_float_meaning_normalization(&forged, [&premise]),
        Err(FloatMeaningNormalizationError::Malformed(
            "float meaning application changes its integer carrier"
        )),
    );
}

#[test]
fn closed_float_conversions_compute_without_an_assumed_rule() {
    use IeeeFloatValue::{Binary32, Binary64};

    let convert = Normalization::new().unwrap().convert;
    let context = PropositionContext::default();
    // The two adjacent binary64 inputs straddle a tie at the even binary32 result.
    let cases = [
        (
            Binary64(0x3ff0_0000_1000_0000),
            Binary32(0x3f80_0000),
            Binary32(0x3f80_0001),
        ),
        (
            Binary64(0x3ff0_0000_1000_0001),
            Binary32(0x3f80_0001),
            Binary32(0x3f80_0000),
        ),
        (Binary32(1), Binary64(0x36a0_0000_0000_0000), Binary64(0)),
        (
            Binary32(0x8000_0000),
            Binary64(0x8000_0000_0000_0000),
            Binary64(0),
        ),
        (
            Binary64(0xfff8_0000_0000_0042),
            Binary32(0x7fc0_0001),
            Binary32(0),
        ),
    ];
    for (input, expected, wrong) in cases {
        let equation = |output: IeeeFloatValue| {
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_result_equation(
                    ScalarTerm::IeeeFloatLiteral(output),
                    convert,
                    output.format(),
                    [ScalarTerm::IeeeFloatLiteral(input)],
                )
                .unwrap(),
            )
        };
        let goal = equation(expected);
        let accepted =
            accept_certificate(&context, &goal, &[], &[], &certificate(&goal, &[])).unwrap();
        let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
        assert_eq!(receipt.assumption_closure, 0);
        let changed = equation(wrong);
        assert!(matches!(
            accept_certificate(&context, &changed, &[], &[], &certificate(&changed, &[])),
            Err(crate::ProofError::FloatMeaningNormalization(_))
        ));
    }
}

#[test]
fn integer_literals_use_the_existing_closed_catalog_without_equating_other_values() {
    use FloatSemanticValueKind::{Format, Integer, Meaning};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerType, IntegerValue};

    let carrier = FixedInteger::signed(32);
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[Format, Integer(carrier)],
        Meaning,
    )
    .unwrap();
    let equation = |integer| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1.0_f64.to_bits())),
                operation.contract_identity(),
                IeeeFloatFormat::Binary64,
                [ScalarTerm::Integer {
                    scalar_type: IntegerType::from_fixed(carrier).unwrap(),
                    value: IntegerValue::Signed(integer),
                }],
            )
            .unwrap(),
        )
    };
    assert!(check_float_meaning_normalization(&equation(1), []).is_ok());
    assert_eq!(
        check_float_meaning_normalization(&equation(2), []),
        Err(FloatMeaningNormalizationError::NotEstablished),
    );
}

#[test]
fn integer_operand_path_exhaustion_refuses_even_a_cited_equation() {
    use FloatSemanticValueKind::{Format, Integer, Meaning};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{CanonicalStructuralPathSegment, IntegerType};

    let carrier = FixedInteger::signed(32);
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[Format, Integer(carrier)],
        Meaning,
    )
    .unwrap();
    let clause = ClauseIdentity::float_result_equation(
        value(2, IeeeFloatFormat::Binary64),
        operation.contract_identity(),
        IeeeFloatFormat::Binary64,
        [ScalarTerm::integer_field_path(
            PlaceId::new(1).unwrap(),
            vec![CanonicalStructuralPathSegment::FixedIndex(0); WORK_LIMIT],
            IntegerType::from_fixed(carrier).unwrap(),
        )],
    )
    .unwrap();
    clause.validate().unwrap();
    let equation = Proposition::DeclarationIdentity(clause);
    assert_eq!(
        check_float_meaning_normalization(&equation, [&equation]),
        Err(FloatMeaningNormalizationError::WorkLimit),
    );
}

#[test]
fn normalization_matches_independent_exhaustive_miniature_arithmetic() {
    let narrow = model::NARROW;
    let wide = model::WIDE;
    assert!(narrow.embeds_into(wide));
    let mut count = 0;
    for bits in narrow.encodings() {
        let original = narrow.decode(bits);
        assert_eq!(
            narrow.roundtrip(wide, bits),
            original,
            "mini encoding {bits}"
        );
        if let model::Meaning::Finite(_) = original {
            assert!(
                wide.encodings()
                    .any(|candidate| wide.decode(candidate) == original),
                "embedding must be exact before any rounding"
            );
        }
        let source = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(
            u32::try_from(narrow.binary_bits(bits, 23, 8, 127)).unwrap(),
        ));
        let wide_value = value(2, IeeeFloatFormat::Binary64);
        let equation = widening(source, wide_value.clone());
        let desired = goal(wide_value, IeeeFloatFormat::Binary32);
        accept_certificate(
            &context(),
            &desired,
            &[],
            std::slice::from_ref(&equation),
            &certificate(&desired, std::slice::from_ref(&equation)),
        )
        .unwrap();
        count += 1;
    }
    assert_eq!(count, 32);
    for deficient in [
        model::Format {
            precision: 2,
            ..wide
        },
        model::Format {
            precision: 4,
            exponent_bits: 2,
            bias: 2,
        },
        model::Format {
            precision: 4,
            exponent_bits: 2,
            bias: -1,
        },
    ] {
        assert!(!narrow.embeds_into(deficient));
        assert!(
            narrow
                .encodings()
                .any(|bits| narrow.roundtrip(deficient, bits) != narrow.decode(bits)),
            "each omitted precision/exponent/quantum condition has a computed counterexample"
        );
    }
    assert!(!IeeeFloatFormat::Binary64.can_exactly_widen_to(IeeeFloatFormat::Binary32));
}

#[test]
fn multiply_then_add_matches_separate_multiply_and_add_but_not_fused_multiply_add() {
    use FloatSemanticValueKind::{Format, Meaning};
    let op = |name: &str, params: &[FloatSemanticValueKind]| {
        FloatSemanticOperation::from_source_identity("FloatSemantics", name, params, Meaning)
            .unwrap()
            .contract_identity()
    };
    let multiply = op("multiply", &[Format, Meaning, Meaning]);
    let add = op("add", &[Format, Meaning, Meaning]);
    let multiply_then_add = op("multiply_then_add", &[Format, Meaning, Meaning, Meaning]);
    let fused_multiply_add = op("fused_multiply_add", &[Format, Meaning, Meaning, Meaning]);

    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let left = value(1, format);
        let right = value(2, format);
        let addend = value(3, format);
        let product = value(4, format);
        let sum = value(5, format);

        let eq_mul = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                product.clone(),
                multiply,
                format,
                [left.clone(), right.clone()],
            )
            .unwrap(),
        );
        let eq_add = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                sum.clone(),
                add,
                format,
                [product.clone(), addend.clone()],
            )
            .unwrap(),
        );
        let goal_mta = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                sum.clone(),
                multiply_then_add,
                format,
                [left.clone(), right.clone(), addend.clone()],
            )
            .unwrap(),
        );
        let goal_fma = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                sum.clone(),
                fused_multiply_add,
                format,
                [left, right, addend],
            )
            .unwrap(),
        );
        assert_eq!(
            check_float_meaning_normalization(&goal_mta, [&eq_mul, &eq_add]),
            Ok(())
        );
        // Separate rounding must never satisfy fused_multiply_add!
        assert_eq!(
            check_float_meaning_normalization(&goal_fma, [&eq_mul, &eq_add]),
            Err(FloatMeaningNormalizationError::NotEstablished)
        );
    }
}

#[test]
fn ieee_comparisons_transport_proved_meanings_without_equating_raw_values() {
    use crate::PrimitiveJudgment;
    use semantic_vocabulary::IeeeFloatComparisonKind::{Equal, NotEqual};
    use std::sync::Arc;

    for (format, nan, minus_zero, plus_zero) in [
        (
            IeeeFloatFormat::Binary32,
            IeeeFloatValue::Binary32(0x7fc0_0042),
            IeeeFloatValue::Binary32(1 << 31),
            IeeeFloatValue::Binary32(0),
        ),
        (
            IeeeFloatFormat::Binary64,
            IeeeFloatValue::Binary64(0x7ff8_0000_0000_0042),
            IeeeFloatValue::Binary64(1 << 63),
            IeeeFloatValue::Binary64(0),
        ),
    ] {
        let x = value(1, format);
        let context =
            PropositionContext::from_value_types([(ValueId::new(1).unwrap(), x.scalar_type())])
                .unwrap();
        for (source, other, kind) in [(nan, nan, NotEqual), (minus_zero, plus_zero, Equal)] {
            let source = ScalarTerm::IeeeFloatLiteral(source);
            let other = ScalarTerm::IeeeFloatLiteral(other);
            let comparison = |kind, left: ScalarTerm| {
                let mut left = left;
                let mut right = other.clone();
                if left > right {
                    std::mem::swap(&mut left, &mut right);
                }
                Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left,
                    right,
                }
            };
            let equation = Proposition::DeclarationIdentity(
                ClauseIdentity::float_projection_equality(x.clone(), source.clone()).unwrap(),
            );
            let make_proof = |conclusion| ProofNode {
                conclusion,
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: equation.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
            let goal = comparison(kind, x.clone());
            let proof = make_proof(goal.clone());
            let axioms = std::slice::from_ref(&equation);
            let accepted = accept_certificate(&context, &goal, &[], axioms, &proof).unwrap();
            assert!(matches!(
                accepted.mathematical_core,
                MathematicalCoreDecision::Judged(_)
            ));
            assert!(accept_certificate(&context, &goal, &[], &[], &proof).is_err());
            for wrong in [
                comparison(kind.negated(), x.clone()),
                Proposition::Equal(x.clone(), source.clone()),
            ] {
                assert!(
                    accept_certificate(&context, &wrong, &[], axioms, &make_proof(wrong.clone()))
                        .is_err()
                );
            }
        }
    }
}
