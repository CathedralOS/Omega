// Congruence, widening-roundtrip, catalog-evaluation, and miniature-oracle tests for float meaning normalization.

use std::slice::from_ref;

use super::*;
use crate::test_dsl::{
    assert_closure_has_no_pi, axiom_arc, axiom_arcs, float_var, int_var, proof_of, prop_eq,
    signed_lit, signed_type, transport_proof, truth_proof, typed_context, unsigned_lit,
    unsigned_type, value_id,
};
use crate::{
    AcceptedProofRule, MathematicalCoreDecision, ProofNode, ProofRule, accept_proof_evidence,
};
use numerics::float_projection::FloatProjectionOperation;
use numerics::float_semantics::FloatSemanticValueKind::{Format, Integer, Meaning};
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, FloatMeaningSlot, IeeeFloatComparisonKind,
    PlaceId, PropositionContext, ScalarType, StructuralPlaceKind,
};

#[path = "model.rs"]
mod model;

fn float_context(count: u64, format: IeeeFloatFormat) -> PropositionContext {
    PropositionContext::from_value_types(
        (1..=count).map(|raw| (value_id(raw), ScalarType::IeeeFloat(format))),
    )
    .unwrap()
}

fn float_op(name: &str, parameters: &[FloatSemanticValueKind]) -> FloatSemanticContractIdentity {
    FloatSemanticOperation::from_source_identity("FloatSemantics", name, parameters, Meaning)
        .unwrap()
        .contract_identity()
}

fn result_eq(
    result: ScalarTerm,
    contract: FloatSemanticContractIdentity,
    format: IeeeFloatFormat,
    arguments: impl IntoIterator<Item = ScalarTerm>,
) -> Proposition {
    Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(result, contract, format, arguments).unwrap(),
    )
}

fn proj_eq(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    Proposition::DeclarationIdentity(
        ClauseIdentity::float_projection_equality(left, right).unwrap(),
    )
}

fn widening(source: ScalarTerm, wide: ScalarTerm) -> Proposition {
    let convert = Normalization::new().unwrap().catalog.convert;
    result_eq(wide, convert, IeeeFloatFormat::Binary64, [source])
}

fn roundtrip_goal(source: ScalarTerm, through: IeeeFloatFormat) -> Proposition {
    Proposition::DeclarationIdentity(
        ClauseIdentity::float_conversion_roundtrip(source, through).unwrap(),
    )
}

fn proof_evidence(goal: &Proposition, equations: &[Proposition]) -> ProofNode {
    proof_of(
        goal.clone(),
        ProofRule::FloatMeaningNormalization(axiom_arcs(equations)),
    )
}

fn accept_norm(
    context: &PropositionContext,
    goal: &Proposition,
    equations: &[Proposition],
) -> Result<crate::ProofEvidenceAcceptance, crate::ProofError> {
    accept_proof_evidence(
        context,
        goal,
        &[],
        equations,
        &proof_evidence(goal, equations),
    )
}

fn closure_count(
    context: &PropositionContext,
    goal: &Proposition,
    equations: &[Proposition],
) -> u32 {
    let accepted = accept_norm(context, goal, equations).unwrap();
    let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
    receipt.assumption_closure
}

fn default_mixed_context() -> PropositionContext {
    typed_context(&[
        (1, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        (2, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        (3, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
    ])
}

fn literal_equality(left: IeeeFloatValue, right: IeeeFloatValue) -> Proposition {
    let projection = |value: IeeeFloatValue| {
        let operation = match value.format() {
            IeeeFloatFormat::Binary32 => FloatProjectionOperation::Meaning32,
            IeeeFloatFormat::Binary64 => FloatProjectionOperation::Meaning64,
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

fn assert_cited_closure(context: &PropositionContext, goal: &Proposition, facts: &[Proposition]) {
    let mut cited = facts.to_vec();
    cited.push(goal.clone());
    let direct = proof_of(
        goal.clone(),
        ProofRule::SemanticAxiom { index: facts.len() },
    );
    let direct_accepted = accept_proof_evidence(context, goal, &[], &cited, &direct).unwrap();
    let MathematicalCoreDecision::Judged(direct_receipt) = direct_accepted.mathematical_core;
    assert_eq!(
        closure_count(context, goal, facts),
        direct_receipt.assumption_closure
    );
}

#[test]
fn meaning_identity_chains_need_only_the_assumptions_of_the_cited_equations() {
    let format = IeeeFloatFormat::Binary32;
    let context = float_context(6, format);
    let equation = |left, right| proj_eq(float_var(left, format), float_var(right, format));
    // Unordered, mixed orientations, with a cycle at 2-3-6.
    let equations = [
        equation(5, 4),
        equation(2, 6),
        equation(1, 2),
        equation(3, 2),
        equation(6, 3),
        equation(3, 4),
    ];
    let direct = proof_of(equations[0].clone(), ProofRule::SemanticAxiom { index: 0 });
    let accepted =
        accept_proof_evidence(&context, &equations[0], &[], &equations, &direct).unwrap();
    let MathematicalCoreDecision::Judged(cited_receipt) = accepted.mathematical_core;
    for goal in [
        equation(1, 1),
        equation(4, 5),
        equation(1, 5),
        equation(5, 1),
    ] {
        assert_eq!(
            closure_count(&context, &goal, &equations),
            cited_receipt.assumption_closure
        );
    }
    assert!(accept_norm(&context, &equation(1, 5), &equations[..5]).is_err());
}

#[test]
fn meaning_applications_use_only_the_cited_equalities() {
    let format = IeeeFloatFormat::Binary32;
    let context = float_context(5, format);
    let minimum = float_op("minimum", &[Meaning, Meaning]);
    let result_is_minimum = |left, right| {
        result_eq(
            float_var(1, format),
            minimum,
            format,
            [float_var(left, format), float_var(right, format)],
        )
    };
    let equal = |left, right| proj_eq(float_var(left, format), float_var(right, format));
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
        assert!(accept_norm(&context, &goal, &remaining).is_err());
    }
}

#[test]
fn meaning_application_transports_a_chain_at_the_value_limit() {
    let format = IeeeFloatFormat::Binary32;
    // Two application rows leave the remaining rows for distinct projections.
    let last = (VALUE_LIMIT - 2) as u64;
    let context = float_context(last, format);
    let facts: Vec<_> = (1..last)
        .rev()
        .map(|raw| {
            let (left, right) = if raw % 2 == 0 {
                (raw, raw + 1)
            } else {
                (raw + 1, raw)
            };
            proj_eq(float_var(left, format), float_var(right, format))
        })
        .collect();
    let mut rows: Vec<_> = [1, last]
        .into_iter()
        .map(|raw| FloatMeaningClauseValue::Projection {
            source: float_var(raw, format),
            contract: FloatProjectionOperation::Meaning32.contract_identity(),
        })
        .collect();
    let minimum = float_op("minimum", &[Meaning, Meaning]);
    for index in [0, 1] {
        rows.push(FloatMeaningClauseValue::Application {
            contract: minimum,
            format,
            operands: [index, 0]
                .map(|slot| FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(slot)))
                .to_vec(),
        });
    }
    let goal = Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(rows, 2, 3));
    assert_cited_closure(&context, &goal, &facts);
}

#[test]
fn conversion_roundtrips_use_only_the_cited_inputs_and_results() {
    use IeeeFloatFormat::{Binary32, Binary64};

    let context = typed_context(&[
        (1, ScalarType::IeeeFloat(Binary32)),
        (2, ScalarType::IeeeFloat(Binary64)),
        (3, ScalarType::IeeeFloat(Binary32)),
    ]);
    let original = float_var(1, Binary32);
    let wide = float_var(2, Binary64);
    let returned = float_var(3, Binary32);
    let convert = float_op("convert", &[Format, Meaning]);
    let widened = widening(original.clone(), wide.clone());
    let narrowed = result_eq(returned.clone(), convert, Binary32, [wide.clone()]);
    let same_source = proj_eq(original.clone(), returned);
    // Each projected input or captured result contributes its source declaration.
    // The conversion functions and the cancellation theorem are kernel definitions.
    assert_eq!(
        closure_count(&context, &roundtrip_goal(original, Binary64), &[]),
        1
    );
    assert_eq!(
        closure_count(
            &context,
            &roundtrip_goal(wide, Binary32),
            from_ref(&widened)
        ),
        2
    );
    assert_eq!(
        closure_count(&context, &same_source, &[narrowed.clone(), widened.clone()]),
        3
    );
    for premise in [widened, narrowed] {
        assert!(accept_norm(&context, &same_source, &[premise]).is_err());
    }
}

#[test]
fn roundtrip_proof_evidence_cites_only_the_live_equation_and_refuses_forged_children() {
    let context = default_mixed_context();
    let narrow = float_var(1, IeeeFloatFormat::Binary32);
    let wide = float_var(2, IeeeFloatFormat::Binary64);
    let equation = widening(narrow, wide.clone());
    let desired = roundtrip_goal(wide.clone(), IeeeFloatFormat::Binary32);
    let proof = proof_evidence(&desired, from_ref(&equation));
    let axioms = [equation.clone(), Proposition::Truth];
    let accepted = accept_proof_evidence(&context, &desired, &[], &axioms, &proof).unwrap();
    assert_eq!(accepted.semantic_axioms.len(), 1);
    assert_eq!(accepted.semantic_axioms[0].index, 0);
    assert!(accepted.assumptions.is_empty());
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::FloatMeaningNormalization)
    );
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    assert!(
        accept_proof_evidence(
            &context,
            &desired,
            &[],
            &axioms,
            &proof_evidence(&desired, &[])
        )
        .is_err()
    );

    let mut forged = proof.clone();
    let ProofRule::FloatMeaningNormalization(children) = &mut forged.rule else {
        unreachable!()
    };
    std::sync::Arc::make_mut(&mut children[0]).rule = ProofRule::SemanticAxiom { index: 1 };
    assert!(accept_proof_evidence(&context, &desired, &[], &axioms, &forged).is_err());

    let mut unrelated = proof;
    unrelated.conclusion = roundtrip_goal(
        float_var(3, IeeeFloatFormat::Binary64),
        IeeeFloatFormat::Binary32,
    );
    assert!(
        accept_proof_evidence(&context, &unrelated.conclusion, &[], &axioms, &unrelated).is_err()
    );

    let arbitrary_wide = widening(float_var(3, IeeeFloatFormat::Binary64), wide);
    assert!(accept_norm(&context, &desired, from_ref(&arbitrary_wide)).is_err());

    let wrong_type = roundtrip_goal(
        float_var(2, IeeeFloatFormat::Binary32),
        IeeeFloatFormat::Binary64,
    );
    assert!(accept_norm(&context, &wrong_type, &[]).is_err());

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
    let equation = widening(float_var(1, IeeeFloatFormat::Binary32), current.clone());
    let context = PropositionContext::from_value_types_and_places(
        [(
            value_id(1),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        )],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let empty = PropositionContext::default();
    assert!(
        accept_norm(
            &context,
            &roundtrip_goal(current, IeeeFloatFormat::Binary32),
            from_ref(&equation)
        )
        .is_ok()
    );
    assert!(
        accept_norm(
            &context,
            &roundtrip_goal(entry, IeeeFloatFormat::Binary32),
            from_ref(&equation)
        )
        .is_err()
    );

    // The exact source value is finite and in f32's range, but loses 2^-30.
    let lossy = roundtrip_goal(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3ff8_0000_0040_0000)),
        IeeeFloatFormat::Binary32,
    );
    assert!(accept_norm(&empty, &lossy, &[]).is_err());
    let exact = roundtrip_goal(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3ff8_0000_0000_0000)),
        IeeeFloatFormat::Binary32,
    );
    assert!(accept_norm(&empty, &exact, &[]).is_ok());

    let plus_zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0));
    let minus_zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1 << 63));
    let ieee = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary64,
        left: plus_zero.clone(),
        right: minus_zero.clone(),
    };
    assert!(check_float_meaning_normalization(&exact, [&ieee]).is_err());
    assert!(check_float_meaning_normalization(&exact, [&prop_eq(plus_zero, minus_zero)]).is_err());
    assert!(
        accept_norm(
            &empty,
            &literal_equality(
                IeeeFloatValue::Binary64(0),
                IeeeFloatValue::Binary64(1 << 63)
            ),
            &[],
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
        assert_eq!(
            closure_count(&empty, &literal_equality(left, right), &[]),
            0
        );
    }
    let nan = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001));
    let nan_equal = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary64,
        left: nan.clone(),
        right: nan,
    };
    assert!(accept_norm(&empty, &nan_equal, &[]).is_err());
}

#[test]
fn normalization_budget_never_publishes_a_partial_success() {
    let wide = float_var(2, IeeeFloatFormat::Binary64);
    let equation = widening(float_var(1, IeeeFloatFormat::Binary32), wide.clone());
    let desired = roundtrip_goal(wide, IeeeFloatFormat::Binary32);
    assert_eq!(
        check_float_meaning_normalization(&desired, std::iter::repeat_n(&equation, WORK_LIMIT)),
        Err(FloatMeaningNormalizationError::WorkLimit)
    );
}

#[test]
fn integer_operands_keep_unknown_value_identity_and_exact_carriers() {
    let signed32 = signed_type(32);
    let signed64 = signed_type(64);
    let unsigned32 = unsigned_type(32);
    let equation = |source: ScalarTerm, carrier| {
        result_eq(
            float_var(2, IeeeFloatFormat::Binary64),
            float_op("from_integer", &[Format, Integer(carrier)]),
            IeeeFloatFormat::Binary64,
            [source],
        )
    };
    let premise = equation(int_var(1, signed32), FixedInteger::signed(32));
    assert!(check_float_meaning_normalization(&premise, [&premise]).is_ok());
    for (different, carrier) in [
        (int_var(3, signed32), FixedInteger::signed(32)),
        (int_var(1, signed64), FixedInteger::signed(64)),
        (int_var(1, unsigned32), FixedInteger::unsigned(32)),
    ] {
        assert_eq!(
            check_float_meaning_normalization(&equation(different, carrier), [&premise]),
            Err(FloatMeaningNormalizationError::NotEstablished)
        );
    }
    let mut forged = premise.clone();
    let Proposition::DeclarationIdentity(clause) = &mut forged else {
        unreachable!()
    };
    for row in clause.float_meaning_rows_mut() {
        if let FloatMeaningClauseValue::Application { operands, .. } = row {
            operands[1] = FloatMeaningClauseOperand::Integer(int_var(1, unsigned32));
        }
    }
    assert_eq!(
        check_float_meaning_normalization(&forged, [&premise]),
        Err(FloatMeaningNormalizationError::Malformed(
            "float meaning application changes its integer carrier"
        ))
    );
}

#[test]
fn closed_float_conversions_compute_without_an_assumed_rule() {
    use IeeeFloatValue::{Binary32, Binary64};

    let convert = Normalization::new().unwrap().catalog.convert;
    let context = PropositionContext::default();
    // The two adjacent binary64 inputs straddle a tie at the even binary32 result.
    for (input, expected, wrong) in [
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
    ] {
        let equation = |output: IeeeFloatValue| {
            result_eq(
                ScalarTerm::IeeeFloatLiteral(output),
                convert,
                output.format(),
                [ScalarTerm::IeeeFloatLiteral(input)],
            )
        };
        assert_eq!(closure_count(&context, &equation(expected), &[]), 0);
        assert!(matches!(
            accept_norm(&context, &equation(wrong), &[]),
            Err(crate::ProofError::FloatMeaningNormalization(_))
        ));
    }
}

#[test]
fn integer_literals_use_the_existing_closed_catalog_without_equating_other_values() {
    let contract = float_op("from_integer", &[Format, Integer(FixedInteger::signed(32))]);
    let equation = |integer| {
        result_eq(
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1.0_f64.to_bits())),
            contract,
            IeeeFloatFormat::Binary64,
            [signed_lit(signed_type(32), integer)],
        )
    };
    assert!(check_float_meaning_normalization(&equation(1), []).is_ok());
    assert_eq!(
        check_float_meaning_normalization(&equation(2), []),
        Err(FloatMeaningNormalizationError::NotEstablished)
    );
}

#[test]
fn integer_operand_path_exhaustion_refuses_even_a_cited_equation() {
    let contract = float_op("from_integer", &[Format, Integer(FixedInteger::signed(32))]);
    let clause = ClauseIdentity::float_result_equation(
        float_var(2, IeeeFloatFormat::Binary64),
        contract,
        IeeeFloatFormat::Binary64,
        [ScalarTerm::integer_field_path(
            PlaceId::new(1).unwrap(),
            vec![CanonicalStructuralPathSegment::FixedIndex(0); WORK_LIMIT],
            signed_type(32),
        )],
    )
    .unwrap();
    clause.validate().unwrap();
    let equation = Proposition::DeclarationIdentity(clause);
    assert_eq!(
        check_float_meaning_normalization(&equation, [&equation]),
        Err(FloatMeaningNormalizationError::WorkLimit)
    );
}

#[test]
fn normalization_matches_independent_exhaustive_miniature_arithmetic() {
    let narrow = model::NARROW;
    let wide = model::WIDE;
    let context = default_mixed_context();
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
        let wide_value = float_var(2, IeeeFloatFormat::Binary64);
        let equation = widening(source, wide_value.clone());
        accept_norm(
            &context,
            &roundtrip_goal(wide_value, IeeeFloatFormat::Binary32),
            from_ref(&equation),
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
    let multiply = float_op("multiply", &[Format, Meaning, Meaning]);
    let add = float_op("add", &[Format, Meaning, Meaning]);
    let multiply_then_add = float_op("multiply_then_add", &[Format, Meaning, Meaning, Meaning]);
    let fused_multiply_add = float_op("fused_multiply_add", &[Format, Meaning, Meaning, Meaning]);

    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let [left, right, addend, product, sum] = [1, 2, 3, 4, 5].map(|raw| float_var(raw, format));
        let eq_mul = result_eq(
            product.clone(),
            multiply,
            format,
            [left.clone(), right.clone()],
        );
        let eq_add = result_eq(sum.clone(), add, format, [product, addend.clone()]);
        let goal_mta = result_eq(
            sum.clone(),
            multiply_then_add,
            format,
            [left.clone(), right.clone(), addend.clone()],
        );
        let goal_fma = result_eq(sum, fused_multiply_add, format, [left, right, addend]);
        assert_eq!(
            check_float_meaning_normalization(&goal_mta, [&eq_mul, &eq_add]),
            Ok(())
        );
        // Separate rounding must never satisfy fused_multiply_add!
        assert_eq!(
            check_float_meaning_normalization(&goal_fma, [&eq_mul, &eq_add]),
            Err(FloatMeaningNormalizationError::NotEstablished)
        );
        let context = float_context(5, format);
        let facts = [eq_mul, eq_add];
        // Only the 5 source float value declarations appear as assumptions — zero rule axioms.
        assert_eq!(closure_count(&context, &goal_mta, &facts), 5);
        assert!(accept_norm(&context, &goal_fma, &facts).is_err());
    }
}

#[test]
fn closed_float_operations_across_catalog_derive_with_zero_assumptions() {
    use IeeeFloatFormat::{Binary32, Binary64};
    use IeeeFloatValue::{Binary32 as F32, Binary64 as F64};

    let context = PropositionContext::default();
    let assert_closed = |contract,
                         format,
                         arguments: &[ScalarTerm],
                         expected: IeeeFloatValue,
                         wrong: IeeeFloatValue,
                         label: &str| {
        let eq = |result: IeeeFloatValue| {
            result_eq(
                ScalarTerm::IeeeFloatLiteral(result),
                contract,
                format,
                arguments.iter().cloned(),
            )
        };
        let good = eq(expected);
        let accepted = accept_norm(&context, &good, &[])
            .unwrap_or_else(|error| panic!("{label}: expected kernel acceptance, got {error:?}"));
        let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
        assert_eq!(
            receipt.assumption_closure, 0,
            "{label}: closed float operation must derive with zero kernel assumptions"
        );
        assert!(
            accept_norm(&context, &eq(wrong), &[]).is_err(),
            "{label}: wrong result must be rejected"
        );
    };

    let lit32 = |value: f32| ScalarTerm::IeeeFloatLiteral(F32(value.to_bits()));
    let lit64 = |value: f64| ScalarTerm::IeeeFloatLiteral(F64(value.to_bits()));
    let lit64_bits = |bits: u64| ScalarTerm::IeeeFloatLiteral(F64(bits));
    let unary = |name| float_op(name, &[Format, Meaning]);
    let binary = |name| float_op(name, &[Format, Meaning, Meaning]);
    let ternary = |name| float_op(name, &[Format, Meaning, Meaning, Meaning]);

    let one64 = lit64(1.0);
    let neg_one64 = lit64(-1.0);
    let tiny64 = lit64_bits(1);
    let next_up_one = F64(1.0_f64.to_bits() + 1);
    let next_down_one = F64(1.0_f64.to_bits() - 1);
    // FMA vs multiply_then_add on a non-double-rounding witness:
    // (1 + 2^-52) * (1 - 2^-52) - 1 = -2^-104 in FMA, +0.0 in multiply_then_add!
    let one_plus = lit64_bits(0x3ff0_0000_0000_0001);
    let one_minus = lit64(1.0_f64 - f64::from_bits(0x3cb0_0000_0000_0000));
    let fma_exact = f64::from_bits(0x3ff0_0000_0000_0001)
        .mul_add(1.0_f64 - f64::from_bits(0x3cb0_0000_0000_0000), -1.0_f64);
    let from_i32 = float_op("from_integer", &[Format, Integer(FixedInteger::signed(32))]);
    let from_i128 = float_op(
        "from_integer",
        &[Format, Integer(FixedInteger::signed(128))],
    );
    let from_u128 = float_op(
        "from_integer",
        &[Format, Integer(FixedInteger::unsigned(128))],
    );

    let cases: &[(
        _,
        IeeeFloatFormat,
        Vec<ScalarTerm>,
        IeeeFloatValue,
        IeeeFloatValue,
        &str,
    )] = &[
        (
            unary("negate"),
            Binary64,
            vec![lit64(0.0)],
            F64((-0.0_f64).to_bits()),
            F64(0.0_f64.to_bits()),
            "negate(+0.0)",
        ),
        (
            unary("negate"),
            Binary32,
            vec![lit32(-1.5)],
            F32(1.5_f32.to_bits()),
            F32((-1.5_f32).to_bits()),
            "negate(-1.5f32)",
        ),
        (
            float_op("minimum", &[Meaning, Meaning]),
            Binary64,
            vec![lit64(1.0), lit64(-2.0)],
            F64((-2.0_f64).to_bits()),
            F64(1.0_f64.to_bits()),
            "minimum(1.0, -2.0)",
        ),
        (
            float_op("maximum", &[Meaning, Meaning]),
            Binary64,
            vec![lit64(f64::NAN), lit64(1.0)],
            F64(1.0_f64.to_bits()),
            F64(0.0_f64.to_bits()),
            "maximum(NaN, 1.0)",
        ),
        (
            binary("add"),
            Binary64,
            vec![one64.clone(), neg_one64.clone()],
            F64(0.0_f64.to_bits()),
            F64((-0.0_f64).to_bits()),
            "add RNE(1,-1)=+0",
        ),
        (
            binary("add_toward_negative"),
            Binary64,
            vec![one64.clone(), neg_one64.clone()],
            F64((-0.0_f64).to_bits()),
            F64(0.0_f64.to_bits()),
            "add RTN(1,-1)=-0",
        ),
        (
            binary("add_toward_positive"),
            Binary64,
            vec![one64.clone(), tiny64.clone()],
            next_up_one,
            F64(1.0_f64.to_bits()),
            "add RTP(1,2^-1074)=nextup(1)",
        ),
        (
            binary("add_toward_zero"),
            Binary64,
            vec![lit64(f64::MAX), lit64(f64::MAX)],
            F64(f64::MAX.to_bits()),
            F64(f64::INFINITY.to_bits()),
            "add RTZ(MAX,MAX)=MAX",
        ),
        (
            binary("subtract"),
            Binary64,
            vec![one64.clone(), tiny64.clone()],
            F64(1.0_f64.to_bits()),
            next_down_one,
            "sub RNE(1,2^-1074)=1",
        ),
        (
            binary("subtract_toward_zero"),
            Binary64,
            vec![one64.clone(), tiny64.clone()],
            next_down_one,
            F64(1.0_f64.to_bits()),
            "sub RTZ(1,2^-1074)=nextdn(1)",
        ),
        (
            binary("subtract_toward_positive"),
            Binary64,
            vec![one64.clone(), tiny64.clone()],
            F64(1.0_f64.to_bits()),
            next_down_one,
            "sub RTP(1,2^-1074)=1",
        ),
        (
            binary("subtract_toward_negative"),
            Binary64,
            vec![one64.clone(), tiny64.clone()],
            next_down_one,
            F64(1.0_f64.to_bits()),
            "sub RTN(1,2^-1074)=nextdn(1)",
        ),
        (
            binary("multiply"),
            Binary32,
            vec![lit32(std::f32::consts::PI), lit32(std::f32::consts::E)],
            F32((std::f32::consts::PI * std::f32::consts::E).to_bits()),
            F32(0.0_f32.to_bits()),
            "mul RNE f32(pi,e)",
        ),
        (
            binary("multiply_toward_positive"),
            Binary64,
            vec![tiny64.clone(), tiny64.clone()],
            F64(1),
            F64(0),
            "mul RTP(tiny,tiny)=tiny",
        ),
        (
            binary("multiply_toward_zero"),
            Binary64,
            vec![tiny64.clone(), tiny64.clone()],
            F64(0),
            F64(1),
            "mul RTZ(tiny,tiny)=0",
        ),
        (
            binary("multiply_toward_negative"),
            Binary64,
            vec![lit64_bits(0x8000_0000_0000_0001), tiny64],
            F64(0x8000_0000_0000_0001),
            F64(0x8000_0000_0000_0000),
            "mul RTN(-tiny,tiny)=-tiny",
        ),
        (
            ternary("fused_multiply_add"),
            Binary64,
            vec![one_plus.clone(), one_minus.clone(), neg_one64.clone()],
            F64(fma_exact.to_bits()),
            F64(0.0_f64.to_bits()),
            "fma RNE((1+ulp)*(1-ulp)-1)",
        ),
        (
            ternary("multiply_then_add"),
            Binary64,
            vec![one_plus, one_minus, neg_one64.clone()],
            F64(0.0_f64.to_bits()),
            F64(fma_exact.to_bits()),
            "multiply_then_add RNE((1+ulp)*(1-ulp)-1)=+0",
        ),
        (
            ternary("fused_multiply_add_toward_negative"),
            Binary64,
            vec![one64.clone(), one64.clone(), neg_one64.clone()],
            F64((-0.0_f64).to_bits()),
            F64(0.0_f64.to_bits()),
            "fma RTN(1*1 - 1)=-0",
        ),
        (
            binary("divide"),
            Binary64,
            vec![one64.clone(), lit64(3.0)],
            F64((1.0_f64 / 3.0_f64).to_bits()),
            F64((1.0_f64 / 3.0_f64).to_bits() + 1),
            "div RNE f64(1,3)",
        ),
        (
            binary("divide_toward_positive"),
            Binary64,
            vec![one64.clone(), lit64(3.0)],
            F64((1.0_f64 / 3.0_f64).to_bits() + 1),
            F64((1.0_f64 / 3.0_f64).to_bits()),
            "div RTP f64(1,3)",
        ),
        (
            binary("divide"),
            Binary32,
            vec![lit32(-1.0), lit32(3.0)],
            F32((-1.0_f32 / 3.0_f32).to_bits()),
            F32((1.0_f32 / 3.0_f32).to_bits()),
            "div RNE f32(-1,3)",
        ),
        (
            binary("divide"),
            Binary64,
            vec![one64, lit64(-0.0)],
            F64(f64::NEG_INFINITY.to_bits()),
            F64(f64::INFINITY.to_bits()),
            "div f64(1,-0)=-Inf",
        ),
        (
            unary("square_root"),
            Binary64,
            vec![lit64(2.0)],
            F64(2.0_f64.sqrt().to_bits()),
            F64(2.0_f64.sqrt().to_bits() - 1),
            "sqrt RNE f64(2)",
        ),
        (
            unary("square_root_toward_negative"),
            Binary64,
            vec![lit64(2.0)],
            F64(2.0_f64.sqrt().to_bits() - 1),
            F64(2.0_f64.sqrt().to_bits()),
            "sqrt RTN f64(2)",
        ),
        (
            unary("square_root"),
            Binary32,
            vec![lit32(2.0)],
            F32(2.0_f32.sqrt().to_bits()),
            F32(2.0_f32.sqrt().to_bits() + 1),
            "sqrt RNE f32(2)",
        ),
        (
            unary("square_root"),
            Binary64,
            vec![lit64(-0.0)],
            F64((-0.0_f64).to_bits()),
            F64(0.0_f64.to_bits()),
            "sqrt f64(-0)=-0",
        ),
        (
            unary("square_root"),
            Binary64,
            vec![neg_one64],
            F64(f64::NAN.to_bits()),
            F64(0.0_f64.to_bits()),
            "sqrt f64(-1)=NaN",
        ),
        (
            from_i32,
            Binary64,
            vec![signed_lit(signed_type(32), 0)],
            F64(0.0_f64.to_bits()),
            F64((-0.0_f64).to_bits()),
            "from_integer(0)=+0",
        ),
        (
            from_i32,
            Binary32,
            vec![signed_lit(signed_type(32), (1 << 24) + 1)],
            F32((((1_u32 << 24) + 1) as f32).to_bits()),
            F32((((1_u32 << 24) + 2) as f32).to_bits()),
            "from_integer f32 tie down",
        ),
        (
            from_i32,
            Binary32,
            vec![signed_lit(signed_type(32), (1 << 24) + 3)],
            F32((((1_u32 << 24) + 3) as f32).to_bits()),
            F32((((1_u32 << 24) + 2) as f32).to_bits()),
            "from_integer f32 tie up",
        ),
        (
            from_i128,
            Binary64,
            vec![signed_lit(signed_type(128), i128::MIN)],
            F64((i128::MIN as f64).to_bits()),
            F64((i128::MAX as f64).to_bits()),
            "from_integer f64(i128::MIN)",
        ),
        (
            from_u128,
            Binary64,
            vec![unsigned_lit(unsigned_type(128), u128::MAX)],
            F64((u128::MAX as f64).to_bits()),
            F64(f64::INFINITY.to_bits()),
            "from_integer f64(u128::MAX)",
        ),
        (
            from_u128,
            Binary32,
            vec![unsigned_lit(unsigned_type(128), u128::MAX)],
            F32(f32::INFINITY.to_bits()),
            F32(f32::MAX.to_bits()),
            "from_integer f32(u128::MAX)=+Inf",
        ),
    ];
    for &(contract, format, ref arguments, expected, wrong, label) in cases {
        assert_closed(contract, format, arguments, expected, wrong, label);
    }
}

#[test]
fn combined_congruence_roundtrip_and_closed_eval_derive_without_rule_axioms() {
    use IeeeFloatFormat::{Binary32, Binary64};
    use IeeeFloatValue::Binary64 as F64;

    let add = float_op("add", &[Format, Meaning, Meaning]);
    let convert = float_op("convert", &[Format, Meaning]);

    // 1. Premise-supplied literals feeding closed evaluation:
    //    first == 1.0, second == 2.0 |- add(first, second) == 3.0
    let first = float_var(1, Binary64);
    let second = float_var(2, Binary64);
    let context_f64 = float_context(2, Binary64);
    let eq_first = proj_eq(
        first.clone(),
        ScalarTerm::IeeeFloatLiteral(F64(1.0_f64.to_bits())),
    );
    let eq_second = proj_eq(
        second.clone(),
        ScalarTerm::IeeeFloatLiteral(F64(2.0_f64.to_bits())),
    );
    let add_goal = result_eq(
        ScalarTerm::IeeeFloatLiteral(F64(3.0_f64.to_bits())),
        add,
        Binary64,
        [first, second],
    );
    let facts = [eq_first.clone(), eq_second];
    assert_eq!(closure_count(&context_f64, &add_goal, &facts), 2);
    let denoted = crate::verify_bounded_proof_evidence(
        &context_f64,
        &add_goal,
        &[],
        &facts,
        &proof_evidence(&add_goal, &facts),
        &mut crate::Budget::new(crate::DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
    assert_closure_has_no_pi("combined_congruence", &denoted);
    assert!(accept_norm(&context_f64, &add_goal, from_ref(&eq_first)).is_err());

    // 2. Roundtrip nested inside outer application congruence:
    //    wide == widen(narrow) |- add(narrow(wide), 1.0f32) == add(narrow, 1.0f32)
    let narrow = float_var(1, Binary32);
    let wide = float_var(2, Binary64);
    let one32 = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(1.0_f32.to_bits()));
    let context_mix = typed_context(&[
        (1, ScalarType::IeeeFloat(Binary32)),
        (2, ScalarType::IeeeFloat(Binary64)),
    ]);
    let eq_widen = widening(narrow.clone(), wide.clone());
    let nested_goal = Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(
        vec![
            FloatMeaningClauseValue::Projection {
                source: narrow,
                contract: FloatProjectionOperation::Meaning32.contract_identity(),
            },
            FloatMeaningClauseValue::Projection {
                source: wide,
                contract: FloatProjectionOperation::Meaning64.contract_identity(),
            },
            FloatMeaningClauseValue::Projection {
                source: one32,
                contract: FloatProjectionOperation::Meaning32.contract_identity(),
            },
            FloatMeaningClauseValue::Application {
                contract: convert,
                format: Binary32,
                operands: vec![
                    FloatMeaningClauseOperand::Format(Binary32),
                    FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(1)),
                ],
            },
            FloatMeaningClauseValue::Application {
                contract: add,
                format: Binary32,
                operands: vec![
                    FloatMeaningClauseOperand::Format(Binary32),
                    FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(3)),
                    FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(2)),
                ],
            },
            FloatMeaningClauseValue::Application {
                contract: add,
                format: Binary32,
                operands: vec![
                    FloatMeaningClauseOperand::Format(Binary32),
                    FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(0)),
                    FloatMeaningClauseOperand::Meaning(FloatMeaningSlot(2)),
                ],
            },
        ],
        4,
        5,
    ));
    assert_eq!(
        closure_count(&context_mix, &nested_goal, from_ref(&eq_widen)),
        2
    );
    assert!(accept_norm(&context_mix, &nested_goal, &[]).is_err());
}

#[test]
fn ieee_comparisons_transport_proved_meanings_without_equating_raw_values() {
    use IeeeFloatComparisonKind::{Equal, NotEqual};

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
        let variable = float_var(1, format);
        let context = float_context(1, format);
        for (source, other, kind) in [(nan, nan, NotEqual), (minus_zero, plus_zero, Equal)] {
            let source = ScalarTerm::IeeeFloatLiteral(source);
            let other = ScalarTerm::IeeeFloatLiteral(other);
            let comparison = |kind, mut left: ScalarTerm| {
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
            let equation = proj_eq(variable.clone(), source.clone());
            let make_proof = |conclusion| {
                transport_proof(
                    conclusion,
                    truth_proof(),
                    vec![axiom_arc(equation.clone(), 0)],
                )
            };
            let goal = comparison(kind, variable.clone());
            let proof = make_proof(goal.clone());
            let axioms = from_ref(&equation);
            let accepted = accept_proof_evidence(&context, &goal, &[], axioms, &proof).unwrap();
            assert!(matches!(
                accepted.mathematical_core,
                MathematicalCoreDecision::Judged(_)
            ));
            assert!(accept_proof_evidence(&context, &goal, &[], &[], &proof).is_err());
            for wrong in [
                comparison(kind.negated(), variable.clone()),
                prop_eq(variable.clone(), source),
            ] {
                assert!(
                    accept_proof_evidence(
                        &context,
                        &wrong,
                        &[],
                        axioms,
                        &make_proof(wrong.clone())
                    )
                    .is_err()
                );
            }
        }
    }
}
