// Unit tests for equation-graph slotting, tight-range preservation, and guided counterexample search.

use super::*;
use arena::IdTable;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerValue, PlaceId, ScalarReadProjection,
    StructuralFieldId,
};
use terminal_check_tables::values::{ValueOrigin, ValueRow};

fn u64_ty() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn u64_lit(value: u128) -> ScalarTerm {
    ScalarTerm::integer(u64_ty(), IntegerValue::Unsigned(value)).unwrap()
}

fn val_row(scalar_type: ScalarType, pos: u32) -> ValueRow {
    ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: pos },
        rigid: None,
    }
}

fn make_table(rows: &[(u64, ScalarType)]) -> (IdTable<ValueId, ValueRow>, PropositionContext) {
    let mut pairs = Vec::with_capacity(rows.len());
    let mut ctx_pairs = Vec::with_capacity(rows.len());
    for (idx, &(id, ty)) in rows.iter().enumerate() {
        let vid = ValueId::new(id).unwrap();
        pairs.push((vid, val_row(ty, idx as u32)));
        ctx_pairs.push((vid, ty));
    }
    (
        IdTable::from_rows(pairs).unwrap(),
        PropositionContext::from_value_types(ctx_pairs).unwrap(),
    )
}

#[test]
fn late_guided_relations_are_retained_and_contradictions_are_detected() {
    let integer = u64_ty();
    let mut rows = Vec::new();
    for group in 0..160 {
        for offset in 1..=6 {
            let kind = if offset <= 4 {
                ScalarType::Integer(integer)
            } else {
                ScalarType::Boolean
            };
            rows.push((group * 6 + offset, kind));
        }
    }
    let (values, context) = make_table(&rows);
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &[], &[], &values, &mut activity);
    let mut hints = GuidedHints::new(&prover.definitions);
    let value = |ordinal| ValueId::new(ordinal).unwrap();
    for group in 0..160 {
        let start = group * 6;
        assert!(hints.add_equal_integer_pair(value(start + 1), value(start + 2), integer));
        assert!(hints.add_distinct_integer_pair(value(start + 3), value(start + 4), integer));
        assert!(hints.add_distinct_boolean_pair(value(start + 5), value(start + 6)));
    }
    assert_eq!(hints.equal_pairs.len(), 160);
    assert_eq!(hints.var_orders.len(), 320);
    assert!(!hints.add_distinct_integer_pair(value(956), value(955), integer));
    assert!(!hints.add_equal_integer_pair(value(958), value(957), integer));
    assert!(!hints.add_equal_boolean_pair(value(960), value(959)));
    hints.add_var_order_gap(value(956), value(955), integer, 2);
    assert_eq!(hints.var_orders.len(), 320);
    assert!(hints.ordered(value(955), value(956), true));
}

#[test]
fn equation_slots_only_cover_referenced_values() {
    let scalar = ScalarType::Integer(u64_ty());
    let rows: Vec<_> = (1..=1024).map(|id| (id, scalar)).collect();
    let (values, context) = make_table(&rows);
    let operand = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
    let premises = [
        Proposition::Equal(operand(1024), operand(37)),
        Proposition::Equal(operand(37), u64_lit(7)),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &premises, &[], &values, &mut activity);
    let prep = prover.prepare_assignment();
    assert_eq!(prep.equation_graph.slot_count, 2);
    assert!(prover.has_scalar_counterexample(&Proposition::Equal(operand(1024), u64_lit(8))));
    assert!(!prover.has_scalar_counterexample(&Proposition::Equal(operand(1024), u64_lit(7))));
}

#[test]
fn guided_counterexample_checks_addition_with_conflicting_operand_bounds() {
    let integer = u64_ty();
    let scalar = ScalarType::Integer(integer);
    let (values, context) = make_table(&[(1, scalar), (2, scalar), (3, scalar)]);
    let operand = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
    for (bounded, other) in [(1, 2), (2, 1)] {
        let mut assumptions = [
            Proposition::Equal(
                operand(3),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer,
                    left: Box::new(operand(1)),
                    right: Box::new(operand(2)),
                },
            ),
            Proposition::LessOrEqual(operand(3), u64_lit(4090)),
            Proposition::LessOrEqual(operand(other), u64_lit(0)),
            Proposition::LessOrEqual(u64_lit(4090), operand(bounded)),
            Proposition::LessThan(operand(bounded), u64_lit(4091)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut has_model = |premises: &[Proposition]| {
            let prover = Prover::new(&context, premises, &[], &values, &mut activity);
            prover.has_scalar_counterexample(&Proposition::Falsehood)
        };
        assert!(has_model(&assumptions));
        assumptions[4] = Proposition::LessThan(operand(bounded), u64_lit(4089));
        assert!(!has_model(&assumptions));
        assumptions.swap(3, 4);
        assert!(!has_model(&assumptions));
    }
}

#[test]
fn rejected_bounds_preserve_signed_and_unsigned_endpoints() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = IntegerType::new(sign, 64).unwrap();
        let mut range = TightRange::carrier(integer).unwrap();
        assert!(range.tighten_lower(4090, false));
        assert!(range.tighten_upper(4092, false));
        let before = [range.pick(false), range.pick(true)];
        assert!(!range.tighten_upper(4089, true));
        assert!(!range.tighten_lower(4093, false));
        assert_eq!([range.pick(false), range.pick(true)], before);
        assert!(range.tighten_upper(4090, false));
        assert_eq!(range.pick(true), before[0]);
    }
}

#[test]
fn guided_counterexample_solves_join_product_and_rejects_impossible_bound() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, ScalarType::Boolean),
        (5, ScalarType::Boolean),
    ]);
    let first_scalar = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let second_scalar = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let third_scalar = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let b_low = ScalarTerm::value(ValueId::new(4).unwrap(), ScalarType::Boolean);
    let b_high = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let join = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(
                third_scalar.clone(),
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: int,
                    left: Box::new(first_scalar.clone()),
                    right: Box::new(second_scalar.clone()),
                },
            ),
            Proposition::LessThan(first_scalar.clone(), u64_lit(16)),
            Proposition::LessOrEqual(second_scalar.clone(), u64_lit(64)),
            Proposition::LessOrEqual(third_scalar.clone(), u64_lit(960)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(third_scalar.clone(), u64_lit(0)),
            Proposition::LessOrEqual(u64_lit(16), first_scalar.clone()),
        ]),
    ]);
    let axioms = [
        Proposition::Equal(
            b_low.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: int,
                left: Box::new(third_scalar.clone()),
                right: Box::new(u64_lit(128)),
            },
        ),
        Proposition::Equal(
            b_high.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: int,
                left: Box::new(third_scalar.clone()),
                right: Box::new(u64_lit(192)),
            },
        ),
    ];
    // Positive: `128 <= v3 < 192` is satisfiable (`v1 = 2, v2 = 64, v3 = 128`).
    let sat = [
        Proposition::Equal(b_low.clone(), ScalarTerm::Boolean(false)),
        Proposition::Equal(b_high.clone(), ScalarTerm::Boolean(true)),
        join.clone(),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: `v3 >= 1000` contradicts both join arms (`<= 960` and `== 0`).
    let unsat = [Proposition::LessOrEqual(u64_lit(1000), third_scalar), join];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_synthesizes_bitfields_and_rejects_conflicting_fields() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[(1, unsigned_64_scalar), (2, ScalarType::Boolean)]);
    let first_scalar = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let flag = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
    let top_bits = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: int,
        left: Box::new(ScalarTerm::ExactIntegerShiftRight {
            value_type: int,
            count_type: int,
            value: Box::new(first_scalar.clone()),
            count: Box::new(u64_lit(60)),
        }),
        right: Box::new(u64_lit(3)),
    };
    let high_bit_zero = ScalarTerm::IntegerEqual {
        scalar_type: int,
        left: Box::new(ScalarTerm::IntegerBitwiseAnd {
            scalar_type: int,
            left: Box::new(first_scalar.clone()),
            right: Box::new(u64_lit(1u128 << 63)),
        }),
        right: Box::new(u64_lit(0)),
    };
    let axioms = [Proposition::Equal(
        flag.clone(),
        ScalarTerm::BooleanNot {
            operand: Box::new(high_bit_zero),
        },
    )];
    let sat = [
        Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
        Proposition::Disjunction(vec![
            Proposition::Equal(top_bits.clone(), u64_lit(1)),
            Proposition::Equal(top_bits.clone(), u64_lit(2)),
        ]),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: demanding both `((v1 >> 60) & 3) == 1` and `== 2` is unsatisfiable.
    let unsat = [
        Proposition::Equal(flag, ScalarTerm::Boolean(true)),
        Proposition::Equal(top_bits.clone(), u64_lit(1)),
        Proposition::Equal(top_bits, u64_lit(2)),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_handles_static_structural_reads_and_enforces_consistency() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, unsigned_64_scalar),
        (5, ScalarType::Boolean),
    ]);
    let idx_a = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let idx_b = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let elem_a = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let elem_b = ScalarTerm::value(ValueId::new(4).unwrap(), unsigned_64_scalar);
    let neq_flag = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let read = |slot: u64| ScalarTerm::StructuralRead {
        root: PlaceId::new(1).unwrap(),
        path: vec![
            ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(1).unwrap(),
            )),
            ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(slot)),
        ],
        scalar_type: unsigned_64_scalar,
    };
    let load_axiom = |idx: &ScalarTerm, dst: &ScalarTerm| {
        Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(idx.clone(), u64_lit(0)),
                Proposition::Equal(dst.clone(), read(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(idx.clone(), u64_lit(1)),
                Proposition::Equal(dst.clone(), read(1)),
            ]),
        ])
    };
    let axioms = [
        load_axiom(&idx_a, &elem_a),
        load_axiom(&idx_b, &elem_b),
        Proposition::Equal(
            neq_flag.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(ScalarTerm::IntegerEqual {
                    scalar_type: int,
                    left: Box::new(elem_a),
                    right: Box::new(elem_b),
                }),
            },
        ),
    ];
    // Positive: `idx_a < 2, idx_b < 2, arr[idx_a] != arr[idx_b]` is satisfiable (`0 != 1`).
    let sat = [
        Proposition::LessThan(idx_a.clone(), u64_lit(2)),
        Proposition::LessThan(idx_b.clone(), u64_lit(2)),
        Proposition::Equal(neq_flag.clone(), ScalarTerm::Boolean(true)),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: forcing `idx_a == 0` and `idx_b == 0` makes `arr[0] != arr[0]` impossible.
    let unsat = [
        Proposition::Equal(idx_a, u64_lit(0)),
        Proposition::Equal(idx_b, u64_lit(0)),
        Proposition::Equal(neq_flag, ScalarTerm::Boolean(true)),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_solves_variable_mask_and_boolean_disequality() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, ScalarType::Boolean),
        (5, ScalarType::Boolean),
        (6, ScalarType::Boolean),
    ]);
    let first_term = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let second_term = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let mask = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let fa = ScalarTerm::value(ValueId::new(4).unwrap(), ScalarType::Boolean);
    let fb = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let diff = ScalarTerm::value(ValueId::new(6).unwrap(), ScalarType::Boolean);
    let test_nonzero = |x: &ScalarTerm| ScalarTerm::BooleanNot {
        operand: Box::new(ScalarTerm::IntegerEqual {
            scalar_type: int,
            left: Box::new(ScalarTerm::IntegerBitwiseAnd {
                scalar_type: int,
                left: Box::new(x.clone()),
                right: Box::new(mask.clone()),
            }),
            right: Box::new(u64_lit(0)),
        }),
    };
    let axioms = [Proposition::Equal(
        diff.clone(),
        ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::BooleanEqual {
                left: Box::new(fa.clone()),
                right: Box::new(fb.clone()),
            }),
        },
    )];
    let join_a = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(fa.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(fa.clone(), test_nonzero(&first_term)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(fa.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(fa, test_nonzero(&first_term)),
        ]),
    ]);
    let join_b = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(fb.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(fb.clone(), test_nonzero(&second_term)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(fb.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(fb, test_nonzero(&second_term)),
        ]),
    ]);
    let sat = [
        Proposition::Equal(diff.clone(), ScalarTerm::Boolean(true)),
        join_a.clone(),
        join_b.clone(),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: when `a == b`, `(a & mask) != 0` and `(b & mask) != 0` must match.
    let unsat = [
        Proposition::Equal(diff, ScalarTerm::Boolean(true)),
        Proposition::Equal(first_term, second_term),
        join_a,
        join_b,
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_goal_negation_finds_later_falsifying_arm_and_respects_all_zero_twin() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, ScalarType::Boolean),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
    ]);
    let flag = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
    let tag = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(int));
    let out = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(int));
    // Five arms where arms 0..=3 assign `out == 0`, while arm 4 assigns `out == 16`.
    let join_with_16 = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(tag.clone(), u64_lit(1)),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(tag.clone(), u64_lit(2)),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(tag.clone(), u64_lit(3)),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(tag.clone(), u64_lit(4)),
            Proposition::Equal(out.clone(), u64_lit(16)),
        ]),
    ]);
    let goal = Proposition::LessOrEqual(out.clone(), u64_lit(0));
    let sat = [join_with_16];
    let mut activity = ProofSearchActivity::default();
    let prover =
        Prover::new(&context, &sat, &[], &values, &mut activity).with_speculative_join_budget();
    assert!(prover.has_scalar_counterexample(&goal));

    // Negative twin: every arm assigns `out == 0`, so `out <= 0` has no counterexample.
    let join_all_zero = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag, ScalarTerm::Boolean(true)),
            Proposition::Equal(tag, u64_lit(4)),
            Proposition::Equal(out, u64_lit(0)),
        ]),
    ]);
    let unsat = [join_all_zero];
    let mut activity = ProofSearchActivity::default();
    let prover =
        Prover::new(&context, &unsat, &[], &values, &mut activity).with_speculative_join_budget();
    assert!(!prover.has_scalar_counterexample(&goal));
}

#[test]
fn guided_endpoint_models_witness_low_and_high_across_chained_disjunctions() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, ScalarType::Boolean),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
    ]);
    let cond = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
    let mid = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(int));
    let out_id = ValueId::new(3).unwrap();
    let out = ScalarTerm::value(out_id, ScalarType::Integer(int));
    let step1 = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(cond.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(mid.clone(), u64_lit(10)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(cond.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(mid.clone(), u64_lit(20)),
        ]),
    ]);
    let step2 = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(mid.clone(), u64_lit(10)),
            Proposition::Equal(out.clone(), u64_lit(10)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(mid, u64_lit(20)),
            Proposition::Equal(out.clone(), u64_lit(20)),
        ]),
    ]);
    let assumptions = [step1, step2];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let cands = [
        semantic_vocabulary::IntegerValue::Unsigned(9),
        semantic_vocabulary::IntegerValue::Unsigned(10),
        semantic_vocabulary::IntegerValue::Unsigned(20),
        semantic_vocabulary::IntegerValue::Unsigned(21),
    ];
    let models = prover.validated_endpoint_values(
        out_id,
        &out,
        int,
        semantic_vocabulary::IntegerValue::Unsigned(0),
        semantic_vocabulary::IntegerValue::Unsigned(u64::MAX as u128),
        &cands,
    );
    // Positive: concrete models witness both 10 and 20 through the two chained disjunctions.
    assert_eq!(
        models[0],
        Some(semantic_vocabulary::IntegerValue::Unsigned(10))
    );
    assert_eq!(
        models[1],
        Some(semantic_vocabulary::IntegerValue::Unsigned(20))
    );
    // Negative invariant: validated models never fabricate values outside [10, 20].
    assert!(models[0].unwrap() >= semantic_vocabulary::IntegerValue::Unsigned(10));
    assert!(models[1].unwrap() <= semantic_vocabulary::IntegerValue::Unsigned(20));
}

#[test]
fn guided_counterexample_handles_dynamic_index_structural_reads_and_congruence() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, unsigned_64_scalar),
        (5, ScalarType::Boolean),
    ]);
    let idx_a = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let idx_b = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let elem_a = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let elem_b = ScalarTerm::value(ValueId::new(4).unwrap(), unsigned_64_scalar);
    let neq = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let read_at = |idx: &ScalarTerm| ScalarTerm::StructuralRead {
        root: semantic_vocabulary::PlaceId::new(1).unwrap(),
        path: vec![
            semantic_vocabulary::ScalarReadProjection::Static(
                semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                ),
            ),
            semantic_vocabulary::ScalarReadProjection::Index(Box::new(idx.clone())),
        ],
        scalar_type: unsigned_64_scalar,
    };
    let load_a = Proposition::Disjunction(vec![Proposition::Conjunction(vec![
        Proposition::LessThan(idx_a.clone(), u64_lit(64)),
        Proposition::Equal(elem_a.clone(), read_at(&idx_a)),
    ])]);
    let load_b = Proposition::Disjunction(vec![Proposition::Conjunction(vec![
        Proposition::LessThan(idx_b.clone(), u64_lit(64)),
        Proposition::Equal(elem_b.clone(), read_at(&idx_b)),
    ])]);
    let axioms = [Proposition::Equal(
        neq.clone(),
        ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::IntegerEqual {
                scalar_type: int,
                left: Box::new(elem_a),
                right: Box::new(elem_b),
            }),
        },
    )];
    // Positive: `idx_a < 64 && idx_b < 64 && arr[idx_a] != arr[idx_b]` is satisfiable.
    let sat = [
        Proposition::LessThan(idx_a.clone(), u64_lit(64)),
        Proposition::LessThan(idx_b.clone(), u64_lit(64)),
        Proposition::Equal(neq.clone(), ScalarTerm::Boolean(true)),
        load_a.clone(),
        load_b.clone(),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: equal dynamic indices force congruent reads, so `arr[i] != arr[j]` fails.
    let unsat = [
        Proposition::Equal(idx_a, u64_lit(3)),
        Proposition::Equal(idx_b, u64_lit(3)),
        Proposition::Equal(neq, ScalarTerm::Boolean(true)),
        load_a,
        load_b,
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_solves_var_orders_and_conjunction_wrapped_short_circuit_joins() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, unsigned_64_scalar),
        (5, ScalarType::Boolean),
        (6, ScalarType::Boolean),
    ]);
    let first_term = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let second_term = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let third_term = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let fourth_term = ScalarTerm::value(ValueId::new(4).unwrap(), unsigned_64_scalar);
    let ord_flag = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let join_flag = ScalarTerm::value(ValueId::new(6).unwrap(), ScalarType::Boolean);
    let axioms = [Proposition::Equal(
        ord_flag.clone(),
        ScalarTerm::IntegerLessThan {
            scalar_type: int,
            left: Box::new(first_term.clone()),
            right: Box::new(second_term.clone()),
        },
    )];
    let short_circuit = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(second_term.clone(), u64_lit(128)),
        Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(join_flag.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(
                    join_flag.clone(),
                    ScalarTerm::IntegerEqual {
                        scalar_type: int,
                        left: Box::new(third_term.clone()),
                        right: Box::new(fourth_term.clone()),
                    },
                ),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(
                    join_flag.clone(),
                    ScalarTerm::IntegerEqual {
                        scalar_type: int,
                        left: Box::new(third_term.clone()),
                        right: Box::new(fourth_term.clone()),
                    },
                ),
                Proposition::Equal(third_term.clone(), fourth_term.clone()),
            ]),
        ]),
    ]);
    // Positive: `a < b <= 128` and short-circuit `join_flag` resolve without poisoning `join_flag`.
    let sat = [
        Proposition::Equal(ord_flag.clone(), ScalarTerm::Boolean(true)),
        short_circuit.clone(),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: adding `b <= a` contradicts `a < b`.
    let unsat = [
        Proposition::Equal(ord_flag, ScalarTerm::Boolean(true)),
        Proposition::LessOrEqual(second_term, first_term),
        short_circuit,
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_resolves_equation_definitions_chained_joins_and_structural_read_axioms() {
    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let byte_integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
    let byte_scalar = ScalarType::Integer(byte_integer);
    let (values, context) = make_table(&[
        (1, unsigned_64_scalar),
        (2, unsigned_64_scalar),
        (3, unsigned_64_scalar),
        (4, unsigned_64_scalar),
        (5, ScalarType::Boolean),
        (6, unsigned_64_scalar),
        (7, byte_scalar),
        (8, ScalarType::Boolean),
    ]);
    let first_term = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let second_term = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let prod = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let out = ScalarTerm::value(ValueId::new(4).unwrap(), unsigned_64_scalar);
    let guard = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let loaded = ScalarTerm::value(ValueId::new(6).unwrap(), unsigned_64_scalar);
    let tag = ScalarTerm::value(ValueId::new(7).unwrap(), byte_scalar);
    let read_flag = ScalarTerm::value(ValueId::new(8).unwrap(), ScalarType::Boolean);
    let read_val = ScalarTerm::StructuralRead {
        root: semantic_vocabulary::PlaceId::new(1).unwrap(),
        path: vec![semantic_vocabulary::ScalarReadProjection::Static(
            semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
            ),
        )],
        scalar_type: unsigned_64_scalar,
    };
    let read_tag = ScalarTerm::StructuralRead {
        root: semantic_vocabulary::PlaceId::new(1).unwrap(),
        path: vec![semantic_vocabulary::ScalarReadProjection::Static(
            semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
            ),
        )],
        scalar_type: byte_scalar,
    };
    let u8_lit = |v: u128| {
        ScalarTerm::integer(byte_integer, semantic_vocabulary::IntegerValue::Unsigned(v)).unwrap()
    };
    // Leading non-equation assumption shifts `self.equations` indices relative to `self.facts`,
    // exercising `definition_rhs`'s indirection through `self.equations`.
    let join_prod = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(prod.clone(), u64_lit(0)),
            Proposition::Equal(first_term.clone(), u64_lit(0)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(
                prod.clone(),
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: int,
                    left: Box::new(first_term.clone()),
                    right: Box::new(second_term.clone()),
                },
            ),
            Proposition::LessThan(u64_lit(0), first_term.clone()),
            Proposition::LessOrEqual(first_term.clone(), u64_lit(1000)),
            Proposition::LessOrEqual(second_term.clone(), u64_lit(1000)),
        ]),
    ]);
    let join_out = Proposition::Disjunction(vec![
        Proposition::Equal(out.clone(), prod.clone()),
        Proposition::Equal(out.clone(), u64_lit(0)),
    ]);
    let join_read = Proposition::Disjunction(vec![
        Proposition::Equal(read_flag.clone(), ScalarTerm::Boolean(false)),
        Proposition::Conjunction(vec![
            Proposition::Equal(
                read_flag.clone(),
                ScalarTerm::IntegerEqual {
                    scalar_type: byte_integer,
                    left: Box::new(read_tag.clone()),
                    right: Box::new(u8_lit(4)),
                },
            ),
            Proposition::Disjunction(vec![
                Proposition::LessThan(tag.clone(), u8_lit(0)),
                Proposition::LessThan(u8_lit(0), tag.clone()),
            ]),
        ]),
    ]);
    // A later disjunction mentions `out` without defining it; failure repair must locate
    // the defining disjunction (`join_out` / `join_prod`) rather than getting stuck here.
    let later_mention = Proposition::Disjunction(vec![
        Proposition::LessOrEqual(out.clone(), u64_lit(16)),
        Proposition::LessThan(u64_lit(16), out.clone()),
    ]);
    let axioms = [
        Proposition::Equal(loaded.clone(), read_val),
        Proposition::Equal(
            guard.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: int,
                left: Box::new(u64_lit(5000)),
                right: Box::new(out.clone()),
            },
        ),
    ];
    let sat = [
        Proposition::LessOrEqual(
            u64_lit(10),
            ScalarTerm::ExactIntegerSubtract {
                scalar_type: int,
                left: Box::new(u64_lit(100)),
                right: Box::new(u64_lit(0)),
            },
        ),
        Proposition::Equal(guard.clone(), ScalarTerm::Boolean(true)),
        Proposition::Equal(read_flag.clone(), ScalarTerm::Boolean(true)),
        join_prod.clone(),
        join_out.clone(),
        join_read.clone(),
        later_mention.clone(),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: bounding `out <= 5000` makes `guard == (5000 < out) == true` unsatisfiable.
    let unsat = [
        Proposition::LessOrEqual(out, u64_lit(5000)),
        Proposition::Equal(guard, ScalarTerm::Boolean(true)),
        Proposition::Equal(read_flag, ScalarTerm::Boolean(true)),
        join_prod,
        join_out,
        join_read,
        later_mention,
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_solves_difference_gaps_byte_predicates_and_post_call_storage_loads() {
    use arena::NumericId as _;

    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let byte_integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
    let byte_scalar = ScalarType::Integer(byte_integer);
    let u8_lit = |v: u128| {
        ScalarTerm::integer(byte_integer, semantic_vocabulary::IntegerValue::Unsigned(v)).unwrap()
    };
    let post_call_row = |place: u64| ValueRow {
        scalar_type: unsigned_64_scalar,
        origin: ValueOrigin::StorageContent {
            place: terminal_check_tables::ExactPlaceId::new(place).unwrap(),
            after: Some(semantic_vocabulary::OperationId::new(1).unwrap()),
        },
        rigid: None,
    };
    let rows: Vec<(ValueId, ValueRow)> = vec![
        (ValueId::new(1).unwrap(), val_row(unsigned_64_scalar, 0)),
        (ValueId::new(2).unwrap(), val_row(unsigned_64_scalar, 1)),
        (ValueId::new(3).unwrap(), val_row(unsigned_64_scalar, 2)),
        (ValueId::new(4).unwrap(), val_row(byte_scalar, 3)),
        (ValueId::new(5).unwrap(), val_row(unsigned_64_scalar, 4)),
        (ValueId::new(6).unwrap(), post_call_row(1)),
        (ValueId::new(7).unwrap(), post_call_row(2)),
    ];
    let ctx_pairs: Vec<(ValueId, ScalarType)> = rows
        .iter()
        .map(|(id, row)| (*id, row.scalar_type))
        .collect();
    let values = IdTable::from_rows(rows).unwrap();
    let context = PropositionContext::from_value_types(ctx_pairs).unwrap();

    let pos = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_64_scalar);
    let mid = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_64_scalar);
    let len = ScalarTerm::value(ValueId::new(3).unwrap(), unsigned_64_scalar);
    let byte_val = ScalarTerm::value(ValueId::new(4).unwrap(), byte_scalar);
    let loaded_start = ScalarTerm::value(ValueId::new(5).unwrap(), unsigned_64_scalar);
    let post_start = ScalarTerm::value(ValueId::new(6).unwrap(), unsigned_64_scalar);
    let post_end = ScalarTerm::value(ValueId::new(7).unwrap(), unsigned_64_scalar);

    let text_place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let read_byte = ScalarTerm::StructuralRead {
        root: text_place,
        path: vec![semantic_vocabulary::ScalarReadProjection::Index(Box::new(
            pos.clone(),
        ))],
        scalar_type: byte_scalar,
    };
    let no_nul = ScalarTerm::ByteSequencePredicate {
        predicate: semantic_vocabulary::ByteSequencePredicate::NoNul,
        root: text_place,
        path: Vec::new(),
    };
    let ascii_only = ScalarTerm::ByteSequencePredicate {
        predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
        root: text_place,
        path: Vec::new(),
    };
    let axioms = [
        Proposition::Equal(byte_val.clone(), read_byte),
        Proposition::Equal(loaded_start.clone(), post_start.clone()),
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(no_nul, ScalarTerm::Boolean(true))),
            conclusion: Box::new(Proposition::LessOrEqual(u8_lit(1), byte_val.clone())),
        },
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(ascii_only, ScalarTerm::Boolean(true))),
            conclusion: Box::new(Proposition::LessOrEqual(byte_val.clone(), u8_lit(127))),
        },
    ];
    // Satisfiable system combining:
    // - difference constraints `2 <= len - pos`, `pos + 1 <= mid <= len`, `mid != len`,
    // - byte-read soft bounds `1 <= byte_val <= 127`,
    // - post-call storage slots `post_start <= post_end <= len` loaded by `loaded_start`.
    let sat = [
        Proposition::LessOrEqual(
            u64_lit(2),
            ScalarTerm::ExactIntegerSubtract {
                scalar_type: int,
                left: Box::new(len.clone()),
                right: Box::new(pos.clone()),
            },
        ),
        Proposition::LessOrEqual(
            ScalarTerm::ExactIntegerAdd {
                scalar_type: int,
                left: Box::new(pos.clone()),
                right: Box::new(u64_lit(1)),
            },
            mid.clone(),
        ),
        Proposition::LessOrEqual(mid.clone(), len.clone()),
        Proposition::Disjunction(vec![
            Proposition::LessThan(mid.clone(), len.clone()),
            Proposition::LessThan(len.clone(), mid.clone()),
        ]),
        Proposition::LessOrEqual(post_start.clone(), post_end.clone()),
        Proposition::LessOrEqual(post_end.clone(), len.clone()),
        Proposition::LessOrEqual(loaded_start.clone(), post_end.clone()),
        Proposition::LessThan(u8_lit(10), byte_val.clone()),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin: bounding `len <= 1` contradicts `2 <= len - pos` on unsigned u64.
    let mut unsat = sat.to_vec();
    unsat.push(Proposition::LessOrEqual(len, u64_lit(1)));
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn guided_counterexample_collects_and_evaluates_integer_math_relations() {
    use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm};

    let int = u64_ty();
    let unsigned_64_scalar = ScalarType::Integer(int);
    let rows: Vec<(ValueId, ValueRow)> = vec![
        (ValueId::new(1).unwrap(), val_row(unsigned_64_scalar, 0)),
        (ValueId::new(2).unwrap(), val_row(unsigned_64_scalar, 1)),
        (ValueId::new(3).unwrap(), val_row(ScalarType::Boolean, 2)),
    ];
    let context =
        PropositionContext::from_value_types(rows.iter().map(|(id, row)| (*id, row.scalar_type)))
            .unwrap();
    let values = IdTable::from_rows(rows).unwrap();
    let id1 = ValueId::new(1).unwrap();
    let id2 = ValueId::new(2).unwrap();
    let flag = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Boolean);
    let first_math_term = IntegerMathTerm::MathValue {
        source_type: int,
        value: id1,
    };
    let second_math_term = IntegerMathTerm::MathValue {
        source_type: int,
        value: id2,
    };
    let one = IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(false, 1).unwrap());
    let two = IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(false, 2).unwrap());
    let neg_one = IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(true, 1).unwrap());

    // Positive: `1 == v1`, `v1 < v2`, `v2 <= 2`, plus a boolean choice disjunction
    // has concrete model `v1 = 1, v2 = 2, flag = true`.
    let sat = [
        Proposition::IntegerMathEqual(one.clone(), first_math_term.clone()),
        Proposition::IntegerMathLessThan(first_math_term.clone(), second_math_term.clone()),
        Proposition::IntegerMathLessOrEqual(second_math_term.clone(), two.clone()),
        Proposition::Disjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
        ]),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &sat, &[], &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin 1: `1 == v1 && 2 == v1` is unsatisfiable.
    let unsat_eq = [
        Proposition::IntegerMathEqual(one.clone(), first_math_term.clone()),
        Proposition::IntegerMathEqual(two, first_math_term.clone()),
        Proposition::Disjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
        ]),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat_eq, &[], &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));

    // Negative twin 2: unsigned `v1 == -1` is unsatisfiable.
    let unsat_neg = [
        Proposition::IntegerMathEqual(neg_one, first_math_term),
        Proposition::Disjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(flag, ScalarTerm::Boolean(false)),
        ]),
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &unsat_neg, &[], &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}
