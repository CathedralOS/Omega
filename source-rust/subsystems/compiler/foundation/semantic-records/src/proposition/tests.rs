use super::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, ProofTerm, ProofTermField,
    Proposition, PropositionContext, PropositionError, ScalarTerm, ScalarType,
};
use crate::ValueId;

fn predicate_exchange_alternatives() -> (Proposition, Proposition) {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let subject = ScalarTerm::value(ValueId::FIRST, ScalarType::Integer(integer));
    let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).expect("zero");
    let one = ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).expect("one");
    (
        Proposition::Equal(subject.clone(), zero),
        Proposition::Equal(subject, one),
    )
}

#[test]
fn predicate_exchange_keeps_every_disjunction_alternative() {
    let (zero, one) = predicate_exchange_alternatives();
    let duplicated = Proposition::Disjunction(vec![zero.clone(), zero.clone()]);
    let widened = Proposition::Disjunction(vec![zero, one]);
    assert!(!duplicated.same_commutative_predicate(&widened));
    assert!(!widened.same_commutative_predicate(&duplicated));
}

#[test]
fn predicate_exchange_keeps_every_conjunction_requirement() {
    let (zero, one) = predicate_exchange_alternatives();
    let duplicated = Proposition::Conjunction(vec![zero.clone(), zero.clone()]);
    let complete = Proposition::Conjunction(vec![zero, one]);
    assert!(!duplicated.same_commutative_predicate(&complete));
    assert!(!complete.same_commutative_predicate(&duplicated));
}

#[test]
fn predicate_exchange_preserves_reordering_and_duplicate_equivalence() {
    let (zero, one) = predicate_exchange_alternatives();
    let left = Proposition::Disjunction(vec![zero.clone(), one.clone(), zero.clone()]);
    let right = Proposition::Disjunction(vec![one.clone(), one, zero]);
    assert!(left.same_commutative_predicate(&right));
    assert!(right.same_commutative_predicate(&left));
    let repeated = Proposition::Disjunction(vec![left.clone(), left.clone()]);
    let more_repetitions = Proposition::Disjunction(vec![right.clone(), right.clone(), right]);
    assert!(repeated.same_commutative_predicate(&more_repetitions));
    assert!(more_repetitions.same_commutative_predicate(&repeated));
}

#[test]
fn predicate_exchange_retains_other_logical_structure() {
    let (zero, one) = predicate_exchange_alternatives();
    let conjunction = Proposition::Conjunction(vec![zero.clone(), one.clone()]);
    let disjunction = Proposition::Disjunction(vec![zero.clone(), one.clone()]);
    let forward = Proposition::Implication {
        premise: Box::new(zero.clone()),
        conclusion: Box::new(one.clone()),
    };
    let backward = Proposition::Implication {
        premise: Box::new(one),
        conclusion: Box::new(zero),
    };
    assert!(!conjunction.same_commutative_predicate(&disjunction));
    assert!(!forward.same_commutative_predicate(&backward));
}

#[test]
fn predicate_exchange_preserves_symmetric_equality_and_subject_identity() {
    let (zero, _) = predicate_exchange_alternatives();
    let Proposition::Equal(subject, literal) = &zero else {
        panic!("equality");
    };
    let reversed = Proposition::Equal(literal.clone(), subject.clone());
    assert!(zero.same_commutative_predicate(&reversed));
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let foreign_subject = ScalarTerm::value(
        ValueId::new(2).expect("other subject"),
        ScalarType::Integer(integer),
    );
    assert!(
        !zero.same_commutative_predicate(&Proposition::Equal(foreign_subject, literal.clone()))
    );
}

#[test]
fn ieee_float_field_terms_retain_format_and_structural_dependencies() {
    use crate::{
        CanonicalStructuralPathSegment as Segment, IeeeFloatFormat, PlaceId, StructuralFieldId,
    };
    let root = PlaceId::new(1).unwrap();
    let path = vec![
        Segment::Field(StructuralFieldId::new(2).unwrap()),
        Segment::FixedIndex(3),
    ];
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let term = ScalarTerm::ieee_float_field_path(root, path.clone(), format);
        assert_eq!(term.scalar_type(), ScalarType::IeeeFloat(format));
        assert_eq!(term.integer_value(), None);
        assert_eq!(term.boolean_value(), None);
        assert_eq!(term.validate(), Ok(()));
        assert!(!term.any_value_id(|_| true));
        let proposition = Proposition::Equal(term.clone(), term);
        assert!(!proposition.visit_value_ids(|_| panic!("structural field has no scalar ID")));
        assert_eq!(
            PropositionContext::default().validate(&proposition),
            Err(PropositionError::UnknownStructuralPlace(root))
        );
        let whole = ScalarTerm::ieee_float_field_path(root, vec![], format);
        assert_eq!(whole.validate(), Ok(()));
        assert_eq!(whole.scalar_type(), ScalarType::IeeeFloat(format));
        let proposition = Proposition::Equal(whole.clone(), whole);
        assert_eq!(
            PropositionContext::default().validate(&proposition),
            Err(PropositionError::UnknownStructuralPlace(root))
        );
    }
}

#[test]
fn entry_field_observations_require_an_actual_input_root() {
    use crate::{ContentPlaceVersion, PlaceId, StructuralPlaceKind};
    let root = PlaceId::new(1).unwrap();
    let term = ScalarTerm::BooleanField {
        version: ContentPlaceVersion::Entry,
        root,
        path: Vec::new(),
    };
    let proposition = Proposition::Equal(term.clone(), term);
    for (kind, input) in [
        (StructuralPlaceKind::Parameter { position: 0 }, true),
        (StructuralPlaceKind::Result, false),
        (
            StructuralPlaceKind::OperationResult {
                producer: crate::OperationId::new(1).unwrap(),
                structural_type: crate::StructuralTypeId::new(1).unwrap(),
            },
            false,
        ),
    ] {
        let context = PropositionContext::from_value_types_and_places([], [(root, kind)]).unwrap();
        assert_eq!(
            context.validate(&proposition),
            if input {
                Ok(())
            } else {
                Err(PropositionError::EntryNonInputStructuralPlace(root))
            }
        );
    }
}

#[test]
fn ieee_literal_predicates_keep_format_order_and_nan_complements() {
    use crate::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat as Format, IeeeFloatValue};
    let high = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x7f80_0000));
    let low = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0));
    assert!(high > low);
    assert_eq!(high.scalar_type(), ScalarType::IeeeFloat(Format::Binary32));
    assert_eq!(high.integer_value(), None);
    assert!(high.validate().is_ok());
    for kind in [
        Kind::LessThan,
        Kind::LessOrEqual,
        Kind::NotLessThan,
        Kind::NotLessOrEqual,
    ] {
        assert!(!kind.is_symmetric());
        assert_eq!(kind.negated().negated(), kind);
        assert!(
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format: Format::Binary32,
                left: high.clone(),
                right: low.clone()
            }
            .validate()
            .is_ok()
        );
    }
    for kind in [Kind::Equal, Kind::NotEqual] {
        assert!(kind.is_symmetric());
        assert!(
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format: Format::Binary32,
                left: high.clone(),
                right: low.clone()
            }
            .validate()
            .is_err()
        );
    }
    assert!(
        Proposition::ScalarIeeeFloatComparison {
            kind: Kind::LessThan,
            format: Format::Binary32,
            left: low,
            right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0)),
        }
        .validate()
        .is_err()
    );
}

#[test]
fn integer_widening_requires_range_containment_and_preserves_closed_values() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let i64_type = IntegerType::new(IntegerSign::Signed, 64).expect("i64");

    assert!(u8_type.can_widen_to(u16_type));
    assert!(i8_type.can_widen_to(i64_type));
    assert!(u8_type.can_widen_to(i64_type));
    assert!(!u16_type.can_widen_to(u8_type));
    assert!(!u8_type.can_widen_to(u8_type));
    assert!(!i8_type.can_widen_to(u16_type));

    let widened = ScalarTerm::integer_widen(
        i8_type,
        i64_type,
        ScalarTerm::integer(i8_type, IntegerValue::Signed(-128)).expect("i8 literal"),
    )
    .expect("signed widening");
    assert_eq!(widened.scalar_type(), ScalarType::Integer(i64_type));
    assert_eq!(
        widened.integer_value(),
        Some((i64_type, IntegerValue::Signed(-128)))
    );

    let cross_signedness = ScalarTerm::integer_widen(
        u8_type,
        i64_type,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(255)).expect("u8 literal"),
    )
    .expect("the complete u8 range fits i64");
    assert_eq!(
        cross_signedness.integer_value(),
        Some((i64_type, IntegerValue::Signed(255)))
    );

    let narrowing = ScalarTerm::integer_widen(
        u16_type,
        u8_type,
        ScalarTerm::integer(u16_type, IntegerValue::Unsigned(1)).expect("u16 literal"),
    );
    assert!(matches!(
        narrowing,
        Err(PropositionError::IntegerWidenTypeMismatch { .. })
    ));
}

#[test]
fn ordered_comparisons_require_one_exact_integer_type() {
    let boolean = ScalarTerm::boolean(false);
    assert_eq!(
        Proposition::LessThan(boolean.clone(), boolean)
            .validate()
            .expect_err("booleans are unordered"),
        PropositionError::OrderedComparisonRequiresIntegers(ScalarType::Boolean)
    );
}

#[test]
fn boolean_not_is_typed_and_reduces_closed_terms() {
    let negated = ScalarTerm::boolean_not(ScalarTerm::boolean(false)).unwrap();
    assert_eq!(negated.scalar_type(), ScalarType::Boolean);
    assert_eq!(negated.boolean_value(), Some(true));
    assert_eq!(
        ScalarTerm::boolean_not(
            ScalarTerm::integer(
                IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                IntegerValue::Unsigned(1),
            )
            .unwrap(),
        ),
        Err(PropositionError::BooleanNotTypeMismatch(
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"))
        ))
    );
}

#[test]
fn boolean_equality_is_typed_and_reduces_closed_terms() {
    let equal =
        ScalarTerm::boolean_equal(ScalarTerm::boolean(false), ScalarTerm::boolean(false)).unwrap();
    let unequal =
        ScalarTerm::boolean_equal(ScalarTerm::boolean(false), ScalarTerm::boolean(true)).unwrap();
    assert_eq!(equal.scalar_type(), ScalarType::Boolean);
    assert_eq!(equal.boolean_value(), Some(true));
    assert_eq!(unequal.boolean_value(), Some(false));

    let integer = ScalarTerm::integer(
        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
        IntegerValue::Unsigned(1),
    )
    .unwrap();
    assert!(matches!(
        ScalarTerm::boolean_equal(ScalarTerm::boolean(true), integer),
        Err(PropositionError::BooleanEqualTypeMismatch { .. })
    ));
}

#[test]
fn integer_equality_is_typed_and_reduces_closed_terms() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let integer = |value| {
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(value))
            .expect("u8 literal is representable")
    };
    let equal = ScalarTerm::integer_equal(u8_type, integer(255), integer(255)).unwrap();
    let unequal = ScalarTerm::integer_equal(u8_type, integer(0), integer(255)).unwrap();
    assert_eq!(equal.scalar_type(), ScalarType::Boolean);
    assert_eq!(equal.boolean_value(), Some(true));
    assert_eq!(unequal.boolean_value(), Some(false));

    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let signed = ScalarTerm::integer(i8_type, IntegerValue::Signed(-1)).unwrap();
    assert_eq!(
        ScalarTerm::integer_equal(u8_type, integer(255), signed)
            .unwrap()
            .boolean_value(),
        Some(false)
    );
}

#[test]
fn integer_ordering_is_typed_and_respects_signedness() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let unsigned =
        |value| ScalarTerm::integer(u8_type, IntegerValue::Unsigned(value)).expect("u8 literal");
    let less = ScalarTerm::integer_less_than(u8_type, unsigned(1), unsigned(255)).unwrap();
    let less_or_equal =
        ScalarTerm::integer_less_or_equal(u8_type, unsigned(255), unsigned(255)).unwrap();
    assert_eq!(less.scalar_type(), ScalarType::Boolean);
    assert_eq!(less.boolean_value(), Some(true));
    assert_eq!(less_or_equal.boolean_value(), Some(true));

    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let signed =
        |value| ScalarTerm::integer(i8_type, IntegerValue::Signed(value)).expect("i8 literal");
    assert_eq!(
        ScalarTerm::integer_less_than(i8_type, signed(-1), signed(0))
            .unwrap()
            .boolean_value(),
        Some(true)
    );
    assert_eq!(
        ScalarTerm::integer_less_than(u8_type, unsigned(1), signed(-1))
            .unwrap()
            .boolean_value(),
        Some(false)
    );
}

#[test]
fn integer_bitwise_operations_are_typed_and_reduce_closed_terms() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let unsigned =
        |value| ScalarTerm::integer(u8_type, IntegerValue::Unsigned(value)).expect("u8 literal");
    let and = ScalarTerm::integer_bitwise_and(u8_type, unsigned(0b1100), unsigned(0b1010))
        .expect("matching integer operands");
    let or = ScalarTerm::integer_bitwise_or(u8_type, unsigned(0b1100), unsigned(0b0011))
        .expect("matching integer operands");
    let xor = ScalarTerm::integer_bitwise_xor(u8_type, unsigned(0b1100), unsigned(0b1010))
        .expect("matching integer operands");
    let not = ScalarTerm::integer_bitwise_not(u8_type, unsigned(0b0000_1111))
        .expect("matching integer operand");
    assert_eq!(and.scalar_type(), ScalarType::Integer(u8_type));
    assert_eq!(
        and.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(0b1000)))
    );
    assert_eq!(
        or.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(0b1111)))
    );
    assert_eq!(
        xor.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(0b0110)))
    );
    assert_eq!(
        not.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(0b1111_0000)))
    );

    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let signed =
        |value| ScalarTerm::integer(i8_type, IntegerValue::Signed(value)).expect("i8 literal");
    assert_eq!(
        ScalarTerm::integer_bitwise_xor(i8_type, signed(-1), signed(-128))
            .unwrap()
            .integer_value(),
        Some((i8_type, IntegerValue::Signed(127)))
    );
    assert_eq!(
        ScalarTerm::integer_bitwise_not(i8_type, signed(-128))
            .unwrap()
            .integer_value(),
        Some((i8_type, IntegerValue::Signed(127)))
    );
    assert!(matches!(
        ScalarTerm::integer_bitwise_not(u8_type, signed(1)),
        Err(PropositionError::IntegerBitwiseNotTypeMismatch { .. })
    ));
    assert!(matches!(
        ScalarTerm::integer_bitwise_and(u8_type, unsigned(1), signed(1)),
        Err(PropositionError::IntegerOperandTypeMismatch { .. })
    ));
}

#[test]
fn wrapping_shifts_reduce_counts_modulo_the_value_width() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    assert_eq!(
        u8_type.wrapping_shift_left(
            IntegerValue::Unsigned(1),
            u16_type,
            IntegerValue::Unsigned(9),
        ),
        Some(IntegerValue::Unsigned(2))
    );
    assert_eq!(
        i8_type.wrapping_shift_right(
            IntegerValue::Signed(-8),
            u16_type,
            IntegerValue::Unsigned(9),
        ),
        Some(IntegerValue::Signed(-4))
    );
    assert_eq!(
        u8_type.wrapping_shift_left(IntegerValue::Unsigned(1), i8_type, IntegerValue::Signed(-1),),
        Some(IntegerValue::Unsigned(128))
    );

    let u6_type = IntegerType::new(IntegerSign::Unsigned, 6).expect("u6");
    assert_eq!(
        u6_type.wrapping_shift_left(
            IntegerValue::Unsigned(1),
            u16_type,
            IntegerValue::Unsigned(7),
        ),
        Some(IntegerValue::Unsigned(2))
    );

    let term = ScalarTerm::wrapping_integer_shift_left(
        u8_type,
        u16_type,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(1)).unwrap(),
        ScalarTerm::integer(u16_type, IntegerValue::Unsigned(9)).unwrap(),
    )
    .expect("independently typed count");
    assert_eq!(
        term.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(2)))
    );
}

#[test]
fn exact_right_shift_bounds_preserve_carriers_and_count_obligations() {
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let signed = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let count_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    let counts = (IntegerValue::Signed(1), IntegerValue::Signed(63));
    assert_eq!(
        unsigned.exact_shift_right_bounds(
            (
                IntegerValue::Unsigned(0),
                IntegerValue::Unsigned(u64::MAX.into())
            ),
            count_type,
            counts,
        ),
        Some((
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(i64::MAX as u128)
        ))
    );
    let values = (IntegerValue::Signed(-8), IntegerValue::Signed(7));
    let counts = (IntegerValue::Signed(1), IntegerValue::Signed(3));
    let expected = (-8_i128..=7)
        .flat_map(|value| (1..=3).map(move |count| value >> count))
        .collect::<Vec<_>>();
    assert_eq!(
        signed.exact_shift_right_bounds(values, count_type, counts),
        Some((
            IntegerValue::Signed(*expected.iter().min().expect("results")),
            IntegerValue::Signed(*expected.iter().max().expect("results")),
        ))
    );
    for invalid in [
        (IntegerValue::Signed(-1), IntegerValue::Signed(3)),
        (IntegerValue::Signed(1), IntegerValue::Signed(8)),
        (IntegerValue::Signed(3), IntegerValue::Signed(1)),
        (IntegerValue::Unsigned(1), IntegerValue::Unsigned(3)),
    ] {
        assert_eq!(
            signed.exact_shift_right_bounds(values, count_type, invalid),
            None
        );
    }
    assert_eq!(
        signed.exact_shift_right_bounds((values.1, values.0), count_type, counts),
        None
    );
}

#[test]
fn exact_left_shift_bounds_preserve_carriers_and_count_obligations() {
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let signed = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let count_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    assert_eq!(
        unsigned.exact_shift_left_bounds(
            (
                IntegerValue::Unsigned(0),
                IntegerValue::Unsigned(i64::MAX as u128)
            ),
            count_type,
            (IntegerValue::Signed(1), IntegerValue::Signed(1)),
        ),
        Some((
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(u64::MAX as u128 - 1)
        ))
    );
    let values = (IntegerValue::Signed(-8), IntegerValue::Signed(7));
    let counts = (IntegerValue::Signed(1), IntegerValue::Signed(3));
    let expected = (-8_i128..=7)
        .flat_map(|value| (1..=3).map(move |count| value * (1_i128 << count)))
        .collect::<Vec<_>>();
    assert_eq!(
        signed.exact_shift_left_bounds(values, count_type, counts),
        Some((
            IntegerValue::Signed(*expected.iter().min().expect("results")),
            IntegerValue::Signed(*expected.iter().max().expect("results")),
        ))
    );
    for invalid in [
        (IntegerValue::Signed(-1), IntegerValue::Signed(3)),
        (IntegerValue::Signed(1), IntegerValue::Signed(8)),
        (IntegerValue::Signed(3), IntegerValue::Signed(1)),
        (IntegerValue::Unsigned(1), IntegerValue::Unsigned(3)),
    ] {
        assert_eq!(
            signed.exact_shift_left_bounds(values, count_type, invalid),
            None
        );
    }
    assert_eq!(
        signed.exact_shift_left_bounds((values.1, values.0), count_type, counts),
        None
    );
    assert_eq!(
        signed.exact_shift_left_bounds((IntegerValue::Signed(-17), values.1), count_type, counts,),
        None
    );
    assert_eq!(
        unsigned.exact_shift_left_bounds(
            (
                IntegerValue::Unsigned(0),
                IntegerValue::Unsigned(u64::MAX.into())
            ),
            count_type,
            (IntegerValue::Signed(1), IntegerValue::Signed(1)),
        ),
        None
    );
}

#[test]
fn exact_right_shifts_require_an_in_range_nonnegative_count() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let i16_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");

    assert_eq!(
        u8_type.exact_shift_right(
            IntegerValue::Unsigned(0b1000_0000),
            i16_type,
            IntegerValue::Signed(7),
        ),
        Some(IntegerValue::Unsigned(1))
    );
    assert_eq!(
        i8_type.exact_shift_right(IntegerValue::Signed(-8), i16_type, IntegerValue::Signed(2),),
        Some(IntegerValue::Signed(-2))
    );
    assert_eq!(
        u8_type.exact_shift_right(
            IntegerValue::Unsigned(1),
            i16_type,
            IntegerValue::Signed(-1),
        ),
        None
    );
    assert_eq!(
        u8_type.exact_shift_right(IntegerValue::Unsigned(1), i16_type, IntegerValue::Signed(8),),
        None
    );

    let term = ScalarTerm::exact_integer_shift_right(
        u8_type,
        i16_type,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(128)).unwrap(),
        ScalarTerm::integer(i16_type, IntegerValue::Signed(7)).unwrap(),
    )
    .expect("exact right shift with an independently typed count");
    assert_eq!(
        term.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(1)))
    );
}

#[test]
fn exact_left_shifts_require_a_legal_count_and_representable_result() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let i16_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");

    assert_eq!(
        u8_type.exact_shift_left(IntegerValue::Unsigned(1), i16_type, IntegerValue::Signed(7),),
        Some(IntegerValue::Unsigned(128))
    );
    assert_eq!(
        u8_type.exact_shift_left(IntegerValue::Unsigned(2), i16_type, IntegerValue::Signed(7),),
        None
    );
    assert_eq!(
        i8_type.exact_shift_left(IntegerValue::Signed(-1), i16_type, IntegerValue::Signed(7),),
        Some(IntegerValue::Signed(-128))
    );
    assert_eq!(
        i8_type.exact_shift_left(IntegerValue::Signed(1), i16_type, IntegerValue::Signed(-1),),
        None
    );

    let term = ScalarTerm::exact_integer_shift_left(
        u8_type,
        i16_type,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(1)).unwrap(),
        ScalarTerm::integer(i16_type, IntegerValue::Signed(7)).unwrap(),
    )
    .expect("exact left shift with an independently typed count");
    assert_eq!(
        term.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(128)))
    );
}

#[test]
fn proposition_context_rejects_value_type_reinterpretation() {
    let id = ValueId::new(7).expect("value identity");
    let i32_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32 type");
    let context = PropositionContext::from_value_types([(id, ScalarType::Integer(i32_type))])
        .expect("value context");
    let proposition = Proposition::Equal(
        ScalarTerm::value(id, ScalarType::Boolean),
        ScalarTerm::boolean(true),
    );
    assert!(matches!(
        context.validate(&proposition),
        Err(PropositionError::ValueTypeMismatch { .. })
    ));
}

#[test]
fn wrapping_add_reduces_at_the_declared_width_for_all_edge_shapes() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.wrapping_add(IntegerValue::Unsigned(200), IntegerValue::Unsigned(100)),
        Some(IntegerValue::Unsigned(44))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.wrapping_add(IntegerValue::Signed(120), IntegerValue::Signed(20)),
        Some(IntegerValue::Signed(-116))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.wrapping_add(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(1)),
        Some(IntegerValue::Unsigned(0))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.wrapping_add(IntegerValue::Signed(i128::MAX), IntegerValue::Signed(1)),
        Some(IntegerValue::Signed(i128::MIN))
    );
}

#[test]
fn exact_add_rejects_sums_outside_the_declared_carrier() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.exact_add(IntegerValue::Unsigned(200), IntegerValue::Unsigned(55)),
        Some(IntegerValue::Unsigned(255))
    );
    assert_eq!(
        u8_type.exact_add(IntegerValue::Unsigned(200), IntegerValue::Unsigned(56)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.exact_add(IntegerValue::Signed(120), IntegerValue::Signed(7)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.exact_add(IntegerValue::Signed(-120), IntegerValue::Signed(-9)),
        None
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.exact_add(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(1)),
        None
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.exact_add(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(-1)),
        None
    );
}

#[test]
fn exact_sub_rejects_differences_outside_the_declared_carrier() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.exact_sub(IntegerValue::Unsigned(5), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(0))
    );
    assert_eq!(
        u8_type.exact_sub(IntegerValue::Unsigned(4), IntegerValue::Unsigned(5)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.exact_sub(IntegerValue::Signed(-120), IntegerValue::Signed(8)),
        Some(IntegerValue::Signed(-128))
    );
    assert_eq!(
        i8_type.exact_sub(IntegerValue::Signed(-121), IntegerValue::Signed(8)),
        None
    );
    assert_eq!(
        i8_type.exact_sub(IntegerValue::Signed(120), IntegerValue::Signed(-7)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.exact_sub(IntegerValue::Signed(121), IntegerValue::Signed(-7)),
        None
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.exact_sub(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1)),
        None
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.exact_sub(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(1)),
        None
    );
}

#[test]
fn exact_wide_products_preserve_cross_limb_carries_and_signed_endpoints() {
    use bignum::BigInt;

    let unsigned = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
    let factor = ScalarTerm::integer_literal(unsigned, BigInt::from_u128(u128::MAX)).unwrap();
    let square = ScalarTerm::exact_integer_multiply(unsigned, factor.clone(), factor).unwrap();
    let one = BigInt::from_u64(1);
    let expected = one.shl_bits(256).sub(&one.shl_bits(129)).add(&one);
    assert_eq!(square.integer_big(), Some((unsigned, expected)));
    let two = ScalarTerm::integer(unsigned, IntegerValue::Unsigned(2)).unwrap();
    let overflow = ScalarTerm::exact_integer_multiply(unsigned, two, square).unwrap();
    assert_eq!(overflow.integer_big(), None);

    let signed = IntegerType::new(IntegerSign::Signed, 201).unwrap();
    let magnitude = one.shl_bits(100);
    let positive = ScalarTerm::integer_literal(signed, magnitude.clone()).unwrap();
    let negative = ScalarTerm::integer_literal(signed, magnitude.negate()).unwrap();
    let minimum = ScalarTerm::exact_integer_multiply(signed, negative.clone(), positive).unwrap();
    assert_eq!(
        minimum.integer_big(),
        Some((signed, one.shl_bits(200).negate()))
    );
    let opposite = ScalarTerm::exact_integer_multiply(signed, negative.clone(), negative).unwrap();
    assert_eq!(opposite.integer_big(), None);
    let zero = ScalarTerm::integer(signed, IntegerValue::Signed(0)).unwrap();
    let invalid = ScalarTerm::exact_integer_multiply(signed, opposite, zero).unwrap();
    assert_eq!(invalid.integer_big(), None);
}

#[test]
fn exact_mul_rejects_products_outside_the_declared_carrier() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.exact_mul(IntegerValue::Unsigned(51), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(255))
    );
    assert_eq!(
        u8_type.exact_mul(IntegerValue::Unsigned(52), IntegerValue::Unsigned(5)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.exact_mul(IntegerValue::Signed(-42), IntegerValue::Signed(3)),
        Some(IntegerValue::Signed(-126))
    );
    assert_eq!(
        i8_type.exact_mul(IntegerValue::Signed(-43), IntegerValue::Signed(3)),
        None
    );
    assert_eq!(
        i8_type.exact_mul(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        None
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.exact_mul(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(2)),
        None
    );
    let term = ScalarTerm::exact_integer_multiply(
        u8_type,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(51)).unwrap(),
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(5)).unwrap(),
    )
    .expect("exact multiply term");
    assert_eq!(
        term.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(255)))
    );
}

#[test]
fn exact_wide_division_truncates_and_rejects_undefined_quotients() {
    use bignum::BigInt;

    let signed = IntegerType::new(IntegerSign::Signed, 256).unwrap();
    let one = BigInt::from_u64(1);
    let whole = one.shl_bits(132).add(&one.shl_bits(64));
    let divisor = one.shl_bits(69).add(&one);
    let residual = one.shl_bits(64).add(&BigInt::from_u64(7));
    let numerator = whole.mul(&divisor).add(&residual).negate();
    let dividend = ScalarTerm::integer_literal(signed, numerator).unwrap();
    for (factor, expected) in [(divisor.clone(), whole.negate()), (divisor.negate(), whole)] {
        let operand = ScalarTerm::integer_literal(signed, factor).unwrap();
        let quotient =
            ScalarTerm::exact_integer_divide(signed, dividend.clone(), operand.clone()).unwrap();
        let remainder =
            ScalarTerm::exact_integer_remainder(signed, dividend.clone(), operand).unwrap();
        assert_eq!(quotient.integer_big(), Some((signed, expected)));
        assert_eq!(remainder.integer_big(), Some((signed, residual.negate())));
    }

    let narrow = IntegerType::new(IntegerSign::Signed, 201).unwrap();
    let minimum = ScalarTerm::integer_literal(narrow, one.shl_bits(200).negate()).unwrap();
    for value in [-1, 0] {
        let operand = ScalarTerm::integer(narrow, IntegerValue::Signed(value)).unwrap();
        let quotient =
            ScalarTerm::exact_integer_divide(narrow, minimum.clone(), operand.clone()).unwrap();
        let remainder =
            ScalarTerm::exact_integer_remainder(narrow, minimum.clone(), operand).unwrap();
        assert_eq!(quotient.integer_big(), None);
        assert_eq!(remainder.integer_big(), None);
    }
}

#[test]
fn exact_div_rejects_zero_and_signed_overflow() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.exact_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(51))
    );
    assert_eq!(
        u8_type.exact_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.exact_div(IntegerValue::Signed(-127), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.exact_div(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        None
    );
}

#[test]
fn exact_rem_is_truncating_and_rejects_undefined_quotients() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.exact_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(0))
    );
    assert_eq!(
        u8_type.exact_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.exact_rem(IntegerValue::Signed(-127), IntegerValue::Signed(5)),
        Some(IntegerValue::Signed(-2))
    );
    assert_eq!(
        i8_type.exact_rem(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        None
    );
}

#[test]
fn wide_shifts_check_exact_results_and_reduce_the_full_count() {
    use bignum::BigInt;

    let signed = IntegerType::new(IntegerSign::Signed, 130).unwrap();
    let one = BigInt::from_u64(1);
    let minimum = one.shl_bits(129).negate();
    let literal = |value| ScalarTerm::integer_literal(signed, value).unwrap();
    let small = |value| literal(BigInt::from_i64(value));
    let exact =
        ScalarTerm::exact_integer_shift_left(signed, signed, small(-1), small(129)).unwrap();
    let overflow =
        ScalarTerm::exact_integer_shift_left(signed, signed, small(1), small(129)).unwrap();
    let wrapped =
        ScalarTerm::wrapping_integer_shift_left(signed, signed, small(1), small(-1)).unwrap();
    let cleared =
        ScalarTerm::wrapping_integer_shift_left(signed, signed, literal(minimum.clone()), small(1))
            .unwrap();
    let rounded = ScalarTerm::exact_integer_shift_right(
        signed,
        signed,
        literal(minimum.add(&one)),
        small(65),
    )
    .unwrap();
    let aligned =
        ScalarTerm::exact_integer_shift_right(signed, signed, exact.clone(), small(65)).unwrap();
    let extended =
        ScalarTerm::wrapping_integer_shift_right(signed, signed, wrapped.clone(), small(-1))
            .unwrap();
    let invalid =
        ScalarTerm::exact_integer_shift_right(signed, signed, literal(minimum.clone()), small(-1))
            .unwrap();
    assert_eq!(exact.integer_big(), Some((signed, minimum.clone())));
    assert_eq!(overflow.integer_big(), None);
    assert_eq!(wrapped.integer_big(), Some((signed, minimum)));
    assert_eq!(cleared.integer_big(), small(0).integer_big());
    assert_eq!(
        rounded.integer_big(),
        Some((signed, one.shl_bits(64).negate()))
    );
    assert_eq!(aligned.integer_big(), rounded.integer_big());
    assert_eq!(extended.integer_big(), small(-1).integer_big());
    assert_eq!(invalid.integer_big(), None);

    let close_to_power = literal(BigInt::from_u128(u128::MAX).negate());
    let carried =
        ScalarTerm::exact_integer_shift_right(signed, signed, close_to_power, small(64)).unwrap();
    assert_eq!(carried.integer_big(), rounded.integer_big());

    let narrow = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
    let value = |bits| ScalarTerm::integer(narrow, IntegerValue::Unsigned(bits)).unwrap();
    let positive = one.shl_bits(128);
    let negative = positive.negate();
    let left = ScalarTerm::wrapping_integer_shift_left(
        narrow,
        signed,
        value(1),
        literal(positive.clone()),
    )
    .unwrap();
    let right =
        ScalarTerm::wrapping_integer_shift_right(narrow, signed, left.clone(), literal(negative))
            .unwrap();
    let invalid =
        ScalarTerm::exact_integer_shift_right(narrow, signed, value(512), literal(positive))
            .unwrap();
    assert_eq!(left.integer_big(), value(512).integer_big());
    assert_eq!(right.integer_big(), value(32).integer_big());
    assert_eq!(invalid.integer_big(), None);

    let wide = IntegerType::new(IntegerSign::Unsigned, 130).unwrap();
    let pair = ScalarTerm::integer(wide, IntegerValue::Unsigned(0x8000_0000_0000_0001)).unwrap();
    let shifted =
        ScalarTerm::exact_integer_shift_left(wide, signed, pair.clone(), small(65)).unwrap();
    let restored =
        ScalarTerm::exact_integer_shift_right(wide, signed, shifted.clone(), small(65)).unwrap();
    assert_eq!(
        shifted.integer_big(),
        Some((wide, one.shl_bits(128).add(&one.shl_bits(65))))
    );
    assert_eq!(restored.integer_big(), pair.integer_big());
}

#[test]
fn wide_bitwise_terms_use_only_the_carrier_bits() {
    use bignum::BigInt;

    let signed = IntegerType::new(IntegerSign::Signed, 130).unwrap();
    let one = BigInt::from_u64(1);
    let minimum = one.shl_bits(129).negate();
    let maximum = minimum.negate().sub(&one);
    let literal = |value: &BigInt| ScalarTerm::integer_literal(signed, value.clone()).unwrap();
    let inverted = ScalarTerm::integer_bitwise_not(signed, literal(&minimum)).unwrap();
    let all_bits =
        ScalarTerm::integer_bitwise_xor(signed, inverted.clone(), literal(&minimum)).unwrap();
    let isolated =
        ScalarTerm::integer_bitwise_and(signed, all_bits.clone(), literal(&minimum)).unwrap();
    let incremented =
        ScalarTerm::integer_bitwise_or(signed, literal(&minimum), literal(&one)).unwrap();
    let restored = ScalarTerm::integer_bitwise_not(signed, literal(&maximum)).unwrap();
    assert_eq!(inverted.integer_big(), Some((signed, maximum.clone())));
    assert_eq!(all_bits.integer_big(), Some((signed, one.negate())));
    assert_eq!(isolated.integer_big(), Some((signed, minimum.clone())));
    assert_eq!(incremented.integer_big(), Some((signed, maximum.negate())));
    assert_eq!(restored.integer_big(), Some((signed, minimum)));

    let unsigned = IntegerType::new(IntegerSign::Unsigned, 97).unwrap();
    let literal = |value| ScalarTerm::integer_literal(unsigned, value).unwrap();
    let zero = literal(BigInt::from_u64(0));
    let low = literal(BigInt::from_u64(u64::MAX));
    let maximum = one.shl_bits(97).sub(&one);
    let high = maximum.sub(&BigInt::from_u64(u64::MAX));
    let inverted = ScalarTerm::integer_bitwise_not(unsigned, zero.clone()).unwrap();
    let upper = ScalarTerm::integer_bitwise_xor(unsigned, inverted.clone(), low.clone()).unwrap();
    let joined = ScalarTerm::integer_bitwise_or(unsigned, upper.clone(), low.clone()).unwrap();
    let disjoint =
        ScalarTerm::integer_bitwise_and(unsigned, literal(high.clone()), low.clone()).unwrap();
    assert_eq!(inverted.integer_big(), Some((unsigned, maximum.clone())));
    assert_eq!(upper.integer_big(), Some((unsigned, high)));
    assert_eq!(joined.integer_big(), Some((unsigned, maximum.clone())));
    assert_eq!(disjoint.integer_big(), zero.integer_big());
    let overflow = ScalarTerm::exact_integer_add(unsigned, literal(maximum), low).unwrap();
    let masked = ScalarTerm::integer_bitwise_and(unsigned, overflow, zero).unwrap();
    assert_eq!(masked.integer_big(), None);
}

#[test]
fn wide_arithmetic_policies_respect_carrier_bounds() {
    use bignum::BigInt;

    type Operation =
        fn(IntegerType, ScalarTerm, ScalarTerm) -> Result<ScalarTerm, PropositionError>;
    let signed = IntegerType::new(IntegerSign::Signed, 129).unwrap();
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let one = BigInt::from_u64(1);
    let minus_one = one.negate();
    let zero = BigInt::from_u64(0);
    let minimum = one.shl_bits(128).negate();
    let maximum = BigInt::from_u128(u128::MAX);
    let successor = maximum.negate();
    let add: [Operation; 2] = [
        ScalarTerm::wrapping_integer_add,
        ScalarTerm::saturating_integer_add,
    ];
    let subtract: [Operation; 2] = [
        ScalarTerm::wrapping_integer_subtract,
        ScalarTerm::saturating_integer_subtract,
    ];
    let multiply: [Operation; 2] = [
        ScalarTerm::wrapping_integer_multiply,
        ScalarTerm::saturating_integer_multiply,
    ];
    for (carrier, [wrap, saturate], left, right, wrapped, saturated) in [
        (signed, add, &maximum, &one, &minimum, &maximum),
        (signed, subtract, &minimum, &one, &maximum, &minimum),
        (signed, multiply, &minimum, &minus_one, &minimum, &maximum),
        (signed, multiply, &maximum, &maximum, &one, &maximum),
        (signed, multiply, &minimum, &maximum, &minimum, &minimum),
        (signed, add, &minimum, &one, &successor, &successor),
        (unsigned, add, &maximum, &one, &zero, &maximum),
        (unsigned, subtract, &zero, &one, &maximum, &zero),
        (unsigned, multiply, &maximum, &maximum, &one, &maximum),
    ] {
        for (operation, expected) in [(wrap, wrapped), (saturate, saturated)] {
            let left = ScalarTerm::integer_literal(carrier, left.clone()).unwrap();
            let right = ScalarTerm::integer_literal(carrier, right.clone()).unwrap();
            let result = operation(carrier, left, right).unwrap();
            assert_eq!(result.integer_big(), Some((carrier, expected.clone())));
        }
    }

    let literal = |value| ScalarTerm::integer_literal(unsigned, value).unwrap();
    let overflow = ScalarTerm::exact_integer_add(unsigned, literal(maximum), literal(one)).unwrap();
    let invalid = ScalarTerm::wrapping_integer_multiply(unsigned, overflow, literal(zero)).unwrap();
    assert_eq!(invalid.integer_big(), None);
}

#[test]
fn wide_division_policies_distinguish_the_signed_endpoints() {
    use bignum::BigInt;

    type Operation =
        fn(IntegerType, ScalarTerm, ScalarTerm) -> Result<ScalarTerm, PropositionError>;
    let signed = IntegerType::new(IntegerSign::Signed, 129).unwrap();
    let minimum = BigInt::from_u64(1).shl_bits(128).negate();
    let dividend = ScalarTerm::integer_literal(signed, minimum.clone()).unwrap();
    let minus_one = ScalarTerm::integer(signed, IntegerValue::Signed(-1)).unwrap();
    let zero = ScalarTerm::integer(signed, IntegerValue::Signed(0)).unwrap();
    for (operation, expected) in [
        (ScalarTerm::wrapping_integer_divide as Operation, minimum),
        (
            ScalarTerm::saturating_integer_divide,
            BigInt::from_u128(u128::MAX),
        ),
        (ScalarTerm::wrapping_integer_remainder, BigInt::from_u64(0)),
        (
            ScalarTerm::saturating_integer_remainder,
            BigInt::from_u64(0),
        ),
    ] {
        let defined = operation(signed, dividend.clone(), minus_one.clone()).unwrap();
        assert_eq!(defined.integer_big(), Some((signed, expected)));
        let undefined = operation(signed, dividend.clone(), zero.clone()).unwrap();
        assert_eq!(undefined.integer_big(), None);
    }
}

#[test]
fn wrapping_div_reduces_the_signed_minimum_quotient_overflow() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.wrapping_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(51))
    );
    assert_eq!(
        u8_type.wrapping_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.wrapping_div(IntegerValue::Signed(-127), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.wrapping_div(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(-128))
    );
}

#[test]
fn wrapping_rem_reduces_the_signed_minimum_quotient_overflow_to_zero() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.wrapping_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(0))
    );
    assert_eq!(
        u8_type.wrapping_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.wrapping_rem(IntegerValue::Signed(-127), IntegerValue::Signed(5)),
        Some(IntegerValue::Signed(-2))
    );
    assert_eq!(
        i8_type.wrapping_rem(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(0))
    );
}

#[test]
fn saturating_div_clamps_the_signed_minimum_quotient_overflow() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.saturating_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(51))
    );
    assert_eq!(
        u8_type.saturating_div(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.saturating_div(IntegerValue::Signed(-127), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.saturating_div(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(127))
    );
}

#[test]
fn saturating_rem_reduces_the_signed_minimum_quotient_overflow_to_zero() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.saturating_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(5)),
        Some(IntegerValue::Unsigned(0))
    );
    assert_eq!(
        u8_type.saturating_rem(IntegerValue::Unsigned(255), IntegerValue::Unsigned(0)),
        None
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.saturating_rem(IntegerValue::Signed(-127), IntegerValue::Signed(5)),
        Some(IntegerValue::Signed(-2))
    );
    assert_eq!(
        i8_type.saturating_rem(IntegerValue::Signed(-128), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(0))
    );
}

#[test]
fn saturating_add_clamps_at_declared_signed_and_unsigned_bounds() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.saturating_add(IntegerValue::Unsigned(200), IntegerValue::Unsigned(100)),
        Some(IntegerValue::Unsigned(255))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.saturating_add(IntegerValue::Signed(120), IntegerValue::Signed(20)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.saturating_add(IntegerValue::Signed(-120), IntegerValue::Signed(-20)),
        Some(IntegerValue::Signed(-128))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.saturating_add(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(1)),
        Some(IntegerValue::Unsigned(u128::MAX))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.saturating_add(IntegerValue::Signed(i128::MAX), IntegerValue::Signed(1)),
        Some(IntegerValue::Signed(i128::MAX))
    );
    assert_eq!(
        i128_type.saturating_add(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(i128::MIN))
    );
}

#[test]
fn wrapping_subtract_reduces_at_the_declared_width_for_all_edge_shapes() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.wrapping_sub(IntegerValue::Unsigned(5), IntegerValue::Unsigned(10)),
        Some(IntegerValue::Unsigned(251))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.wrapping_sub(IntegerValue::Signed(-120), IntegerValue::Signed(20)),
        Some(IntegerValue::Signed(116))
    );
    assert_eq!(
        i8_type.wrapping_sub(IntegerValue::Signed(120), IntegerValue::Signed(-20)),
        Some(IntegerValue::Signed(-116))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.wrapping_sub(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1)),
        Some(IntegerValue::Unsigned(u128::MAX))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.wrapping_sub(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(1)),
        Some(IntegerValue::Signed(i128::MAX))
    );
}

#[test]
fn saturating_subtract_clamps_at_declared_signed_and_unsigned_bounds() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.saturating_sub(IntegerValue::Unsigned(5), IntegerValue::Unsigned(10)),
        Some(IntegerValue::Unsigned(0))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.saturating_sub(IntegerValue::Signed(-120), IntegerValue::Signed(20)),
        Some(IntegerValue::Signed(-128))
    );
    assert_eq!(
        i8_type.saturating_sub(IntegerValue::Signed(120), IntegerValue::Signed(-20)),
        Some(IntegerValue::Signed(127))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.saturating_sub(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1)),
        Some(IntegerValue::Unsigned(0))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.saturating_sub(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(1)),
        Some(IntegerValue::Signed(i128::MIN))
    );
    assert_eq!(
        i128_type.saturating_sub(IntegerValue::Signed(i128::MAX), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(i128::MAX))
    );
}

#[test]
fn wrapping_multiply_reduces_at_the_declared_width_for_all_edge_shapes() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.wrapping_mul(IntegerValue::Unsigned(20), IntegerValue::Unsigned(13)),
        Some(IntegerValue::Unsigned(4))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.wrapping_mul(IntegerValue::Signed(20), IntegerValue::Signed(7)),
        Some(IntegerValue::Signed(-116))
    );
    assert_eq!(
        i8_type.wrapping_mul(IntegerValue::Signed(-20), IntegerValue::Signed(7)),
        Some(IntegerValue::Signed(116))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.wrapping_mul(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(2)),
        Some(IntegerValue::Unsigned(u128::MAX - 1))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.wrapping_mul(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(-1)),
        Some(IntegerValue::Signed(i128::MIN))
    );
}

#[test]
fn deeply_nested_terms_validate_off_the_call_stack() {
    const DEPTH: usize = 100_000;

    let mut math = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
    for _ in 0..DEPTH {
        math = IntegerMathTerm::Add(
            Box::new(math),
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        );
    }
    assert_eq!(math.validate(), Ok(()));
    std::mem::forget(math);

    let mut scalar = ScalarTerm::boolean(true);
    for _ in 0..DEPTH {
        scalar = ScalarTerm::BooleanNot {
            operand: Box::new(scalar),
        };
    }
    assert_eq!(scalar.validate(), Ok(()));
    std::mem::forget(scalar);

    let mut bad_scalar = ScalarTerm::integer(
        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
        IntegerValue::Unsigned(1),
    )
    .expect("u8 literal");
    for _ in 0..DEPTH {
        bad_scalar = ScalarTerm::BooleanNot {
            operand: Box::new(bad_scalar),
        };
    }
    assert_eq!(
        bad_scalar.validate(),
        Err(PropositionError::BooleanNotTypeMismatch(
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"))
        ))
    );
    std::mem::forget(bad_scalar);

    let mut proposition = Proposition::Truth;
    for _ in 0..DEPTH {
        proposition = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(proposition),
        };
    }
    assert_eq!(proposition.validate(), Ok(()));
    let context = PropositionContext::from_value_types([]).expect("empty context");
    assert_eq!(context.validate(&proposition), Ok(()));
    std::mem::forget(proposition);

    let mut proof_term = ProofTerm::Formal { position: 0 };
    for _ in 0..DEPTH {
        proof_term = ProofTerm::Construction {
            type_identity: "Nat".to_owned(),
            case_identity: None,
            fields: vec![ProofTermField {
                field_identity: "pred".to_owned(),
                term: proof_term,
            }],
        };
    }
    assert_eq!(proof_term.validate(), Ok(()));
    std::mem::forget(proof_term);
}

#[test]
fn deeply_nested_terms_evaluate_off_the_call_stack() {
    const DEPTH: usize = 100_000;
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");

    let mut integer = ScalarTerm::integer(u8_type, IntegerValue::Unsigned(1)).expect("u8 literal");
    for _ in 0..DEPTH {
        integer = ScalarTerm::IntegerBitwiseNot {
            scalar_type: u8_type,
            operand: Box::new(integer),
        };
    }
    assert_eq!(
        integer.integer_value(),
        Some((u8_type, IntegerValue::Unsigned(1)))
    );
    std::mem::forget(integer);

    let mut boolean = ScalarTerm::boolean(true);
    for _ in 0..DEPTH {
        boolean = ScalarTerm::BooleanNot {
            operand: Box::new(boolean),
        };
    }
    assert_eq!(boolean.boolean_value(), Some(true));
    std::mem::forget(boolean);

    let mut deep_integer =
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(0)).expect("u8 literal");
    for _ in 0..DEPTH {
        deep_integer = ScalarTerm::IntegerBitwiseNot {
            scalar_type: u8_type,
            operand: Box::new(deep_integer),
        };
    }
    let equal = ScalarTerm::IntegerEqual {
        scalar_type: u8_type,
        left: Box::new(deep_integer),
        right: Box::new(
            ScalarTerm::integer(u8_type, IntegerValue::Unsigned(0)).expect("u8 literal"),
        ),
    };
    assert_eq!(equal.boolean_value(), Some(true));
    std::mem::forget(equal);
}

#[test]
fn saturating_multiply_clamps_at_declared_signed_and_unsigned_bounds() {
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    assert_eq!(
        u8_type.saturating_mul(IntegerValue::Unsigned(20), IntegerValue::Unsigned(13)),
        Some(IntegerValue::Unsigned(255))
    );
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        i8_type.saturating_mul(IntegerValue::Signed(20), IntegerValue::Signed(7)),
        Some(IntegerValue::Signed(127))
    );
    assert_eq!(
        i8_type.saturating_mul(IntegerValue::Signed(-20), IntegerValue::Signed(7)),
        Some(IntegerValue::Signed(-128))
    );
    let u128_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    assert_eq!(
        u128_type.saturating_mul(IntegerValue::Unsigned(u128::MAX), IntegerValue::Unsigned(2),),
        Some(IntegerValue::Unsigned(u128::MAX))
    );
    let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    assert_eq!(
        i128_type.saturating_mul(IntegerValue::Signed(i128::MIN), IntegerValue::Signed(-1),),
        Some(IntegerValue::Signed(i128::MAX))
    );
}

#[test]
fn wide_integer_conversions_preserve_the_mathematical_value() {
    use bignum::BigInt;

    let unsigned = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
    let signed = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let unbounded = IntegerType::unbounded(IntegerSign::Signed);
    let narrow = IntegerType::new(IntegerSign::Signed, 201).unwrap();
    let power = BigInt::from_u64(1).shl_bits(200);
    let source = ScalarTerm::integer_literal(unsigned, power.clone()).unwrap();
    let widened = ScalarTerm::integer_widen(unsigned, signed, source).unwrap();
    assert_eq!(widened.integer_big(), Some((signed, power.clone())));
    let lifted = ScalarTerm::integer_widen(signed, unbounded, widened).unwrap();
    let restored = ScalarTerm::integer_exact_cast(unbounded, unsigned, lifted.clone()).unwrap();
    assert_eq!(restored.integer_big(), Some((unsigned, power.clone())));
    let overflow = ScalarTerm::integer_exact_cast(unbounded, narrow, lifted).unwrap();
    assert_eq!(overflow.integer_big(), None);
    let negative = ScalarTerm::integer_literal(unbounded, power.negate()).unwrap();
    let minimum = ScalarTerm::integer_exact_cast(unbounded, narrow, negative).unwrap();
    assert_eq!(minimum.integer_big(), Some((narrow, power.negate())));
    let underflow = ScalarTerm::integer_exact_cast(narrow, unsigned, minimum).unwrap();
    assert_eq!(underflow.integer_big(), None);

    let word = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let wider = IntegerType::new(IntegerSign::Signed, 65).unwrap();
    let maximum = IntegerValue::Unsigned(u128::from(u64::MAX));
    let compact = ScalarTerm::integer(word, maximum).unwrap();
    let promoted = ScalarTerm::integer_widen(word, wider, compact).unwrap();
    assert_eq!(
        promoted.integer_value(),
        Some((wider, IntegerValue::Signed(i128::from(u64::MAX))))
    );
    let round_trip = ScalarTerm::integer_exact_cast(wider, word, promoted).unwrap();
    assert_eq!(round_trip.integer_value(), Some((word, maximum)));
}

#[test]
fn wide_integer_comparisons_keep_the_mathematical_order() {
    use bignum::BigInt;

    let unsigned = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
    let signed = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let one = BigInt::from_u64(1);
    let wide = one.shl_bits(200);
    let positive = ScalarTerm::integer_literal(unsigned, wide.clone()).unwrap();
    let same = ScalarTerm::integer_literal(signed, wide.clone()).unwrap();
    let larger = ScalarTerm::integer_literal(unsigned, wide.add(&one)).unwrap();
    let negative = ScalarTerm::integer_literal(signed, wide.negate()).unwrap();
    let smaller = ScalarTerm::integer_literal(signed, wide.add(&one).negate()).unwrap();
    let compact = ScalarTerm::integer(unsigned, IntegerValue::Unsigned(u128::MAX)).unwrap();
    let sum = ScalarTerm::exact_integer_add(
        unsigned,
        positive.clone(),
        ScalarTerm::integer(unsigned, IntegerValue::Unsigned(1)).unwrap(),
    )
    .unwrap();
    for (comparison, expected) in [
        (
            ScalarTerm::integer_equal(unsigned, positive.clone(), same.clone()),
            true,
        ),
        (
            ScalarTerm::integer_equal(unsigned, sum, larger.clone()),
            true,
        ),
        (ScalarTerm::integer_less_than(signed, same, larger), true),
        (
            ScalarTerm::integer_less_or_equal(unsigned, positive.clone(), compact.clone()),
            false,
        ),
        (
            ScalarTerm::integer_less_than(unsigned, compact, positive),
            true,
        ),
        (
            ScalarTerm::integer_less_than(signed, smaller, negative),
            true,
        ),
    ] {
        let mut term = comparison.unwrap();
        assert_eq!(term.boolean_value(), Some(expected));
        for _ in 0..64 {
            term = ScalarTerm::BooleanNot {
                operand: Box::new(term),
            };
        }
        assert_eq!(term.boolean_value(), Some(expected));
    }
}

#[test]
fn wide_comparisons_require_closed_admitted_operands() {
    use bignum::BigInt;

    let signed = IntegerType::unbounded(IntegerSign::Signed);
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let magnitude = BigInt::from_u128(u128::MAX);
    let wide = ScalarTerm::integer_literal(signed, magnitude.clone()).unwrap();
    let compact = ScalarTerm::integer_literal(unsigned, magnitude).unwrap();
    assert_eq!(
        ScalarTerm::integer_equal(signed, wide.clone(), compact)
            .unwrap()
            .boolean_value(),
        Some(true)
    );
    for right in [
        ScalarTerm::value(ValueId::FIRST, ScalarType::Integer(unsigned)),
        ScalarTerm::integer(
            IntegerType::address(128).unwrap(),
            IntegerValue::Unsigned(1),
        )
        .unwrap(),
        ScalarTerm::Integer {
            scalar_type: unsigned,
            value: IntegerValue::Signed(1),
        },
        ScalarTerm::WideInteger {
            scalar_type: unsigned,
            value: Box::new(BigInt::from_u64(1).shl_bits(128)),
        },
    ] {
        let comparison = ScalarTerm::IntegerLessOrEqual {
            scalar_type: signed,
            left: Box::new(wide.clone()),
            right: Box::new(right),
        };
        assert_eq!(comparison.boolean_value(), None);
    }
}

#[test]
fn mixed_integer_comparisons_preserve_both_carriers_and_mathematical_values() {
    use std::cmp::Ordering;
    let signed = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    for (left, right, expected) in [
        (-1, 10, Ordering::Less),
        (-1, u64::MAX as u128, Ordering::Less),
        (0, 0, Ordering::Equal),
        (10, 10, Ordering::Equal),
        (10, 9, Ordering::Greater),
        (i64::MAX as i128, u64::MAX as u128, Ordering::Less),
    ] {
        let left = IntegerValue::Signed(left);
        let right = IntegerValue::Unsigned(right);
        assert_eq!(signed.compare_with(left, unsigned, right), Some(expected));
        assert_eq!(
            unsigned.compare_with(right, signed, left),
            Some(expected.reverse())
        );
        let left = ScalarTerm::integer(signed, left).unwrap();
        let right = ScalarTerm::integer(unsigned, right).unwrap();
        for (term, value) in [
            (
                ScalarTerm::integer_equal(signed, left.clone(), right.clone()).unwrap(),
                expected.is_eq(),
            ),
            (
                ScalarTerm::integer_less_than(signed, left.clone(), right.clone()).unwrap(),
                expected.is_lt(),
            ),
            (
                ScalarTerm::integer_less_or_equal(signed, left, right).unwrap(),
                !expected.is_gt(),
            ),
        ] {
            assert!(term.validate().is_ok());
            assert_eq!(term.boolean_value(), Some(value));
        }
    }
    let narrow = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    assert_eq!(
        narrow.compare_with(
            IntegerValue::Signed(128),
            unsigned,
            IntegerValue::Unsigned(0)
        ),
        None
    );
    assert_eq!(
        signed.compare_with(
            IntegerValue::Unsigned(1),
            unsigned,
            IntegerValue::Unsigned(1)
        ),
        None
    );
    let left = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(signed));
    let right = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(unsigned));
    assert!(ScalarTerm::integer_less_than(unsigned, left.clone(), right.clone()).is_err());
    assert!(ScalarTerm::integer_equal(signed, left.clone(), ScalarTerm::Boolean(false)).is_err());
    let forged = ScalarTerm::IntegerLessThan {
        scalar_type: unsigned,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    assert!(forged.validate().is_err());
    let comparison = ScalarTerm::integer_less_than(signed, left, right).unwrap();
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(signed)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(unsigned)),
    ])
    .unwrap();
    context
        .validate(&comparison.mathematical_comparison(true).unwrap())
        .unwrap();
    let forged_context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(signed)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(signed)),
    ])
    .unwrap();
    assert!(
        forged_context
            .validate(&comparison.mathematical_comparison(true).unwrap())
            .is_err()
    );
}

#[test]
fn exact_address_subtraction_preserves_roles_and_wide_operand_ranges() {
    let address = IntegerType::address(64).unwrap();
    let wide_address = IntegerType::address(128).unwrap();
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let literal =
        |carrier, value| ScalarTerm::integer(carrier, IntegerValue::Unsigned(value)).unwrap();
    for (result, left_type, left, right_type, right, expected) in [
        (address, address, 4096, count, 16, Some(4080)),
        (count, address, 4096, address, 4000, Some(96)),
        (
            count,
            wide_address,
            (1u128 << 100) + 96,
            wide_address,
            1u128 << 100,
            Some(96),
        ),
        (count, wide_address, 1u128 << 100, wide_address, 0, None),
        (count, address, 4000, address, 4096, None),
    ] {
        let term = ScalarTerm::exact_integer_subtract(
            result,
            literal(left_type, left),
            literal(right_type, right),
        )
        .unwrap();
        assert!(term.validate().is_ok());
        assert_eq!(
            term.integer_value(),
            expected.map(|value| (result, IntegerValue::Unsigned(value)))
        );
    }
    for (result, left, right) in [
        (address, address, address),
        (count, count, address),
        (address, count, count),
        (count, address, count),
        (count, address, wide_address),
    ] {
        assert!(
            ScalarTerm::exact_integer_subtract(result, literal(left, 10), literal(right, 1))
                .is_err()
        );
    }
    assert!(!address.can_widen_to(count));
    assert!(!count.can_widen_to(address));
}

#[test]
fn exact_address_conversion_preserves_value_without_assuming_width_order() {
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let signed = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let narrow_address = IntegerType::address(32).unwrap();
    let wide_address = IntegerType::address(128).unwrap();
    assert!(count.can_exact_cast_to(narrow_address));
    assert!(wide_address.can_exact_cast_to(count));
    assert_eq!(
        count.exact_cast_value_to(narrow_address, IntegerValue::Unsigned(4096)),
        Some(IntegerValue::Unsigned(4096))
    );
    assert_eq!(
        count.exact_cast_value_to(narrow_address, IntegerValue::Unsigned(1u128 << 32)),
        None
    );
    assert_eq!(
        signed.exact_cast_value_to(narrow_address, IntegerValue::Signed(-1)),
        None
    );
    assert_eq!(
        wide_address.exact_cast_value_to(count, IntegerValue::Unsigned(1u128 << 100)),
        None
    );
    assert_eq!(
        wide_address.exact_cast_value_to(count, IntegerValue::Unsigned(4096)),
        Some(IntegerValue::Unsigned(4096))
    );
    assert!(!narrow_address.can_exact_cast_to(wide_address));
    assert!(!count.can_widen_to(narrow_address));
    assert!(!wide_address.can_widen_to(count));
}

#[test]
fn address_math_embedding_preserves_exact_context_type() {
    let address = IntegerType::address(64).unwrap();
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let identity = ValueId::new(1).unwrap();
    let term = IntegerMathTerm::MathValue {
        source_type: address,
        value: identity,
    };
    assert!(term.validate().is_ok());
    let proposition = Proposition::IntegerMathEqual(term.clone(), term);
    let address_context =
        PropositionContext::from_value_types([(identity, ScalarType::Integer(address))]).unwrap();
    let count_context =
        PropositionContext::from_value_types([(identity, ScalarType::Integer(count))]).unwrap();
    assert!(address_context.validate(&proposition).is_ok());
    assert!(count_context.validate(&proposition).is_err());
}

#[test]
fn wrapping_and_saturating_binary_terms_share_the_operand_carrier_rule() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let wide = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let operand = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(byte));
    let mismatched = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
    let constructors: [fn(
        IntegerType,
        ScalarTerm,
        ScalarTerm,
    ) -> Result<ScalarTerm, PropositionError>; 6] = [
        ScalarTerm::wrapping_integer_add,
        ScalarTerm::saturating_integer_add,
        ScalarTerm::wrapping_integer_subtract,
        ScalarTerm::saturating_integer_subtract,
        ScalarTerm::wrapping_integer_multiply,
        ScalarTerm::saturating_integer_multiply,
    ];
    for constructor in constructors {
        let term = constructor(byte, operand.clone(), operand.clone()).expect("carried operands");
        assert_eq!(term.validate(), Ok(()));
        assert!(constructor(wide, operand.clone(), operand.clone()).is_err());
    }
    assert_eq!(
        ScalarTerm::wrapping_integer_add(byte, mismatched.clone(), operand.clone()),
        Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(byte),
            left: ScalarType::Boolean,
            right: ScalarType::Integer(byte),
        })
    );
    assert_eq!(
        ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: byte,
            left: Box::new(mismatched),
            right: Box::new(operand),
        }
        .validate(),
        Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(byte),
            left: ScalarType::Boolean,
            right: ScalarType::Integer(byte),
        })
    );
}

#[test]
fn integer_comparisons_share_the_operand_rule_and_error() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let signed = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let operand = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(byte));
    let bool_operand = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
    let peer = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(signed));
    let constructors: [fn(
        IntegerType,
        ScalarTerm,
        ScalarTerm,
    ) -> Result<ScalarTerm, PropositionError>; 3] = [
        ScalarTerm::integer_equal,
        ScalarTerm::integer_less_than,
        ScalarTerm::integer_less_or_equal,
    ];
    for constructor in constructors {
        let term = constructor(byte, operand.clone(), peer.clone()).expect("non-address peer");
        assert_eq!(term.validate(), Ok(()));
        assert_eq!(
            constructor(byte, bool_operand.clone(), operand.clone()),
            Err(PropositionError::IntegerOperandTypeMismatch {
                expected: ScalarType::Integer(byte),
                left: ScalarType::Boolean,
                right: ScalarType::Integer(byte),
            })
        );
    }
    assert_eq!(
        ScalarTerm::IntegerEqual {
            scalar_type: byte,
            left: Box::new(bool_operand),
            right: Box::new(operand),
        }
        .validate(),
        Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(byte),
            left: ScalarType::Boolean,
            right: ScalarType::Integer(byte),
        })
    );
}

#[test]
fn finite_math_embedding_preserves_policy_and_nested_value_context() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let value = ValueId::new(1).unwrap();
    let scalar = ScalarTerm::WrappingIntegerAdd {
        scalar_type: byte,
        left: Box::new(ScalarTerm::value(value, ScalarType::Integer(byte))),
        right: Box::new(ScalarTerm::integer(byte, IntegerValue::Unsigned(1)).unwrap()),
    };
    let embedded = IntegerMathTerm::embed(scalar.clone()).unwrap();
    assert_eq!(embedded, IntegerMathTerm::Embed(Box::new(scalar)));
    let mut proposition = Proposition::IntegerMathEqual(embedded.clone(), embedded);
    let context =
        PropositionContext::from_value_types([(value, ScalarType::Integer(byte))]).unwrap();
    assert_eq!(context.validate(&proposition), Ok(()));
    let wrong_context =
        PropositionContext::from_value_types([(value, ScalarType::Boolean)]).unwrap();
    assert!(wrong_context.validate(&proposition).is_err());
    let mut visited = Vec::new();
    assert!(proposition.visit_value_ids(|identity| visited.push(identity)));
    assert_eq!(visited, [value, value]);
    let replacement = ValueId::new(2).unwrap();
    proposition.remap_value_ids(|_| replacement);
    assert!(proposition.any_value_id(|identity| identity == replacement));
    assert!(!proposition.any_value_id(|identity| identity == value));
    assert_eq!(
        IntegerMathTerm::Embed(Box::new(ScalarTerm::boolean(true))).validate(),
        Err(PropositionError::IntegerMathEmbeddingNotInteger),
    );
    assert_eq!(
        IntegerMathTerm::Embed(Box::new(ScalarTerm::value(
            value,
            ScalarType::Integer(byte)
        )))
        .validate(),
        Err(PropositionError::NonCanonicalIntegerMathEmbedding),
    );
}

#[test]
fn byte_predicate_observations_retain_exact_subject_without_asserting_truth() {
    use crate::{
        ByteSequencePredicate as Predicate, CanonicalStructuralPathSegment as Segment, PlaceId,
        StructuralFieldId,
    };
    let root = PlaceId::new(1).unwrap();
    let path = vec![
        Segment::Field(StructuralFieldId::new(2).unwrap()),
        Segment::FixedIndex(3),
    ];
    let term = ScalarTerm::byte_sequence_predicate(Predicate::ValidUtf8, root, path.clone());
    assert_eq!(term.scalar_type(), ScalarType::Boolean);
    assert_eq!(term.boolean_value(), None);
    assert_eq!(term.integer_value(), None);
    assert_eq!(term.validate(), Ok(()));
    assert!(!term.any_value_id(|_| true));
    let proposition = Proposition::Equal(term.clone(), ScalarTerm::boolean(true));
    assert!(!proposition.visit_value_ids(|_| panic!("byte observation has no scalar ID")));
    assert_eq!(
        PropositionContext::default().validate(&proposition),
        Err(PropositionError::UnknownStructuralPlace(root))
    );
    for changed in [
        ScalarTerm::byte_sequence_predicate(Predicate::NoNul, root, path.clone()),
        ScalarTerm::byte_sequence_predicate(Predicate::ValidUtf8, PlaceId::new(4).unwrap(), path),
        ScalarTerm::byte_sequence_predicate(Predicate::ValidUtf8, root, vec![]),
    ] {
        assert_ne!(term, changed);
        assert_eq!(changed.validate(), Ok(()));
        assert_eq!(changed.boolean_value(), None);
    }
}

#[test]
fn deep_logical_clone_and_exact_equality_use_default_stack() {
    std::thread::spawn(|| {
        fn nested(last: Proposition) -> Proposition {
            let mut value = last;
            for depth in 0..8192 {
                value = match depth % 3 {
                    0 => Proposition::Conjunction(vec![Proposition::Truth, value]),
                    1 => Proposition::Disjunction(vec![Proposition::Falsehood, value]),
                    _ => Proposition::Implication {
                        premise: Box::new(Proposition::Truth),
                        conclusion: Box::new(value),
                    },
                };
            }
            value
        }
        let original = nested(Proposition::Truth);
        let copied = original.clone();
        assert!(
            copied == original,
            "owned copy retains every constructor and ordered member"
        );
        assert!(original == copied, "exact equality remains symmetric");
        let changed = nested(Proposition::Falsehood);
        assert!(
            original != changed,
            "the deepest leaf remains part of exact equality"
        );
        assert!(changed != copied);
        use std::hash::{Hash, Hasher};
        let mut original_hash = std::collections::hash_map::DefaultHasher::new();
        let mut copy_hash = std::collections::hash_map::DefaultHasher::new();
        original.hash(&mut original_hash);
        copied.hash(&mut copy_hash);
        assert_eq!(
            original_hash.finish(),
            copy_hash.finish(),
            "deep exact equality retains the complete hash contract"
        );
    })
    .join()
    .expect("logical clone/equality and ordinary teardown use the default stack");
}

#[test]
fn logical_value_copy_keeps_invalid_shapes_order_and_exact_subjects() {
    use std::hash::{Hash, Hasher};
    fn fingerprint(value: &Proposition) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }
    let (zero, one) = predicate_exchange_alternatives();
    let cases = vec![
        Proposition::Truth,
        Proposition::Falsehood,
        zero.clone(),
        one.clone(),
        Proposition::Atom(crate::PropositionId::new(1).unwrap()),
        Proposition::Atom(crate::PropositionId::new(2).unwrap()),
        Proposition::Conjunction(Vec::new()),
        Proposition::Disjunction(vec![zero.clone()]),
        Proposition::Conjunction(vec![zero.clone(), one.clone()]),
        Proposition::Conjunction(vec![one.clone(), zero.clone()]),
        Proposition::Disjunction(vec![zero.clone(), one.clone()]),
        Proposition::Implication {
            premise: Box::new(zero.clone()),
            conclusion: Box::new(one.clone()),
        },
        Proposition::Implication {
            premise: Box::new(one.clone()),
            conclusion: Box::new(zero.clone()),
        },
    ];
    for (index, value) in cases.iter().enumerate() {
        let copied = value.clone();
        assert!(
            copied == *value,
            "copy keeps even malformed logical values for the validator"
        );
        assert_eq!(
            fingerprint(&copied),
            fingerprint(value),
            "unchanged derived hash sees exactly the same fields"
        );
        assert_eq!(copied.cmp(value), std::cmp::Ordering::Equal);
        for (other_index, other) in cases.iter().enumerate() {
            assert_eq!(
                copied == *other,
                index == other_index,
                "constructor, arity, member order and subject identity remain exact"
            );
        }
    }
}

#[test]
fn logical_hash_keeps_the_derived_ordered_field_protocol() {
    use std::hash::{Hash, Hasher};
    #[derive(Default)]
    struct Trace(Vec<(u8, Vec<u8>)>);
    impl Hasher for Trace {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0.push((0, bytes.to_vec()));
        }
        fn write_usize(&mut self, value: usize) {
            self.0.push((1, value.to_ne_bytes().to_vec()));
        }
        fn write_isize(&mut self, value: isize) {
            self.0.push((2, value.to_ne_bytes().to_vec()));
        }
    }
    #[derive(Hash)]
    struct DerivedFields<T>(std::mem::Discriminant<Proposition>, T);
    let (zero, one) = predicate_exchange_alternatives();
    let values = vec![
        Proposition::Truth,
        Proposition::Falsehood,
        Proposition::Atom(crate::PropositionId::new(1).unwrap()),
        zero.clone(),
        one.clone(),
        Proposition::Conjunction(Vec::new()),
        Proposition::Disjunction(vec![zero.clone()]),
        Proposition::Conjunction(vec![zero.clone(), one.clone()]),
        Proposition::Disjunction(vec![one.clone(), zero.clone(), one.clone()]),
        Proposition::Implication {
            premise: Box::new(Proposition::Conjunction(vec![zero.clone(), one.clone()])),
            conclusion: Box::new(Proposition::Disjunction(vec![one, zero])),
        },
    ];
    for value in values {
        let tag = std::mem::discriminant(&value);
        let mut derived = Trace::default();
        match &value {
            Proposition::Truth | Proposition::Falsehood => {
                DerivedFields(tag, ()).hash(&mut derived)
            }
            Proposition::Atom(identity) => DerivedFields(tag, identity).hash(&mut derived),
            Proposition::Equal(left, right) => DerivedFields(tag, (left, right)).hash(&mut derived),
            Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                DerivedFields(tag, children).hash(&mut derived)
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => DerivedFields(tag, (premise, conclusion)).hash(&mut derived),
            _ => unreachable!("the fixtures cover exact atoms and every logical field shape"),
        }
        let mut actual = Trace::default();
        value.hash(&mut actual);
        assert_eq!(
            actual.0, derived.0,
            "tag, length-prefix hook and ordered field writes match derive without a hardcoded nonportable hash"
        );
    }
}

#[test]
fn retained_float_bits_evaluate_inside_integer_expressions() {
    use crate::{IeeeFloatFormat, IeeeFloatValue};

    // Structural substitution can close an existing projection without
    // passing the rebuilt term through the folding constructor.
    for (literal, expected) in [
        (IeeeFloatValue::Binary32(0x8000_0000), 0x8000_0000),
        (
            IeeeFloatValue::Binary64(0xfff0_0000_0000_0042),
            0xfff0_0000_0000_0042,
        ),
    ] {
        let format = literal.format();
        let scalar_type = format.bits_type();
        let mut bits = ScalarTerm::IeeeFloatBits {
            format,
            operand: Box::new(ScalarTerm::IeeeFloatLiteral(literal)),
        };
        let value = IntegerValue::Unsigned(expected);
        assert_eq!(bits.integer_value(), Some((scalar_type, value)));
        // An even number of complements reaches the iterative evaluator
        // and leaves the expected bits unchanged.
        for _ in 0..64 {
            bits = ScalarTerm::IntegerBitwiseNot {
                scalar_type,
                operand: Box::new(bits),
            };
        }
        let comparison = ScalarTerm::IntegerEqual {
            scalar_type,
            left: Box::new(bits),
            right: Box::new(ScalarTerm::integer(scalar_type, value).unwrap()),
        };
        assert_eq!(comparison.boolean_value(), Some(true));
    }

    let format = IeeeFloatFormat::Binary32;
    for operand in [
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0)),
        ScalarTerm::value(ValueId::FIRST, ScalarType::IeeeFloat(format)),
    ] {
        let projection = ScalarTerm::IeeeFloatBits {
            format,
            operand: Box::new(operand),
        };
        assert_eq!(projection.integer_value(), None);
    }
}

#[test]
fn float_bits_are_the_unsigned_integer_as_wide_as_the_format() {
    use crate::{IeeeFloatFormat, IeeeFloatValue};
    let float = ScalarTerm::value(
        ValueId::FIRST,
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
    );
    let bits = ScalarTerm::ieee_float_bits(IeeeFloatFormat::Binary32, float.clone())
        .expect("matching format");
    let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).expect("u32");
    assert_eq!(bits.scalar_type(), ScalarType::Integer(u32_type));
    assert!(ScalarTerm::ieee_float_bits(IeeeFloatFormat::Binary64, float).is_err());
    // A literal writes its bits, so a signaling NaN's payload survives.
    let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0xff80_0123));
    assert_eq!(
        ScalarTerm::ieee_float_bits(IeeeFloatFormat::Binary32, literal),
        ScalarTerm::integer(u32_type, IntegerValue::Unsigned(0xff80_0123)),
    );
    let wide = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x7ff4_0000_0000_0001));
    assert_eq!(
        ScalarTerm::ieee_float_bits(IeeeFloatFormat::Binary64, wide)
            .expect("matching format")
            .integer_value(),
        Some((
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
            IntegerValue::Unsigned(0x7ff4_0000_0000_0001)
        )),
    );
}

#[test]
fn quantified_record_inputs_are_scoped_to_their_body() {
    let binder = crate::PlaceId::new(9).unwrap();
    let field = crate::StructuralFieldId::new(1).unwrap();
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let read = ScalarTerm::structural_read(
        binder,
        vec![crate::ScalarReadProjection::Static(
            crate::CanonicalStructuralPathSegment::Field(field),
        )],
        scalar,
    )
    .unwrap();
    let body = Proposition::Equal(read.clone(), read);
    let quantified = Proposition::Universal {
        carrier: crate::StructuralTypeId::new(1).unwrap(),
        binder,
        body: Box::new(body.clone()),
    };
    let context = PropositionContext::default();
    assert_eq!(context.validate(&quantified), Ok(()));
    assert_eq!(
        context.validate(&Proposition::Conjunction(vec![quantified, body])),
        Err(PropositionError::UnknownStructuralPlace(binder))
    );
}

#[test]
fn proof_term_leaf_and_deep_nested_paths_preserve_validation_order_and_visits() {
    use crate::{ProofFormalScope, ProofTerm, ProofTermField, ValueId};

    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let leaf_scalar = ProofTerm::Scalar(ScalarTerm::Value {
        id: v1,
        scalar_type: ScalarType::Boolean,
    });
    assert_eq!(leaf_scalar.validate(), Ok(()));
    assert_eq!(leaf_scalar.clone(), leaf_scalar);
    assert_eq!(leaf_scalar.cmp(&leaf_scalar), std::cmp::Ordering::Equal);
    let mut visited = Vec::new();
    assert!(leaf_scalar.visit_value_ids(|id| {
        visited.push(id);
        true
    }));
    assert_eq!(visited, vec![v1]);

    let empty_arr = ProofTerm::Array {
        type_identity: "A".to_owned(),
        elements: Vec::new(),
    };
    assert_eq!(empty_arr.validate(), Ok(()));
    assert_eq!(empty_arr.clone(), empty_arr);

    // Build a deep nested construction + array tree to exercise iterative drop/clone/eq/cmp/validate.
    let mut deep = ProofTerm::Scalar(ScalarTerm::Value {
        id: v2,
        scalar_type: ScalarType::Boolean,
    });
    for depth in 0..64u32 {
        deep = if depth % 2 == 0 {
            ProofTerm::Array {
                type_identity: "Arr".to_owned(),
                elements: vec![leaf_scalar.clone(), deep],
            }
        } else {
            ProofTerm::Construction {
                type_identity: "Rec".to_owned(),
                case_identity: None,
                fields: vec![ProofTermField {
                    field_identity: "inner".to_owned(),
                    term: deep,
                }],
            }
        };
    }
    assert_eq!(deep.validate(), Ok(()));
    let cloned = deep.clone();
    assert_eq!(deep, cloned);
    assert_eq!(deep.cmp(&cloned), std::cmp::Ordering::Equal);
    let mut nested_ids = Vec::new();
    assert!(deep.visit_value_ids(|id| {
        nested_ids.push(id);
        true
    }));
    assert_eq!(nested_ids.last().copied(), Some(v2));

    let math_app = ProofTerm::MathematicalApplication {
        type_identity: "Proof".to_owned(),
        proof_evidence: vec![1],
        arguments: vec![crate::MathematicalArgument::Formal { position: 0 }],
        formal_scope: ProofFormalScope::Invocation,
    };
    assert_eq!(math_app.validate(), Ok(()));
    assert!(math_app < leaf_scalar);
}

#[test]
fn proposition_context_dedup_conflicts_and_deep_term_validation() {
    use crate::{PlaceId, StructuralPlaceKind};
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let v3 = ValueId::new(3).unwrap();
    let p1 = PlaceId::new(1).unwrap();
    let p2 = PlaceId::new(2).unwrap();

    // Unsorted inputs with exact duplicates deduplicate cleanly.
    let ctx = PropositionContext::from_value_types_and_places(
        [
            (v3, ScalarType::Integer(u32_ty)),
            (v1, ScalarType::Boolean),
            (v2, ScalarType::Integer(u32_ty)),
            (v1, ScalarType::Boolean),
        ],
        [
            (p2, StructuralPlaceKind::Parameter { position: 1 }),
            (p1, StructuralPlaceKind::Parameter { position: 0 }),
            (p2, StructuralPlaceKind::Parameter { position: 1 }),
        ],
    )
    .expect("unsorted duplicate-consistent context builds cleanly");

    // Conflicting value types preserve first/second order.
    assert_eq!(
        PropositionContext::from_value_types([
            (v2, ScalarType::Integer(u32_ty)),
            (v1, ScalarType::Boolean),
            (v2, ScalarType::Boolean),
        ]),
        Err(PropositionError::ConflictingValueType {
            id: v2,
            first: ScalarType::Integer(u32_ty),
            second: ScalarType::Boolean,
        })
    );

    // Conflicting structural place kinds preserve first/second order.
    assert_eq!(
        PropositionContext::from_value_types_and_places(
            [],
            [
                (p1, StructuralPlaceKind::Parameter { position: 0 }),
                (p1, StructuralPlaceKind::Result),
            ]
        ),
        Err(PropositionError::ConflictingStructuralPlaceKind {
            id: p1,
            first: StructuralPlaceKind::Parameter { position: 0 },
            second: StructuralPlaceKind::Result,
        })
    );

    // Deep scalar and integer-math expressions (> INLINE_PROP_VALIDATE_DEPTH = 32) validate cleanly.
    let mut deep_scalar = ScalarTerm::Value {
        id: v2,
        scalar_type: ScalarType::Integer(u32_ty),
    };
    for _ in 0..48 {
        deep_scalar = ScalarTerm::ExactIntegerAdd {
            scalar_type: u32_ty,
            left: Box::new(deep_scalar),
            right: Box::new(ScalarTerm::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(1),
            }),
        };
    }
    let eq_prop = Proposition::Equal(
        deep_scalar,
        ScalarTerm::Value {
            id: v3,
            scalar_type: ScalarType::Integer(u32_ty),
        },
    );
    assert_eq!(ctx.validate(&eq_prop), Ok(()));

    let mut deep_math = IntegerMathTerm::MathValue {
        source_type: u32_ty,
        value: v2,
    };
    for _ in 0..48 {
        deep_math = IntegerMathTerm::Add(
            Box::new(deep_math),
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        );
    }
    let math_prop = Proposition::IntegerMathLessThan(
        deep_math,
        IntegerMathTerm::MathValue {
            source_type: u32_ty,
            value: v3,
        },
    );
    assert_eq!(ctx.validate(&math_prop), Ok(()));
}

#[test]
fn scalar_term_value_queries_shallow_and_deep_short_circuit() {
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v1 = ValueId::new(1).unwrap();

    // Non-constant left operand short-circuits without evaluating constant right operand.
    let non_const_int = ScalarTerm::ExactIntegerAdd {
        scalar_type: u32_ty,
        left: Box::new(ScalarTerm::Value {
            id: v1,
            scalar_type: ScalarType::Integer(u32_ty),
        }),
        right: Box::new(ScalarTerm::Integer {
            scalar_type: u32_ty,
            value: IntegerValue::Unsigned(99),
        }),
    };
    assert_eq!(non_const_int.integer_big(), None);
    assert_eq!(non_const_int.integer_value(), None);

    // Deep constant integer and boolean chains (> INLINE_QUERY_DEPTH = 32) agree with iterative fallback.
    let mut sum = ScalarTerm::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(0),
    };
    for _ in 0..48u64 {
        sum = ScalarTerm::WrappingIntegerAdd {
            scalar_type: u32_ty,
            left: Box::new(sum),
            right: Box::new(ScalarTerm::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(1),
            }),
        };
    }
    assert_eq!(
        sum.integer_value(),
        Some((u32_ty, IntegerValue::Unsigned(48)))
    );

    let mut parity = ScalarTerm::Boolean(true);
    for _ in 0..49 {
        parity = ScalarTerm::BooleanNot {
            operand: Box::new(parity),
        };
    }
    assert_eq!(parity.boolean_value(), Some(false));
    let eq_chain = ScalarTerm::BooleanEqual {
        left: Box::new(parity),
        right: Box::new(ScalarTerm::Boolean(false)),
    };
    assert_eq!(eq_chain.boolean_value(), Some(true));
}

#[test]
fn proposition_ord_hash_and_context_validation_handle_deep_trees_and_universal_shadowing() {
    use crate::{PlaceId, StructuralPlaceKind, StructuralTypeId};
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    let hash_of = |proposition: &Proposition| {
        let mut hasher = DefaultHasher::new();
        proposition.hash(&mut hasher);
        hasher.finish()
    };

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let binder = PlaceId::new(9).unwrap();
    let carrier = StructuralTypeId::new(3).unwrap();

    let leaf_a = Proposition::Equal(
        ScalarTerm::value(v1, ScalarType::Integer(u32_ty)),
        ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(1)).unwrap(),
    );
    let leaf_b = Proposition::Equal(
        ScalarTerm::value(v1, ScalarType::Integer(u32_ty)),
        ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(2)).unwrap(),
    );

    let mut deep_a = leaf_a.clone();
    let mut deep_b = leaf_b.clone();
    for depth_index in 0..48 {
        match depth_index % 4 {
            0 => {
                deep_a = Proposition::Implication {
                    premise: Box::new(Proposition::Truth),
                    conclusion: Box::new(deep_a),
                };
                deep_b = Proposition::Implication {
                    premise: Box::new(Proposition::Truth),
                    conclusion: Box::new(deep_b),
                };
            }
            1 => {
                deep_a = Proposition::Conjunction(vec![Proposition::Truth, deep_a]);
                deep_b = Proposition::Conjunction(vec![Proposition::Truth, deep_b]);
            }
            2 => {
                deep_a = Proposition::Universal {
                    carrier,
                    binder,
                    body: Box::new(deep_a),
                };
                deep_b = Proposition::Universal {
                    carrier,
                    binder,
                    body: Box::new(deep_b),
                };
            }
            _ => {
                deep_a = Proposition::Boxed(Box::new(Proposition::Squash(Box::new(deep_a))));
                deep_b = Proposition::Boxed(Box::new(Proposition::Squash(Box::new(deep_b))));
            }
        }
    }

    let deep_a_copy = deep_a.clone();
    assert_eq!(deep_a.cmp(&deep_a), std::cmp::Ordering::Equal);
    assert_eq!(deep_a.cmp(&deep_a_copy), std::cmp::Ordering::Equal);
    assert_eq!(hash_of(&deep_a), hash_of(&deep_a_copy));
    assert_eq!(deep_a.cmp(&deep_b), std::cmp::Ordering::Less);
    assert_eq!(deep_b.cmp(&deep_a), std::cmp::Ordering::Greater);

    let ctx = PropositionContext::from_value_types([(v1, ScalarType::Integer(u32_ty))]).unwrap();
    assert_eq!(ctx.validate(&deep_a), Ok(()));

    // Universal binder must not leak to sibling after exiting scope.
    let binder_read = ScalarTerm::BooleanField {
        version: crate::ContentPlaceVersion::Current,
        root: binder,
        path: Vec::new(),
    };
    let scoped = Proposition::Conjunction(vec![
        Proposition::Universal {
            carrier,
            binder,
            body: Box::new(Proposition::Equal(
                binder_read.clone(),
                ScalarTerm::Boolean(true),
            )),
        },
        Proposition::Equal(binder_read, ScalarTerm::Boolean(true)),
    ]);
    assert_eq!(
        ctx.validate(&scoped),
        Err(PropositionError::UnknownStructuralPlace(binder))
    );

    // Outer place kind is restored when shadowed by a Universal binder.
    let outer_ctx = PropositionContext::from_value_types_and_places(
        [],
        [(binder, StructuralPlaceKind::Result)],
    )
    .unwrap();
    let entry_read = ScalarTerm::BooleanField {
        version: crate::ContentPlaceVersion::Entry,
        root: binder,
        path: Vec::new(),
    };
    let shadowed = Proposition::Conjunction(vec![
        Proposition::Universal {
            carrier,
            binder,
            body: Box::new(Proposition::Equal(
                entry_read.clone(),
                ScalarTerm::Boolean(true),
            )),
        },
        Proposition::Equal(entry_read, ScalarTerm::Boolean(true)),
    ]);
    assert_eq!(
        outer_ctx.validate(&shadowed),
        Err(PropositionError::EntryNonInputStructuralPlace(binder))
    );
}

#[test]
fn same_commutative_predicate_handles_self_and_duplicate_bitmask_edges() {
    let (zero, one) = predicate_exchange_alternatives();
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let subject = ScalarTerm::value(ValueId::FIRST, ScalarType::Integer(u8_type));
    let two = Proposition::Equal(
        subject,
        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(2)).unwrap(),
    );

    let left = Proposition::Conjunction(vec![zero.clone(), one.clone(), two.clone()]);
    let permuted = Proposition::Conjunction(vec![two.clone(), zero.clone(), one.clone()]);
    let missing_two = Proposition::Conjunction(vec![zero.clone(), one.clone(), zero.clone()]);
    assert!(left.same_commutative_predicate(&left));
    assert!(left.same_commutative_predicate(&permuted));
    assert!(!left.same_commutative_predicate(&missing_two));
    assert!(!missing_two.same_commutative_predicate(&left));
}

#[test]
fn clause_identity_validate_checks_projected_input_path_and_bounds() {
    use crate::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, PlaceId, ProjectedClauseInput,
        ScalarReadProjection, StructuralTypeId,
    };

    let structural = ClauseCarrier::Structural(StructuralTypeId::new(1).unwrap());
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let idx = Box::new(ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0)).unwrap());
    let root = PlaceId::new(1).unwrap();

    let missing_index = ClauseIdentity {
        values: vec![ClauseValue {
            carrier: structural,
            operand: ClauseOperand::ProjectedInput(ProjectedClauseInput {
                root,
                path: vec![ScalarReadProjection::Referent],
            }),
        }],
        left: 0,
        right: 0,
    };
    assert_eq!(
        missing_index.validate(),
        Err(PropositionError::InvalidClauseIdentity)
    );

    let with_extent = ClauseIdentity {
        values: vec![ClauseValue {
            carrier: structural,
            operand: ClauseOperand::ProjectedInput(ProjectedClauseInput {
                root,
                path: vec![
                    ScalarReadProjection::Index(idx.clone()),
                    ScalarReadProjection::Extent,
                ],
            }),
        }],
        left: 0,
        right: 0,
    };
    assert_eq!(
        with_extent.validate(),
        Err(PropositionError::InvalidClauseIdentity)
    );

    let valid_projected = ClauseIdentity {
        values: vec![ClauseValue {
            carrier: structural,
            operand: ClauseOperand::ProjectedInput(ProjectedClauseInput {
                root,
                path: vec![ScalarReadProjection::Index(idx)],
            }),
        }],
        left: 0,
        right: 0,
    };
    assert_eq!(valid_projected.validate(), Ok(()));
}

#[test]
fn scalar_term_ord_and_integer_math_validate_handle_deep_trees_and_big_fast_paths() {
    use crate::{PlaceId, ScalarReadProjection};

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let root = PlaceId::new(2).unwrap();

    let mut deep_left = ScalarTerm::value(v1, ScalarType::Integer(u32_ty));
    let mut deep_right = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(1)).unwrap();
    for depth_index in 0..48u64 {
        if depth_index % 3 == 0 {
            deep_left = ScalarTerm::StructuralRead {
                root,
                path: vec![ScalarReadProjection::Index(Box::new(deep_left))],
                scalar_type: ScalarType::Integer(u32_ty),
            };
            deep_right = ScalarTerm::StructuralRead {
                root,
                path: vec![ScalarReadProjection::Index(Box::new(deep_right))],
                scalar_type: ScalarType::Integer(u32_ty),
            };
        } else {
            deep_left = ScalarTerm::WrappingIntegerAdd {
                scalar_type: u32_ty,
                left: Box::new(deep_left),
                right: Box::new(ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(1)).unwrap()),
            };
            deep_right = ScalarTerm::WrappingIntegerAdd {
                scalar_type: u32_ty,
                left: Box::new(deep_right),
                right: Box::new(ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(1)).unwrap()),
            };
        }
    }
    let deep_left_copy = deep_left.clone();
    assert_eq!(deep_left.cmp(&deep_left), std::cmp::Ordering::Equal);
    assert_eq!(deep_left.cmp(&deep_left_copy), std::cmp::Ordering::Equal);
    assert_eq!(deep_left.cmp(&deep_right), std::cmp::Ordering::Less);
    assert_eq!(deep_right.cmp(&deep_left), std::cmp::Ordering::Greater);

    let mut deep_math = IntegerMathTerm::MathValue {
        source_type: u32_ty,
        value: v1,
    };
    for _ in 0..48 {
        deep_math = IntegerMathTerm::Add(
            Box::new(deep_math),
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        );
    }
    assert_eq!(deep_math.validate(), Ok(()));

    let invalid_deep = IntegerMathTerm::ShiftLeft {
        value: Box::new(deep_math),
        count: Box::new(IntegerMathTerm::Embed(Box::new(ScalarTerm::Boolean(true)))),
    };
    assert_eq!(
        invalid_deep.validate(),
        Err(PropositionError::IntegerMathEmbeddingNotInteger)
    );

    // BigInt wrap/saturate/div/rem fast paths and signed MIN / -1 edge cases.
    let i8_min = bignum::BigInt::from_i64(-128);
    let i8_max = bignum::BigInt::from_i64(127);
    let neg_one = bignum::BigInt::from_i64(-1);
    let in_range = bignum::BigInt::from_i64(42);
    assert_eq!(i8_ty.wrap_big(&in_range), Some(in_range.clone()));
    assert_eq!(i8_ty.saturate_big(&in_range), Some(in_range));
    assert_eq!(i8_ty.exact_rem_big(&i8_min, &neg_one), None);
    assert_eq!(
        i8_ty.wrapping_div_big(&i8_min, &neg_one),
        Some(i8_min.clone())
    );
    assert_eq!(
        i8_ty.wrapping_rem_big(&i8_min, &neg_one),
        Some(bignum::BigInt::zero())
    );
    assert_eq!(i8_ty.saturating_div_big(&i8_min, &neg_one), Some(i8_max));
}
