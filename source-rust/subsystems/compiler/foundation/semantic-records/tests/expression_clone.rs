// Integration tests verifying that 32,768-deep `ScalarTerm`, `IntegerMathTerm`,
// `Proposition`, `ProofTerm`, and `ContentProjectionScalar` trees clone,
// compare, order, hash, fingerprint, and drop on 1-2 MiB thread stacks without
// overflowing the stack.

use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentProjectionExpression, ContentProjectionScalar,
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, PlaceId, ProofTerm, ProofTermField,
    Proposition, ScalarReadProjection, ScalarTerm, ScalarType,
};

const DEPTH: u64 = 32_768;

fn integer() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn literal(value: u64) -> ScalarTerm {
    ScalarTerm::integer(integer(), IntegerValue::Unsigned(value.into())).unwrap()
}

fn on_small_stack(test: fn()) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn cloning_a_deep_arithmetic_premise_preserves_every_operand() {
    on_small_stack(|| {
        let mut sum = literal(0);
        for operand_value in 1..=DEPTH {
            sum = ScalarTerm::ExactIntegerAdd {
                scalar_type: integer(),
                left: Box::new(sum),
                right: Box::new(literal(operand_value)),
            };
        }
        let original = Proposition::Equal(sum, literal(7));
        let copy = original.clone();
        // Consume one level at a time so this tests copying independently of
        // the Rust stack used to compare, format or drop a tree.
        for mut premise in [original, copy] {
            let Proposition::Equal(sum_slot, other) = &mut premise else {
                panic!("expected equality")
            };
            assert_eq!(*other, literal(7));
            let mut sum = std::mem::replace(sum_slot, ScalarTerm::Boolean(false));
            for operand_value in (1..=DEPTH).rev() {
                let ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } = &mut sum
                else {
                    panic!("expected addition")
                };
                assert_eq!(*scalar_type, integer());
                assert_eq!(right.as_ref(), &literal(operand_value));
                sum = std::mem::replace(left.as_mut(), ScalarTerm::Boolean(false));
            }
            assert_eq!(sum, literal(0));
        }
    });
}

#[test]
fn cloning_mathematical_terms_and_indexed_reads_preserves_nested_operands() {
    on_small_stack(|| {
        let root = PlaceId::new(1).unwrap();
        let mut index = literal(5);
        for _ in 0..DEPTH {
            index = ScalarTerm::StructuralRead {
                version: semantic_vocabulary::ContentPlaceVersion::Entry,
                root,
                path: vec![
                    ScalarReadProjection::Index(Box::new(literal(2))),
                    ScalarReadProjection::Referent,
                    ScalarReadProjection::Index(Box::new(index)),
                ],
                scalar_type: ScalarType::Integer(integer()),
            };
        }
        let mut math = IntegerMathTerm::Embed(Box::new(index));
        let one = || IntegerMathTerm::literal(IntegerValue::Unsigned(1));
        for _ in 0..DEPTH {
            math = IntegerMathTerm::Subtract(Box::new(one()), Box::new(math));
        }
        let copy = math.clone();
        for mut term in [math, copy] {
            for _ in 0..DEPTH {
                let IntegerMathTerm::Subtract(left, right) = &mut term else {
                    panic!("expected subtraction")
                };
                assert_eq!(left.as_ref(), &one());
                term = std::mem::replace(right.as_mut(), one());
            }
            let IntegerMathTerm::Embed(read) = &mut term else {
                panic!("expected an embedded scalar")
            };
            let mut read = std::mem::replace(read.as_mut(), literal(0));
            for _ in 0..DEPTH {
                let ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Entry,
                    root: place,
                    path,
                    scalar_type,
                } = &mut read
                else {
                    panic!("expected an indexed read")
                };
                assert_eq!(*place, root);
                assert_eq!(*scalar_type, ScalarType::Integer(integer()));
                let Some(ScalarReadProjection::Index(mut child)) = path.pop() else {
                    panic!("expected the nested index")
                };
                assert_eq!(
                    path.as_slice(),
                    [
                        ScalarReadProjection::Index(Box::new(literal(2))),
                        ScalarReadProjection::Referent
                    ]
                );
                read = std::mem::replace(child.as_mut(), ScalarTerm::Boolean(false));
            }
            assert_eq!(read, literal(5));
        }
    });
}

fn on_one_megabyte_stack(test: fn()) {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

fn hash_of(value: &impl std::hash::Hash) -> u64 {
    use std::hash::Hasher;
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

#[test]
fn deep_scalar_terms_compare_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_add = |seed: u64| {
            let mut sum = literal(seed);
            for operand_value in 1..=DEPTH {
                sum = ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer(),
                    left: Box::new(sum),
                    right: Box::new(literal(operand_value)),
                };
            }
            sum
        };
        let original_sum = build_add(0);
        let cloned_sum = original_sum.clone();
        let different_sum = build_add(1);
        assert_eq!(original_sum, cloned_sum);
        assert_ne!(original_sum, different_sum);
        assert_eq!(original_sum.cmp(&cloned_sum), std::cmp::Ordering::Equal);
        assert_eq!(original_sum.cmp(&different_sum), std::cmp::Ordering::Less);
        assert_eq!(
            different_sum.cmp(&original_sum),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_sum), hash_of(&cloned_sum));
        drop(original_sum);
        drop(cloned_sum);
        drop(different_sum);

        let root = PlaceId::new(1).unwrap();
        let build_read = |seed: u64| {
            let mut index = literal(seed);
            for _ in 0..DEPTH {
                index = ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path: vec![
                        ScalarReadProjection::Referent,
                        ScalarReadProjection::Index(Box::new(index)),
                    ],
                    scalar_type: ScalarType::Integer(integer()),
                };
            }
            index
        };
        let original_read = build_read(5);
        let cloned_read = original_read.clone();
        let different_read = build_read(6);
        assert_eq!(original_read, cloned_read);
        assert_ne!(original_read, different_read);
        assert_eq!(original_read.cmp(&cloned_read), std::cmp::Ordering::Equal);
        assert_eq!(original_read.cmp(&different_read), std::cmp::Ordering::Less);
        assert_eq!(
            different_read.cmp(&original_read),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_read), hash_of(&cloned_read));
        drop(original_read);
        drop(cloned_read);
        drop(different_read);
    });
}

#[test]
fn deep_integer_math_terms_compare_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let root = PlaceId::new(1).unwrap();
        let one = || IntegerMathTerm::literal(IntegerValue::Unsigned(1));
        let build_math = |seed: u64| {
            let mut index = literal(seed);
            for _ in 0..DEPTH {
                index = ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path: vec![ScalarReadProjection::Index(Box::new(index))],
                    scalar_type: ScalarType::Integer(integer()),
                };
            }
            let mut math = IntegerMathTerm::Embed(Box::new(index));
            for _ in 0..DEPTH {
                math = IntegerMathTerm::Subtract(Box::new(one()), Box::new(math));
            }
            math
        };
        let original_math = build_math(10);
        let cloned_math = original_math.clone();
        let different_math = build_math(11);
        assert_eq!(original_math, cloned_math);
        assert_ne!(original_math, different_math);
        assert_eq!(original_math.cmp(&cloned_math), std::cmp::Ordering::Equal);
        assert_eq!(original_math.cmp(&different_math), std::cmp::Ordering::Less);
        assert_eq!(
            different_math.cmp(&original_math),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_math), hash_of(&cloned_math));
        drop(original_math);
        drop(cloned_math);
        drop(different_math);
    });
}

#[test]
fn deep_propositions_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_prop = |seed: u64| {
            let mut sum = literal(seed);
            for operand_value in 1..=DEPTH {
                sum = ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer(),
                    left: Box::new(sum),
                    right: Box::new(literal(operand_value)),
                };
            }
            let mut prop = Proposition::Equal(sum, literal(7));
            for _ in 0..DEPTH {
                prop = Proposition::Implication {
                    premise: Box::new(Proposition::Truth),
                    conclusion: Box::new(prop),
                };
            }
            prop
        };
        let original_proposition = build_prop(0);
        let cloned_proposition = original_proposition.clone();
        let different_proposition = build_prop(1);
        assert_eq!(original_proposition, cloned_proposition);
        assert_ne!(original_proposition, different_proposition);
        assert_eq!(
            original_proposition.cmp(&cloned_proposition),
            std::cmp::Ordering::Equal
        );
        assert_eq!(
            original_proposition.cmp(&different_proposition),
            std::cmp::Ordering::Less
        );
        assert_eq!(
            different_proposition.cmp(&original_proposition),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_proposition), hash_of(&cloned_proposition));
        drop(original_proposition);
        drop(cloned_proposition);
        drop(different_proposition);
    });
}

#[test]
fn deep_integer_math_terms_drop_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let one = || IntegerMathTerm::literal(IntegerValue::Unsigned(1));
        let mut math = one();
        for _ in 0..DEPTH {
            math = IntegerMathTerm::Subtract(Box::new(one()), Box::new(math));
        }
        drop(math);
    });
}

#[test]
fn deep_proof_terms_clone_compare_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_term = |seed: u32| {
            let mut term = ProofTerm::Formal { position: seed };
            for nesting_level in 0..DEPTH {
                if nesting_level % 2 == 0 {
                    term = ProofTerm::Array {
                        type_identity: "A".into(),
                        elements: vec![term],
                    };
                } else {
                    term = ProofTerm::Construction {
                        type_identity: "Box".into(),
                        case_identity: None,
                        fields: vec![ProofTermField {
                            field_identity: "v".into(),
                            term,
                        }],
                    };
                }
            }
            term
        };
        let original_term = build_term(1);
        let cloned_term = original_term.clone();
        let different_term = build_term(2);
        assert_eq!(original_term, cloned_term);
        assert_ne!(original_term, different_term);
        assert_eq!(original_term.cmp(&cloned_term), std::cmp::Ordering::Equal);
        assert_eq!(original_term.cmp(&different_term), std::cmp::Ordering::Less);
        assert_eq!(
            different_term.cmp(&original_term),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_term), hash_of(&cloned_term));
        // Drop directly on the 1 MiB stack without manual dismantling.
        drop(original_term);
        drop(cloned_term);
        drop(different_term);
    });
}

#[test]
fn deep_content_scalars_clone_compare_order_hash_and_fingerprint_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_scalar = |seed: &str| {
            let mut scalar = ContentProjectionScalar::Natural(seed.into());
            for nesting_level in 0..DEPTH {
                if nesting_level % 2 == 0 {
                    scalar = ContentProjectionScalar::Successor(Box::new(scalar));
                } else {
                    scalar = ContentProjectionScalar::Add(
                        Box::new(ContentProjectionScalar::Natural("1".into())),
                        Box::new(scalar),
                    );
                }
            }
            scalar
        };
        let original_scalar = build_scalar("1");
        let cloned_scalar = original_scalar.clone();
        let different_scalar = build_scalar("2");
        assert_eq!(original_scalar, cloned_scalar);
        assert_ne!(original_scalar, different_scalar);
        assert_eq!(
            original_scalar.cmp(&cloned_scalar),
            std::cmp::Ordering::Equal
        );
        assert_eq!(
            original_scalar.cmp(&different_scalar),
            std::cmp::Ordering::Less
        );
        assert_eq!(
            different_scalar.cmp(&original_scalar),
            std::cmp::Ordering::Greater
        );
        assert_eq!(hash_of(&original_scalar), hash_of(&cloned_scalar));
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::Quantity,
            parameter: "Byte".into(),
        };
        let original_projection = ContentProjectionExpression::Quantity(original_scalar);
        let cloned_projection = ContentProjectionExpression::Quantity(cloned_scalar);
        assert_eq!(
            original_projection.report_fingerprint(&algebra),
            cloned_projection.report_fingerprint(&algebra)
        );
        // Drop directly on the 1 MiB stack without manual dismantling.
        drop(original_projection);
        drop(cloned_projection);
        drop(different_scalar);
    });
}
