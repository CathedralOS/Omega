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
        let m1 = build_math(10);
        let m2 = m1.clone();
        let m3 = build_math(11);
        assert_eq!(m1, m2);
        assert_ne!(m1, m3);
        assert_eq!(m1.cmp(&m2), std::cmp::Ordering::Equal);
        assert_eq!(m1.cmp(&m3), std::cmp::Ordering::Less);
        assert_eq!(m3.cmp(&m1), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&m1), hash_of(&m2));
        drop(m1);
        drop(m2);
        drop(m3);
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
        let p1 = build_prop(0);
        let p2 = p1.clone();
        let p3 = build_prop(1);
        assert_eq!(p1, p2);
        assert_ne!(p1, p3);
        assert_eq!(p1.cmp(&p2), std::cmp::Ordering::Equal);
        assert_eq!(p1.cmp(&p3), std::cmp::Ordering::Less);
        assert_eq!(p3.cmp(&p1), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&p1), hash_of(&p2));
        drop(p1);
        drop(p2);
        drop(p3);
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
        let t1 = build_term(1);
        let t2 = t1.clone();
        let t3 = build_term(2);
        assert_eq!(t1, t2);
        assert_ne!(t1, t3);
        assert_eq!(t1.cmp(&t2), std::cmp::Ordering::Equal);
        assert_eq!(t1.cmp(&t3), std::cmp::Ordering::Less);
        assert_eq!(t3.cmp(&t1), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&t1), hash_of(&t2));
        // Drop directly on the 1 MiB stack without manual dismantling.
        drop(t1);
        drop(t2);
        drop(t3);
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
        let s1 = build_scalar("1");
        let s2 = s1.clone();
        let s3 = build_scalar("2");
        assert_eq!(s1, s2);
        assert_ne!(s1, s3);
        assert_eq!(s1.cmp(&s2), std::cmp::Ordering::Equal);
        assert_eq!(s1.cmp(&s3), std::cmp::Ordering::Less);
        assert_eq!(s3.cmp(&s1), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&s1), hash_of(&s2));
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::CountedQuantity,
            parameter: "Byte".into(),
        };
        let e1 = ContentProjectionExpression::CountedQuantity(s1);
        let e2 = ContentProjectionExpression::CountedQuantity(s2);
        assert_eq!(
            e1.report_fingerprint(&algebra),
            e2.report_fingerprint(&algebra)
        );
        // Drop directly on the 1 MiB stack without manual dismantling.
        drop(e1);
        drop(e2);
        drop(s3);
    });
}
