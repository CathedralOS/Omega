use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition,
    ScalarReadProjection, ScalarTerm, ScalarType,
};

const DEPTH: u64 = 32_768;

fn integer() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn literal(n: u64) -> ScalarTerm {
    ScalarTerm::integer(integer(), IntegerValue::Unsigned(n.into())).unwrap()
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
        for n in 1..=DEPTH {
            sum = ScalarTerm::ExactIntegerAdd {
                scalar_type: integer(),
                left: Box::new(sum),
                right: Box::new(literal(n)),
            };
        }
        let original = Proposition::Equal(sum, literal(7));
        let copy = original.clone();
        // Consume one level at a time so this tests copying independently of
        // the Rust stack used to compare, format or drop a tree.
        for premise in [original, copy] {
            let Proposition::Equal(mut sum, other) = premise else {
                panic!("expected equality")
            };
            assert_eq!(other, literal(7));
            for n in (1..=DEPTH).rev() {
                let ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } = sum
                else {
                    panic!("expected addition")
                };
                assert_eq!(scalar_type, integer());
                assert_eq!(*right, literal(n));
                sum = *left;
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
                let IntegerMathTerm::Subtract(left, right) = term else {
                    panic!("expected subtraction")
                };
                assert_eq!(*left, one());
                term = *right;
            }
            let IntegerMathTerm::Embed(mut read) = term else {
                panic!("expected an embedded scalar")
            };
            for _ in 0..DEPTH {
                let ScalarTerm::StructuralRead {
                    root: place,
                    mut path,
                    scalar_type,
                } = *read
                else {
                    panic!("expected an indexed read")
                };
                assert_eq!(place, root);
                assert_eq!(scalar_type, ScalarType::Integer(integer()));
                let Some(ScalarReadProjection::Index(child)) = path.pop() else {
                    panic!("expected the nested index")
                };
                assert_eq!(
                    path,
                    [
                        ScalarReadProjection::Index(Box::new(literal(2))),
                        ScalarReadProjection::Referent
                    ]
                );
                read = child;
            }
            assert_eq!(*read, literal(5));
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

fn dismantle_scalar_adds(mut term: ScalarTerm) {
    while let ScalarTerm::ExactIntegerAdd { left, .. } = term {
        term = *left;
    }
}

fn dismantle_indexed_reads(mut term: ScalarTerm) {
    while let ScalarTerm::StructuralRead { mut path, .. } = term {
        match path.pop() {
            Some(ScalarReadProjection::Index(child)) => term = *child,
            _ => break,
        }
    }
}

fn dismantle_math_subtracts(mut term: IntegerMathTerm) {
    while let IntegerMathTerm::Subtract(_, right) = term {
        term = *right;
    }
    if let IntegerMathTerm::Embed(scalar) = term {
        dismantle_indexed_reads(*scalar);
    }
}

fn dismantle_implications(mut prop: Proposition) {
    while let Proposition::Implication { conclusion, .. } = prop {
        prop = *conclusion;
    }
    if let Proposition::Equal(left, right) = prop {
        dismantle_scalar_adds(left);
        dismantle_scalar_adds(right);
    }
}

#[test]
fn deep_scalar_terms_compare_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_add = |seed: u64| {
            let mut sum = literal(seed);
            for n in 1..=DEPTH {
                sum = ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer(),
                    left: Box::new(sum),
                    right: Box::new(literal(n)),
                };
            }
            sum
        };
        let a = build_add(0);
        let b = a.clone();
        let c = build_add(1);
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(a.cmp(&b), std::cmp::Ordering::Equal);
        assert_eq!(a.cmp(&c), std::cmp::Ordering::Less);
        assert_eq!(c.cmp(&a), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&a), hash_of(&b));
        dismantle_scalar_adds(a);
        dismantle_scalar_adds(b);
        dismantle_scalar_adds(c);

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
        let r1 = build_read(5);
        let r2 = r1.clone();
        let r3 = build_read(6);
        assert_eq!(r1, r2);
        assert_ne!(r1, r3);
        assert_eq!(r1.cmp(&r2), std::cmp::Ordering::Equal);
        assert_eq!(r1.cmp(&r3), std::cmp::Ordering::Less);
        assert_eq!(r3.cmp(&r1), std::cmp::Ordering::Greater);
        assert_eq!(hash_of(&r1), hash_of(&r2));
        dismantle_indexed_reads(r1);
        dismantle_indexed_reads(r2);
        dismantle_indexed_reads(r3);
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
        dismantle_math_subtracts(m1);
        dismantle_math_subtracts(m2);
        dismantle_math_subtracts(m3);
    });
}

#[test]
fn deep_propositions_order_and_hash_on_one_megabyte_stack() {
    on_one_megabyte_stack(|| {
        let build_prop = |seed: u64| {
            let mut sum = literal(seed);
            for n in 1..=DEPTH {
                sum = ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer(),
                    left: Box::new(sum),
                    right: Box::new(literal(n)),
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
        dismantle_implications(p1);
        dismantle_implications(p2);
        dismantle_implications(p3);
    });
}
