// Tests integer affine witness checking across direct remainders, landed sibling literals, backward exact addition, and bitwise mask rejections.

use super::check_direct_witness;
use crate::affine_witness;
use crate::integer_rules::integer_affine::{
    IntegerAffineWitness, IntegerAffineWitnessError, check_integer_affine_witness,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
use crate::proof::assumption_proof;
use crate::test_dsl::{
    affine_bound_proof, bit_and, direct_affine_witness, exact_add, exact_mul, exact_rem, exact_sub,
    int_context, int_var, prop_eq, prop_le, prop_lt, signed_lit, signed_type, typed_context,
    unsigned_lit, unsigned_type, wrapping_rem,
};
use crate::{ProofNode, check_proof_evidence};
use semantic_vocabulary::{PropositionContext, ScalarType};
use std::slice::from_ref;

#[test]
fn direct_literal_remainder_maps_and_certifies_without_invented_definitions() {
    let integer_type = unsigned_type(32);
    let root = int_var(1, integer_type);
    let lit = |value| unsigned_lit(integer_type, value);
    let target = exact_rem(integer_type, root.clone(), lit(256));
    let context = int_context(1, integer_type);
    let witness = direct_affine_witness(root.clone(), target.clone());
    let form = check_integer_affine_witness(&context, &[], &witness).unwrap();
    let premise = prop_le(root, lit(57));
    let goal = prop_le(target.clone(), lit(57));
    assert_eq!(map_integer_affine_bound(&form, &premise), Ok(goal.clone()));
    let proof = affine_bound_proof(&goal, assumption_proof(premise.clone(), 0), witness);
    check_proof_evidence(&context, &goal, from_ref(&premise), &[], &proof)
        .expect("the direct expression bound independently checks");
    let false_goal = prop_le(target, lit(56));
    let false_proof = ProofNode {
        conclusion: false_goal.clone(),
        ..proof
    };
    assert!(check_proof_evidence(&context, &false_goal, &[premise], &[], &false_proof).is_err());
}

#[test]
fn direct_remainder_rejects_zero_divisors_and_unbound_or_mismatched_terms() {
    let integer_type = signed_type(16);
    let root = int_var(1, integer_type);
    let other = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(2, integer_type);
    let target = |dividend, divisor| exact_rem(integer_type, dividend, divisor);
    let witness = |target| direct_affine_witness(root.clone(), target);
    assert_eq!(
        check_direct_witness(&context, &root, &target(root.clone(), lit(0))),
        Err(IntegerAffineWitnessError::ZeroDivisionLiteral)
    );
    assert_eq!(
        check_direct_witness(&context, &root, &target(root.clone(), lit(-1))),
        Err(IntegerAffineWitnessError::EmptyDefinitionChain),
        "a direct signed remainder cannot assume MIN / -1 is representable",
    );
    for divisor in [-256, 256] {
        let direct = witness(target(root.clone(), lit(divisor)));
        let form = check_integer_affine_witness(&context, &[], &direct).unwrap();
        assert_eq!(
            map_integer_affine_bound(&form, &prop_le(root.clone(), lit(-57))),
            Ok(prop_le(direct.target.clone(), lit(0)))
        );
        let phantom_landing = IntegerAffineWitness {
            literal_axioms: vec![None],
            ..direct
        };
        assert!(check_integer_affine_witness(&context, &[], &phantom_landing).is_err());
    }
    for invalid_target in [
        target(other.clone(), lit(256)),
        target(lit(256), root.clone()),
    ] {
        assert!(check_direct_witness(&context, &root, &invalid_target).is_err());
    }
    let form = check_direct_witness(&context, &root, &target(root.clone(), other)).unwrap();
    assert!(map_integer_affine_bound(&form, &prop_le(root.clone(), lit(57))).is_err());
    let empty_context = PropositionContext::from_value_types([]).unwrap();
    assert!(matches!(
        check_direct_witness(&empty_context, &root, &target(root.clone(), lit(256))),
        Err(IntegerAffineWitnessError::MalformedProposition(_))
    ));
}

#[test]
fn wrapping_remainder_retains_landed_divisor_and_carrier_specific_bounds() {
    let integer_type = unsigned_type(32);
    let root = int_var(1, integer_type);
    let divisor = int_var(2, integer_type);
    let target = int_var(3, integer_type);
    let lit = |value| unsigned_lit(integer_type, value);
    let context = int_context(3, integer_type);
    let axioms = [
        prop_eq(divisor.clone(), lit(10)),
        prop_eq(
            target.clone(),
            wrapping_rem(integer_type, root.clone(), divisor),
        ),
    ];
    let witness = affine_witness(root.clone(), target.clone(), vec![1], vec![Some(0)]);
    let form = check_integer_affine_witness(&context, &axioms, &witness).unwrap();
    for (input_bound, expected) in [(100, 9), (7, 7), (0, 0)] {
        let premise = prop_le(root.clone(), lit(input_bound));
        let goal = prop_le(target.clone(), lit(expected));
        assert_eq!(map_integer_affine_bound(&form, &premise), Ok(goal.clone()));
        let proof =
            affine_bound_proof(&goal, assumption_proof(premise.clone(), 0), witness.clone());
        check_proof_evidence(&context, &goal, from_ref(&premise), &axioms, &proof)
            .expect("unsigned wrapping remainder bounds retain the checked literal landing");
        if expected > 0 {
            let false_goal = prop_le(target.clone(), lit(expected - 1));
            let false_proof = ProofNode {
                conclusion: false_goal.clone(),
                ..proof
            };
            assert!(
                check_proof_evidence(&context, &false_goal, &[premise], &axioms, &false_proof)
                    .is_err()
            );
        }
    }
    let mut zero_divisor = axioms.clone();
    zero_divisor[0] = prop_eq(int_var(2, integer_type), lit(0));
    assert_eq!(
        check_integer_affine_witness(&context, &zero_divisor, &witness),
        Err(IntegerAffineWitnessError::ZeroDivisionLiteral)
    );
    let missing_landing = IntegerAffineWitness {
        literal_axioms: vec![None],
        ..witness
    };
    assert!(check_integer_affine_witness(&context, &axioms, &missing_landing).is_err());

    let signed = signed_type(16);
    let signed_context = typed_context(&[
        (1, ScalarType::Integer(signed)),
        (3, ScalarType::Integer(signed)),
    ]);
    let signed_root = int_var(1, signed);
    let signed_target = int_var(3, signed);
    let signed_axioms = [prop_eq(
        signed_target.clone(),
        wrapping_rem(signed, signed_root.clone(), signed_lit(signed, 10)),
    )];
    let signed_witness = affine_witness(
        signed_root.clone(),
        signed_target.clone(),
        vec![0],
        vec![None],
    );
    let signed_form =
        check_integer_affine_witness(&signed_context, &signed_axioms, &signed_witness).unwrap();
    let premise = prop_le(signed_lit(signed, -100), signed_root);
    let goal = prop_le(signed_lit(signed, -9), signed_target.clone());
    assert_eq!(
        map_integer_affine_bound(&signed_form, &premise),
        Ok(goal.clone())
    );
    let mut proof = affine_bound_proof(&goal, assumption_proof(premise.clone(), 0), signed_witness);
    check_proof_evidence(
        &signed_context,
        &goal,
        from_ref(&premise),
        &signed_axioms,
        &proof,
    )
    .unwrap();
    proof.conclusion = prop_le(signed_lit(signed, 0), signed_target);
    assert!(
        check_proof_evidence(
            &signed_context,
            &proof.conclusion,
            &[premise],
            &signed_axioms,
            &proof
        )
        .is_err(),
        "a signed remainder cannot inherit the unsigned nonnegative image"
    );
}

#[test]
fn checks_ordered_add_subtract_multiply_normalization() {
    let integer_type = signed_type(16);
    let root = int_var(1, integer_type);
    let added = int_var(2, integer_type);
    let subtracted = int_var(3, integer_type);
    let target = int_var(4, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let axioms = [
        prop_eq(added.clone(), exact_add(integer_type, root.clone(), lit(7))),
        prop_eq(exact_sub(integer_type, added, lit(2)), subtracted.clone()),
        prop_eq(target.clone(), exact_mul(integer_type, lit(-3), subtracted)),
    ];
    let checked = check_integer_affine_witness(
        &int_context(4, integer_type),
        &axioms,
        &affine_witness(
            root.clone(),
            target.clone(),
            vec![0, 1, 2],
            vec![None, None, None],
        ),
    )
    .expect("ordered affine witness");
    assert_eq!(checked.root(), &root);
    assert_eq!(checked.target(), &target);
    assert_eq!(checked.coefficient(), -3);
    assert_eq!(checked.offset(), -15);
}

#[test]
fn checks_landed_literal_sibling_and_rejects_stale_or_unused_custody() {
    let integer_type = signed_type(16);
    let root = int_var(1, integer_type);
    let sibling = int_var(2, integer_type);
    let target = int_var(3, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(5, integer_type);
    let landing = prop_eq(sibling.clone(), lit(7));
    let definition = prop_eq(
        target.clone(),
        exact_add(integer_type, root.clone(), sibling.clone()),
    );
    let witness = affine_witness(root.clone(), target.clone(), vec![1], vec![Some(0)]);

    let checked =
        check_integer_affine_witness(&context, &[landing.clone(), definition.clone()], &witness)
            .expect("an earlier exact landing supplies the affine sibling literal");
    assert_eq!((checked.coefficient(), checked.offset()), (1, 7));

    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[landing.clone(), definition.clone()],
            &IntegerAffineWitness {
                literal_axioms: Vec::new(),
                ..witness.clone()
            },
        ),
        Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch)
    );
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[definition, landing],
            &IntegerAffineWitness {
                definition_axioms: vec![0],
                literal_axioms: vec![Some(1)],
                ..witness.clone()
            },
        ),
        Err(IntegerAffineWitnessError::LiteralAxiomNotPrior {
            definition: 0,
            literal: 1
        })
    );
    let inline_definition = prop_eq(target, exact_add(integer_type, root, lit(7)));
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[prop_eq(sibling, lit(7)), inline_definition],
            &witness,
        ),
        Err(IntegerAffineWitnessError::UnusedLiteralAxiom(1))
    );
}

#[test]
fn exact_add_backward_maps_bounds_and_rejects_ambiguity() {
    let integer_type = signed_type(16);
    let operand = int_var(1, integer_type);
    let defined = int_var(2, integer_type);
    let sibling = int_var(3, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(3, integer_type);
    let axioms = [
        prop_eq(sibling.clone(), lit(1)),
        prop_eq(
            defined.clone(),
            exact_add(integer_type, operand.clone(), sibling),
        ),
    ];
    let checked = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(defined.clone(), operand.clone(), vec![1], vec![Some(0)]),
    )
    .expect("exact add traverses toward its operand");
    assert_eq!((checked.coefficient(), checked.offset()), (1, -1));
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_lt(defined.clone(), lit(3))),
        Ok(prop_lt(operand.clone(), lit(2)))
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_le(lit(1), defined.clone())),
        Ok(prop_le(lit(0), operand.clone()))
    );
    assert_eq!(
        integer_affine_wrapping_evidence(&checked, &prop_lt(defined.clone(), lit(3))),
        Ok(Vec::new())
    );

    let ambiguous = prop_eq(
        defined.clone(),
        exact_add(integer_type, operand.clone(), operand.clone()),
    );
    let landed_operand = prop_eq(operand.clone(), lit(4));
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[landed_operand, ambiguous],
            &affine_witness(defined, operand, vec![1], vec![Some(0)]),
        ),
        Err(IntegerAffineWitnessError::AmbiguousDefinition(1))
    );
}

#[test]
fn rejects_reordered_stale_and_non_affine_definitions() {
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let axiom = prop_eq(
        target.clone(),
        exact_add(integer_type, root.clone(), signed_lit(integer_type, 1)),
    );
    let witness = |definition_axioms: Vec<usize>| {
        affine_witness(
            root.clone(),
            target.clone(),
            definition_axioms.clone(),
            vec![None; definition_axioms.len()],
        )
    };
    assert_eq!(
        check_integer_affine_witness(&context, from_ref(&axiom), &witness(vec![1])),
        Err(IntegerAffineWitnessError::UnknownSemanticAxiom(1))
    );
    assert_eq!(
        check_integer_affine_witness(&context, &[axiom.clone(), axiom], &witness(vec![1, 0])),
        Err(IntegerAffineWitnessError::NonCanonicalDefinitionOrder)
    );
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[prop_eq(target.clone(), root.clone())],
            &witness(vec![0])
        ),
        Err(IntegerAffineWitnessError::DefinitionShapeMismatch(0))
    );
}

#[test]
fn rejects_non_value_roots_stale_unsigned_words_and_checked_overflow() {
    let signed_byte = signed_type(8);
    let signed_target = int_var(1, signed_byte);
    assert_eq!(
        check_integer_affine_witness(
            &int_context(1, signed_byte),
            &[prop_eq(
                signed_target.clone(),
                exact_add(
                    signed_byte,
                    signed_lit(signed_byte, 0),
                    signed_lit(signed_byte, 1)
                ),
            )],
            &affine_witness(
                signed_lit(signed_byte, 0),
                signed_target,
                vec![0],
                vec![None]
            ),
        ),
        Err(IntegerAffineWitnessError::RootNotValue)
    );

    let unsigned_byte = unsigned_type(8);
    assert_eq!(
        check_integer_affine_witness(
            &int_context(2, unsigned_byte),
            &[],
            &affine_witness(
                int_var(1, unsigned_byte),
                int_var(2, unsigned_byte),
                vec![0],
                vec![None]
            ),
        ),
        Err(IntegerAffineWitnessError::UnknownSemanticAxiom(0))
    );

    let wide = signed_type(128);
    let root = int_var(1, wide);
    let intermediate = int_var(2, wide);
    let target = int_var(3, wide);
    let axioms = [
        prop_eq(
            intermediate.clone(),
            exact_mul(wide, root.clone(), signed_lit(wide, i128::MAX)),
        ),
        prop_eq(
            target.clone(),
            exact_mul(wide, intermediate, signed_lit(wide, 2)),
        ),
    ];
    assert_eq!(
        check_integer_affine_witness(
            &int_context(3, wide),
            &axioms,
            &affine_witness(root, target, vec![0, 1], vec![None, None]),
        ),
        Err(IntegerAffineWitnessError::CoefficientOverflow)
    );
}

#[test]
fn bitwise_and_mask_witness_rejects_negative_and_unlanded_masks() {
    let integer_type = signed_type(32);
    let root = int_var(1, integer_type);
    let sibling = int_var(2, integer_type);
    let target = int_var(3, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(3, integer_type);
    let witness = || affine_witness(root.clone(), target.clone(), vec![0], vec![None]);

    for mask in [lit(-1), lit(-256)] {
        for expression in [
            bit_and(integer_type, root.clone(), mask.clone()),
            bit_and(integer_type, mask, root.clone()),
        ] {
            assert_eq!(
                check_integer_affine_witness(
                    &context,
                    &[prop_eq(target.clone(), expression)],
                    &witness()
                ),
                Err(IntegerAffineWitnessError::NegativeBitwiseAndMask)
            );
        }
    }

    let unlanded = prop_eq(
        target.clone(),
        bit_and(integer_type, root.clone(), sibling.clone()),
    );
    assert_eq!(
        check_integer_affine_witness(&context, &[unlanded], &witness()),
        Err(IntegerAffineWitnessError::DefinitionShapeMismatch(0))
    );

    let axioms = [
        prop_eq(sibling, lit(7)),
        prop_eq(target.clone(), bit_and(integer_type, root.clone(), lit(15))),
    ];
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &axioms,
            &affine_witness(root, target, vec![1], vec![Some(0)]),
        ),
        Err(IntegerAffineWitnessError::UnusedLiteralAxiom(1))
    );
}
