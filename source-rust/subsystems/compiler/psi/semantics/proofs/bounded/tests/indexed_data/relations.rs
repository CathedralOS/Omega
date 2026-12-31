// Integration tests for squashed native inductive relations, pinning `Squash`/`Box`
// elimination boundaries, `Strict`-codomain motive refusals, and strict positivity.

use crate::common::*;
use proof_admission::{
    Budget, Context, CoreError, Declaration, Level, MathematicalProofEvidence, Signature, Sort,
    TermArena, TermHandle, check_signature, check_type, declare_inductive_family, infer_sort,
    infer_type, proof_evidence_assumption_closure, verify_mathematical_proof_evidence,
    weak_head_normalize,
};

const LEAF: u32 = 0;
const LEAF_MK: u32 = 1;
const LEAF_REC: u32 = 2;

fn leaf_declarations(arena: &mut TermArena) -> Vec<Declaration> {
    let two_type = two(arena);
    let type0 = type_sort(arena, 0);
    let leaf_ty = pi(arena, two_type, type0);
    let head = constant(arena, LEAF, Vec::new());
    let var0 = variable(arena, 0);
    let ret = apply(arena, head, var0);
    let mk_ty = pi(arena, two_type, ret);
    declare_inductive_family(arena, LEAF, 0, 0, leaf_ty, &[mk_ty])
}

fn leaf_signature(arena: &mut TermArena) -> Signature {
    let declarations = leaf_declarations(arena);
    check_signature(arena, &declarations, &mut budget()).unwrap()
}

fn leaf_at(arena: &mut TermArena, index: TermHandle) -> TermHandle {
    let head = constant(arena, LEAF, Vec::new());
    apply(arena, head, index)
}

fn leaf_mk(arena: &mut TermArena, index: TermHandle) -> TermHandle {
    let head = constant(arena, LEAF_MK, Vec::new());
    apply(arena, head, index)
}

fn zero_position(arena: &mut TermArena) -> TermHandle {
    let ty = two(arena);
    let zero = two_zero(arena);
    id(arena, ty, zero, zero)
}

#[test]
fn a_squashed_family_is_existence_without_witness_access() {
    let mut arena = TermArena::new();
    let context = Context::empty().with_signature(leaf_signature(&mut arena));

    let zero = two_zero(&mut arena);
    let leaf_zero = leaf_at(&mut arena, zero);
    assert!(matches!(
        infer_sort(&mut arena, &context, leaf_zero, &mut budget()).unwrap(),
        Sort::Type(_)
    ));
    let squashed = squash(&mut arena, leaf_zero);
    assert!(
        matches!(
            infer_sort(&mut arena, &context, squashed, &mut budget()).unwrap(),
            Sort::Strict(_)
        ),
        "Squash moves the relevant family into the strict layer"
    );

    let derivation = leaf_mk(&mut arena, zero);
    check_type(&mut arena, &context, derivation, leaf_zero, &mut budget()).unwrap();
    let witness = squash_intro(&mut arena, leaf_zero, derivation);
    let inferred = infer_type(&mut arena, &context, witness, &mut budget()).unwrap();
    assert!(arena.structurally_equal(inferred, squashed));

    let target = zero_position(&mut arena);
    let proposition = squash(&mut arena, target);
    let two_ty = two(&mut arena);
    let refl_zero = refl(&mut arena, two_ty, zero);
    let expected_normal = squash_intro(&mut arena, target, refl_zero);
    let function = lambda(&mut arena, leaf_zero, expected_normal);
    let elimination = squash_eliminate(&mut arena, proposition, function, witness);
    check_type(
        &mut arena,
        &context,
        elimination,
        proposition,
        &mut budget(),
    )
    .unwrap();

    let mut spent = measure_budget();
    let before = spent.remaining();
    let normal =
        weak_head_normalize(&mut arena, context.signature(), elimination, &mut spent).unwrap();
    assert!(arena.structurally_equal(normal, expected_normal));
    assert!(before - spent.remaining() > 0);
    assert!(matches!(
        weak_head_normalize(
            &mut arena,
            context.signature(),
            elimination,
            &mut Budget::new(0)
        ),
        Err(CoreError::StepCeiling)
    ));

    // Refusal cells: relevant target, un-squashed scrutinee, witness != derivation, double squash, non-strict box.
    let relevant_elim = squash_eliminate(&mut arena, two_ty, function, witness);
    assert!(matches!(
        infer_type(&mut arena, &context, relevant_elim, &mut budget()),
        Err(CoreError::SquashTargetNotStrict { .. })
    ));
    let unsquashed_elim = squash_eliminate(&mut arena, proposition, function, derivation);
    assert!(matches!(
        infer_type(&mut arena, &context, unsquashed_elim, &mut budget()),
        Err(CoreError::NotASquash { .. })
    ));
    assert!(matches!(
        check_type(&mut arena, &context, witness, leaf_zero, &mut budget()),
        Err(CoreError::TypeMismatch { .. })
    ));
    let double_squash = squash(&mut arena, squashed);
    assert!(matches!(
        infer_sort(&mut arena, &context, double_squash, &mut budget()),
        Err(CoreError::StrictSquashDomain { .. })
    ));
    let bad_box = boxed(&mut arena, leaf_zero);
    assert!(matches!(
        infer_sort(&mut arena, &context, bad_box, &mut budget()),
        Err(CoreError::NonStrictBoxDomain { .. })
    ));

    let proof_evidence = MathematicalProofEvidence::with_signature(
        leaf_declarations(&mut arena),
        Vec::new(),
        witness,
        squashed,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut measure_budget()).unwrap();
    assert!(proof_evidence_assumption_closure(&arena, &proof_evidence).is_empty());
}

#[test]
fn indexed_elimination_reaches_a_strict_target_through_boxing() {
    let mut arena = TermArena::new();
    let two_ty = two(&mut arena);
    let context = Context::empty()
        .with_signature(leaf_signature(&mut arena))
        .extend(two_ty);
    let subject = variable(&mut arena, 0);
    let derivation = leaf_mk(&mut arena, subject);
    let at_subject = leaf_at(&mut arena, subject);
    check_type(&mut arena, &context, derivation, at_subject, &mut budget()).unwrap();

    let var1 = variable(&mut arena, 1);
    let eq1 = id(&mut arena, two_ty, var1, var1);
    let sq1 = squash(&mut arena, eq1);
    let bx1 = boxed(&mut arena, sq1);
    let motive = lambda_chain(&mut arena, &[two_ty, at_subject], bx1);

    let eq0 = id(&mut arena, two_ty, subject, subject);
    let refl0 = refl(&mut arena, two_ty, subject);
    let sq_refl = squash_intro(&mut arena, eq0, refl0);
    let payload = squash(&mut arena, eq0);
    let boxed_proof = box_intro(&mut arena, payload, sq_refl);
    let minor_mk = lambda(&mut arena, two_ty, boxed_proof);

    let rec = constant(&mut arena, LEAF_REC, vec![Level::Constant(0)]);
    let elimination = apps(&mut arena, rec, &[motive, minor_mk, subject, derivation]);
    let expected_type = apps(&mut arena, motive, &[subject, derivation]);
    check_type(
        &mut arena,
        &context,
        elimination,
        expected_type,
        &mut budget(),
    )
    .unwrap();

    let mut spent = measure_budget();
    let before = spent.remaining();
    let normal =
        weak_head_normalize(&mut arena, context.signature(), elimination, &mut spent).unwrap();
    assert!(arena.structurally_equal(normal, boxed_proof));
    assert!(before - spent.remaining() > 0);

    let unbox_dom = boxed(&mut arena, payload);
    let unbox_motive = lambda(&mut arena, unbox_dom, sq1);
    let unbox_body = lambda(&mut arena, payload, subject);
    let unboxed = box_eliminate(&mut arena, unbox_motive, unbox_body, elimination);
    check_type(&mut arena, &context, unboxed, payload, &mut budget()).unwrap();
    let normal_unboxed =
        weak_head_normalize(&mut arena, context.signature(), unboxed, &mut budget()).unwrap();
    assert!(arena.structurally_equal(normal_unboxed, sq_refl));

    let strict0 = strict_sort(&mut arena, 0);
    let strict_motive_ty = pi_chain(&mut arena, &[two_ty, at_subject], strict0);
    let strict_ctx = context.extend(strict_motive_ty);
    let refused = apply(&mut arena, rec, subject);
    assert_type_mismatch(&mut arena, &strict_ctx, refused, &mut budget());
}

#[test]
fn a_family_description_cannot_be_non_positive() {
    let mut arena = TermArena::new();
    let type0 = type_sort(&mut arena, 0);
    let two_type = two(&mut arena);

    let bad_head = constant(&mut arena, 0, Vec::new());
    let neg_dom = pi(&mut arena, bad_head, two_type);
    let bad_ctor = pi(&mut arena, neg_dom, bad_head);
    let bad_decls = declare_inductive_family(&mut arena, 0, 0, 0, type0, &[bad_ctor]);
    assert!(matches!(
        check_signature(&mut arena, &bad_decls, &mut budget()),
        Err(CoreError::NonStrictlyPositiveOccurrence)
    ));

    let mut control_decls = leaf_declarations(&mut arena);
    let wrap_base = control_decls.len() as u32;
    let zero = two_zero(&mut arena);
    let done_ty = leaf_at(&mut arena, zero);
    let fn_dom = pi(&mut arena, done_ty, two_type);
    let wrap_head = constant(&mut arena, wrap_base, Vec::new());
    let wrap_ctor = pi(&mut arena, fn_dom, wrap_head);
    control_decls.extend(declare_inductive_family(
        &mut arena,
        wrap_base,
        0,
        0,
        type0,
        &[wrap_ctor],
    ));
    check_signature(&mut arena, &control_decls, &mut budget()).unwrap();
}
