// Integration tests separating squashed existence (proved without axioms via `unsq`/`unbox`)
// from witness extraction (requiring an explicit `choice` assumption recorded in the closure).

use crate::common::*;
use proof_admission::{
    Context, CoreError, Declaration, Level, Term, TermArena, TermHandle, check_signature,
    check_type, infer_type, judgment_assumption_closure, weak_head_normalize,
};

const U32: u32 = 0;
const CHOICE: u32 = 1;
const SUBSET: u32 = 2;
const TRANSFER: u32 = 4;

fn u32_ty(arena: &mut TermArena) -> TermHandle {
    constant(arena, U32, Vec::new())
}

fn predicate_domain(arena: &mut TermArena, strict_param: Level) -> TermHandle {
    let domain = u32_ty(arena);
    let codomain = strict_level(arena, strict_param);
    pi(arena, domain, codomain)
}

fn subset_applied(arena: &mut TermArena, level: Level, predicate: TermHandle) -> TermHandle {
    let subset = constant(arena, SUBSET, vec![level]);
    apply(arena, subset, predicate)
}

fn witness_bundle(arena: &mut TermArena, carrier_var: u32, pred_var: u32) -> TermHandle {
    let domain = variable(arena, carrier_var);
    let pred = variable(arena, pred_var + 1);
    let member = variable(arena, 0);
    let membership = apply(arena, pred, member);
    let boxed_membership = boxed(arena, membership);
    sigma(arena, domain, boxed_membership)
}

fn squashed_bundle(arena: &mut TermArena, carrier_var: u32, pred_var: u32) -> TermHandle {
    let bundle = witness_bundle(arena, carrier_var, pred_var);
    squash(arena, bundle)
}

fn step_type(
    arena: &mut TermArena,
    carrier_var: u32,
    pred_var: u32,
    target_pred_var: u32,
) -> TermHandle {
    let domain = variable(arena, carrier_var);
    let pred = variable(arena, pred_var + 1);
    let member = variable(arena, 0);
    let premise = apply(arena, pred, member);
    let target = squashed_bundle(arena, carrier_var + 2, target_pred_var + 2);
    pi_chain(arena, &[domain, premise], target)
}

fn choice_declaration(arena: &mut TermArena) -> Declaration {
    let domain = sort_level(arena, Level::Parameter(0));
    let type_var0 = variable(arena, 0);
    let squashed = squash(arena, type_var0);
    let type_var1 = variable(arena, 1);
    Declaration::assumption(1, pi_chain(arena, &[domain, squashed], type_var1))
}

fn subset_declaration(arena: &mut TermArena) -> Declaration {
    let pred_ty = predicate_domain(arena, Level::Parameter(0));
    let type_p0 = sort_level(arena, Level::Parameter(0));
    let statement = pi(arena, pred_ty, type_p0);
    let pred = variable(arena, 1);
    let member = variable(arena, 0);
    let membership = apply(arena, pred, member);
    let boxed_membership = boxed(arena, membership);
    let carrier = u32_ty(arena);
    let bundle = sigma(arena, carrier, boxed_membership);
    Declaration::definition(1, statement, lambda(arena, pred_ty, bundle))
}

fn chosen_declaration(arena: &mut TermArena) -> Declaration {
    let param0 = Level::Parameter(0);
    let pred_ty = predicate_domain(arena, param0.clone());
    let pred0 = variable(arena, 0);
    let subset_p0 = subset_applied(arena, param0.clone(), pred0);
    let inhabited = squash(arena, subset_p0);
    let pred1 = variable(arena, 1);
    let landing = subset_applied(arena, param0.clone(), pred1);
    let statement = pi_chain(arena, &[pred_ty, inhabited], landing);

    let choice = constant(arena, CHOICE, vec![param0]);
    let hypothesis = variable(arena, 0);
    let applied = apps(arena, choice, &[landing, hypothesis]);
    let body = lambda_chain(arena, &[pred_ty, inhabited], applied);
    Declaration::definition(1, statement, body)
}

fn transfer_declaration(arena: &mut TermArena) -> Declaration {
    let carrier_sort = sort_level(arena, Level::Parameter(0));
    let carrier_var0 = variable(arena, 0);
    let strict_p1 = strict_level(arena, Level::Parameter(1));
    let pred_p_dom = pi(arena, carrier_var0, strict_p1);
    let carrier_var1 = variable(arena, 1);
    let strict_p2 = strict_level(arena, Level::Parameter(2));
    let pred_q_dom = pi(arena, carrier_var1, strict_p2);
    let present_dom = squashed_bundle(arena, 2, 1);
    let step_dom = step_type(arena, 3, 2, 1);
    let conclusion = squashed_bundle(arena, 4, 2);
    let domains = [carrier_sort, pred_p_dom, pred_q_dom, present_dom, step_dom];
    let statement = pi_chain(arena, &domains, conclusion);

    let bundle_dom = witness_bundle(arena, 4, 3);
    let p_fst_w = |arena: &mut TermArena, pred_idx: u32, bundle_idx: u32| {
        let pred = variable(arena, pred_idx);
        let bundle = variable(arena, bundle_idx);
        let first = fst(arena, bundle);
        apply(arena, pred, first)
    };
    let ambient_prop = p_fst_w(arena, 4, 0);
    let motive_dom = boxed(arena, ambient_prop);
    let motive_body = p_fst_w(arena, 5, 1);
    let motive = lambda(arena, motive_dom, motive_body);
    let var0 = variable(arena, 0);
    let unbox_body = lambda(arena, ambient_prop, var0);
    let bundle_var = variable(arena, 0);
    let second = snd(arena, bundle_var);
    let projected = box_eliminate(arena, motive, unbox_body, second);
    let first = fst(arena, bundle_var);
    let step = variable(arena, 1);
    let step_call = apps(arena, step, &[first, projected]);
    let elim_fn = lambda(arena, bundle_dom, step_call);
    let present = variable(arena, 1);
    let elimination = squash_eliminate(arena, conclusion, elim_fn, present);
    Declaration::definition(3, statement, lambda_chain(arena, &domains, elimination))
}

fn existence_signature(arena: &mut TermArena) -> Vec<Declaration> {
    let type0 = type_sort(arena, 0);
    vec![
        Declaration::assumption(0, type0),
        choice_declaration(arena),
        subset_declaration(arena),
        chosen_declaration(arena),
        transfer_declaration(arena),
    ]
}

fn subset_context(arena: &mut TermArena) -> (Context, Vec<TermHandle>) {
    let pred_binding = predicate_domain(arena, Level::Constant(0));
    let pred0 = variable(arena, 0);
    let subset_p = subset_applied(arena, Level::Constant(0), pred0);
    let inhabited_binding = squash(arena, subset_p);
    let declarations = existence_signature(arena);
    let signature = check_signature(arena, &declarations, &mut budget()).unwrap();
    let context = Context::empty()
        .with_signature(signature)
        .extend(pred_binding)
        .extend(inhabited_binding);
    (context, vec![pred_binding, inhabited_binding])
}

#[test]
fn squashed_existence_composes_through_a_hypothesis_without_choice() {
    let mut arena = TermArena::new();
    let declarations = existence_signature(&mut arena);
    let signature = check_signature(&mut arena, &declarations, &mut budget()).unwrap();

    let transfer_ty = signature.declarations()[TRANSFER as usize].ty;
    let transfer_body = signature.declarations()[TRANSFER as usize].body.unwrap();
    assert!(
        judgment_assumption_closure(&arena, &signature, &[transfer_ty, transfer_body]).is_empty(),
        "the proved composition commits to no assumption — choice is unnecessary"
    );

    let carrier_binding = type_sort(&mut arena, 0);
    let v0 = variable(&mut arena, 0);
    let strict0 = strict_sort(&mut arena, 0);
    let pred_p_binding = pi(&mut arena, v0, strict0);
    let v1 = variable(&mut arena, 1);
    let pred_q_binding = pi(&mut arena, v1, strict0);
    let bundle_binding = witness_bundle(&mut arena, 2, 1);
    let step_binding = step_type(&mut arena, 3, 2, 1);
    let context = Context::empty()
        .with_signature(signature)
        .extend(carrier_binding)
        .extend(pred_p_binding)
        .extend(pred_q_binding)
        .extend(bundle_binding)
        .extend(step_binding);

    let transfer = constant(&mut arena, TRANSFER, vec![Level::Constant(0); 3]);
    let bundle = witness_bundle(&mut arena, 4, 3);
    let bundle_var = variable(&mut arena, 1);
    let present = squash_intro(&mut arena, bundle, bundle_var);
    let args = [
        variable(&mut arena, 4),
        variable(&mut arena, 3),
        variable(&mut arena, 2),
        present,
        variable(&mut arena, 0),
    ];
    let application = apps(&mut arena, transfer, &args);
    let target = squashed_bundle(&mut arena, 4, 2);
    check_type(&mut arena, &context, application, target, &mut budget()).unwrap();

    let mut spent = budget();
    let before = spent.remaining();
    let normal =
        weak_head_normalize(&mut arena, context.signature(), application, &mut spent).unwrap();
    let Term::Apply { function, argument } = arena.get(normal) else {
        panic!(
            "the elimination reduces to an application spine, got {:?}",
            arena.get(normal)
        );
    };
    let Term::Apply {
        function: head,
        argument: first_argument,
    } = arena.get(function)
    else {
        panic!(
            "the spine applies the step hypothesis, got {:?}",
            arena.get(function)
        );
    };
    assert!(
        matches!(arena.get(head), Term::Variable(0))
            && matches!(arena.get(first_argument), Term::Fst { pair } if matches!(arena.get(pair), Term::Variable(1))),
        "the member is projected and fed to the step hypothesis"
    );
    let Term::BoxEliminate {
        motive,
        body,
        scrutinee,
    } = arena.get(argument)
    else {
        panic!(
            "the premise is opened by unbox, got {:?}",
            arena.get(argument)
        );
    };
    assert!(
        matches!(arena.get(motive), Term::Lambda { .. })
            && matches!(arena.get(body), Term::Lambda { .. }),
        "the boxed premise opens at a constant strict motive"
    );
    assert!(
        matches!(arena.get(scrutinee), Term::Snd { pair } if matches!(arena.get(pair), Term::Variable(1))),
        "the membership proof is the bundle's second projection"
    );
    assert!(
        before - spent.remaining() > 0,
        "the computation is budgeted work — measured, not assumed"
    );

    let inferred = infer_type(&mut arena, &context, application, &mut budget()).unwrap();
    let head =
        weak_head_normalize(&mut arena, context.signature(), inferred, &mut budget()).unwrap();
    assert!(
        matches!(arena.get(head), Term::Squash { .. }),
        "squashed witness existence stays in the strict layer"
    );
}

#[test]
fn extraction_without_the_axiom_is_refused() {
    let mut arena = TermArena::new();
    let (context, _bindings) = subset_context(&mut arena);

    let pred1 = variable(&mut arena, 1);
    let subset_p = subset_applied(&mut arena, Level::Constant(0), pred1);
    let var0 = variable(&mut arena, 0);
    let identity_fn = lambda(&mut arena, subset_p, var0);
    let refused = squash_eliminate(&mut arena, subset_p, identity_fn, var0);
    assert!(matches!(
        infer_type(&mut arena, &context, refused, &mut budget()),
        Err(CoreError::SquashTargetNotStrict { .. })
    ));

    let projected = fst(&mut arena, var0);
    assert!(matches!(
        infer_type(&mut arena, &context, projected, &mut budget()),
        Err(CoreError::NotAPair { .. })
    ));

    // `Squash (Subset P) -> Squash U32` stays squashed and needs only `{U32}`.
    let pred_dom = predicate_domain(&mut arena, Level::Constant(0));
    let subset_p0 = subset_applied(&mut arena, Level::Constant(0), var0);
    let inhabited = squash(&mut arena, subset_p0);
    let carrier = u32_ty(&mut arena);
    let squashed_carrier = squash(&mut arena, carrier);
    let statement = pi_chain(&mut arena, &[pred_dom, inhabited], squashed_carrier);

    let first = fst(&mut arena, var0);
    let member = squash_intro(&mut arena, carrier, first);
    let elim_fn = lambda(&mut arena, subset_p, member);
    let elimination = squash_eliminate(&mut arena, squashed_carrier, elim_fn, var0);
    let body = lambda_chain(&mut arena, &[pred_dom, inhabited], elimination);

    check_type(
        &mut arena,
        &Context::empty().with_signature(context.signature().clone()),
        body,
        statement,
        &mut budget(),
    )
    .expect("the squashed weakening is derivable without choice");
    assert_eq!(
        judgment_assumption_closure(&arena, context.signature(), &[statement, body]),
        vec![U32],
        "squashed existence of a member needs only the carrier, never the axiom"
    );
}
