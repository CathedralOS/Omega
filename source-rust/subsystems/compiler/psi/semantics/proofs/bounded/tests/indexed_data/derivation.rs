// Integration tests for a two-index native inductive family of natural-deduction
// derivations (`Deriv : Π(Γ : Ctx). Π(φ : Frm). Type 0`), checking dependent
// elimination, iota-reduction step cost, and malformed judgment rejections.

use crate::common::*;
use proof_admission::{
    Context, CoreError, Declaration, Level, Signature, TermArena, TermHandle, check_signature,
    check_type, convertible, declare_inductive_family,
};

const CTX: u32 = 0;
const FRM: u32 = 1;
const CONS: u32 = 2;
const IMP: u32 = 3;
const DERIV: u32 = 4;
const ASSM: u32 = 5;
const IMP_I: u32 = 6;
const IMP_E: u32 = 7;
const DERIV_REC: u32 = 8;

fn ctx(arena: &mut TermArena) -> TermHandle {
    constant(arena, CTX, Vec::new())
}

fn frm(arena: &mut TermArena) -> TermHandle {
    constant(arena, FRM, Vec::new())
}

fn cons_f(arena: &mut TermArena, formula: TermHandle, context: TermHandle) -> TermHandle {
    let head = constant(arena, CONS, Vec::new());
    apps(arena, head, &[formula, context])
}

fn imp_f(arena: &mut TermArena, antecedent: TermHandle, consequent: TermHandle) -> TermHandle {
    let head = constant(arena, IMP, Vec::new());
    apps(arena, head, &[antecedent, consequent])
}

fn deriv_at(arena: &mut TermArena, context: TermHandle, formula: TermHandle) -> TermHandle {
    let head = constant(arena, DERIV, Vec::new());
    apps(arena, head, &[context, formula])
}

fn grammar_declarations(arena: &mut TermArena) -> Vec<Declaration> {
    let type0 = type_sort(arena, 0);
    let formula_ty = frm(arena);
    let ctx_ty = ctx(arena);
    vec![
        Declaration::assumption(0, type0),
        Declaration::assumption(0, type0),
        Declaration::assumption(0, pi_chain(arena, &[formula_ty, ctx_ty], ctx_ty)),
        Declaration::assumption(0, pi_chain(arena, &[formula_ty, formula_ty], formula_ty)),
    ]
}

fn mp_premise_types(arena: &mut TermArena) -> (TermHandle, TermHandle) {
    let phi = variable(arena, 2);
    let psi = variable(arena, 1);
    let gamma = variable(arena, 0);
    let imp = imp_f(arena, phi, psi);
    let major_ty = deriv_at(arena, gamma, imp);
    let phi_under_major = variable(arena, 3);
    let gamma_under_major = variable(arena, 1);
    let minor_ty = deriv_at(arena, gamma_under_major, phi_under_major);
    (major_ty, minor_ty)
}

fn derivation_declarations(arena: &mut TermArena) -> Vec<Declaration> {
    let mut declarations = grammar_declarations(arena);
    let formula_ty = frm(arena);
    let ctx_ty = ctx(arena);
    let type0 = type_sort(arena, 0);
    let deriv_type = pi_chain(arena, &[ctx_ty, formula_ty], type0);

    let phi1 = variable(arena, 1);
    let gamma0 = variable(arena, 0);
    let ext_assm = cons_f(arena, phi1, gamma0);
    let assm_ret = deriv_at(arena, ext_assm, phi1);
    let assm_type = pi_chain(arena, &[formula_ty, ctx_ty], assm_ret);

    let phi2 = variable(arena, 2);
    let ext_impi = cons_f(arena, phi2, gamma0);
    let impi_dom = deriv_at(arena, ext_impi, phi1);
    let phi3 = variable(arena, 3);
    let imp_ret_inner = imp_f(arena, phi3, phi2);
    let impi_ret = deriv_at(arena, phi1, imp_ret_inner);
    let impi_type = pi_chain(arena, &[formula_ty, formula_ty, ctx_ty, impi_dom], impi_ret);

    let (major_ty, minor_ty) = mp_premise_types(arena);
    let impe_ret = deriv_at(arena, phi2, phi3);
    let impe_type = pi_chain(
        arena,
        &[formula_ty, formula_ty, ctx_ty, major_ty, minor_ty],
        impe_ret,
    );

    declarations.extend(declare_inductive_family(
        arena,
        DERIV,
        0,
        0,
        deriv_type,
        &[assm_type, impi_type, impe_type],
    ));
    declarations
}

fn derivation_signature(arena: &mut TermArena) -> Signature {
    let declarations = derivation_declarations(arena);
    check_signature(arena, &declarations, &mut budget()).unwrap()
}

fn mp_context(
    arena: &mut TermArena,
    signature: Signature,
) -> (Context, [TermHandle; 5], TermHandle) {
    let formula_ty = frm(arena);
    let ctx_ty = ctx(arena);
    let (major_ty, minor_ty) = mp_premise_types(arena);
    let context = Context::empty()
        .with_signature(signature)
        .extend(formula_ty)
        .extend(formula_ty)
        .extend(ctx_ty)
        .extend(major_ty)
        .extend(minor_ty);
    let vars = [
        variable(arena, 4),
        variable(arena, 3),
        variable(arena, 2),
        variable(arena, 1),
        variable(arena, 0),
    ];
    let impe = constant(arena, IMP_E, Vec::new());
    let mp = apps(arena, impe, &vars);
    (context, vars, mp)
}

#[test]
fn induction_with_a_dependent_motive_proves_the_conclusion_identity() {
    let mut arena = TermArena::new();
    let mut budget = measure_budget();
    let total = budget.remaining();
    let signature = derivation_signature(&mut arena);
    let formula_ty = frm(&mut arena);
    let ctx_ty = ctx(&mut arena);

    let var0 = variable(&mut arena, 0);
    let var1 = variable(&mut arena, 1);
    let var2 = variable(&mut arena, 2);
    let var3 = variable(&mut arena, 3);
    let var4 = variable(&mut arena, 4);
    let var5 = variable(&mut arena, 5);

    let motive_dom = deriv_at(&mut arena, var1, var0);
    let motive_body = id(&mut arena, formula_ty, var1, var1);
    let motive = lambda_chain(&mut arena, &[ctx_ty, formula_ty, motive_dom], motive_body);

    let assm_body = refl(&mut arena, formula_ty, var1);
    let minor_assm = lambda_chain(&mut arena, &[formula_ty, ctx_ty], assm_body);

    let ext_d = cons_f(&mut arena, var2, var0);
    let impi_d_ty = deriv_at(&mut arena, ext_d, var1);
    let ext_ih = cons_f(&mut arena, var3, var1);
    let impi_ih_ty = apps(&mut arena, motive, &[ext_ih, var2, var0]);
    let imp_body_inner = imp_f(&mut arena, var4, var3);
    let impi_body = refl(&mut arena, formula_ty, imp_body_inner);
    let minor_impi = lambda_chain(
        &mut arena,
        &[formula_ty, formula_ty, ctx_ty, impi_d_ty, impi_ih_ty],
        impi_body,
    );

    let (major_ty, minor_ty) = mp_premise_types(&mut arena);
    let imp_ih1 = imp_f(&mut arena, var4, var3);
    let ih1_ty = apps(&mut arena, motive, &[var2, imp_ih1, var1]);
    let ih2_ty = apps(&mut arena, motive, &[var3, var5, var1]);
    let impe_body = refl(&mut arena, formula_ty, var5);
    let minor_impe = lambda_chain(
        &mut arena,
        &[
            formula_ty, formula_ty, ctx_ty, major_ty, minor_ty, ih1_ty, ih2_ty,
        ],
        impe_body,
    );

    let (context, [_, psi, gamma, _, _], mp) = mp_context(&mut arena, signature);
    let rec = constant(&mut arena, DERIV_REC, vec![Level::Constant(0)]);
    let elimination = apps(
        &mut arena,
        rec,
        &[motive, minor_assm, minor_impi, minor_impe, gamma, psi, mp],
    );
    let shared = id(&mut arena, formula_ty, psi, psi);
    check_type(&mut arena, &context, elimination, shared, &mut budget).unwrap();
    let reflected = refl(&mut arena, formula_ty, psi);
    assert!(
        convertible(
            &mut arena,
            &context,
            elimination,
            reflected,
            shared,
            &mut budget
        )
        .unwrap()
    );
    let spent = total - budget.remaining();
    assert!(spent > 0 && spent < 200, "unexpected step spend: {spent}");
}

#[test]
fn derivations_reject_wrong_judgments_and_malformed_declarations() {
    let mut arena = TermArena::new();
    let mut budget = budget();
    let signature = derivation_signature(&mut arena);
    let (context, [phi, psi, gamma, major, minor], mp) = mp_context(&mut arena, signature);

    let wrong_conclusion = deriv_at(&mut arena, gamma, phi);
    assert!(matches!(
        check_type(&mut arena, &context, mp, wrong_conclusion, &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));

    let ext = cons_f(&mut arena, phi, gamma);
    let wrong_context = deriv_at(&mut arena, ext, psi);
    assert!(matches!(
        check_type(&mut arena, &context, mp, wrong_context, &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));

    let impe = constant(&mut arena, IMP_E, Vec::new());
    let swapped = apps(&mut arena, impe, &[phi, psi, gamma, minor, major]);
    let expected = deriv_at(&mut arena, gamma, psi);
    assert_check_type_mismatch(&mut arena, &context, swapped, expected, &mut budget);

    let assm = constant(&mut arena, ASSM, Vec::new());
    let leaf = apps(&mut arena, assm, &[phi, gamma]);
    assert!(matches!(
        check_type(&mut arena, &context, leaf, wrong_conclusion, &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));

    let impi = constant(&mut arena, IMP_I, Vec::new());
    let id_deriv = apps(&mut arena, impi, &[phi, phi, gamma, leaf]);
    let imp_phi_phi = imp_f(&mut arena, phi, phi);
    let id_ty = deriv_at(&mut arena, gamma, imp_phi_phi);
    check_type(&mut arena, &context, id_deriv, id_ty, &mut budget).unwrap();

    let mut bad_decls = grammar_declarations(&mut arena);
    let formula_ty = frm(&mut arena);
    let ctx_ty = ctx(&mut arena);
    let type0 = type_sort(&mut arena, 0);
    let deriv_type = pi_chain(&mut arena, &[ctx_ty, formula_ty], type0);
    let var0 = variable(&mut arena, 0);
    let bad_ret = deriv_at(&mut arena, var0, var0);
    let bad_ctor = pi(&mut arena, formula_ty, bad_ret);
    bad_decls.extend(declare_inductive_family(
        &mut arena,
        DERIV,
        0,
        0,
        deriv_type,
        &[bad_ctor],
    ));
    assert!(matches!(
        check_signature(&mut arena, &bad_decls, &mut budget),
        Err(CoreError::ArgumentTypeMismatch { .. } | CoreError::TypeMismatch { .. })
    ));
}
