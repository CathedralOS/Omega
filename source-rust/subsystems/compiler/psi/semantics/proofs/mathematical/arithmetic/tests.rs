use super::*;
use crate::conversion::{Budget, DEFAULT_CONVERSION_STEPS};
use crate::signature::{
    check_signature, check_signature_with_attribution, judgment_assumption_closure,
};
use crate::typing::{Context, check_type};

#[test]
fn all_integer_arithmetic_order_mul_and_pow2_theorems_check_with_zero_assumptions() {
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let mut theory = IntegerTheory::default();
    let (core, order, mul, pow2) = theory
        .ensure_pow2_laws(&mut arena, &mut declarations)
        .expect("emit full integer theory");
    let (_, _, clamp) = theory
        .ensure_clamp_laws(&mut arena, &mut declarations)
        .expect("emit clamp integer theory");
    let (_, _, compare_ops, compare) = theory
        .ensure_compare_laws(&mut arena, &mut declarations)
        .expect("emit compare integer theory");
    let (_, _, _, div_ops, div_laws) = theory
        .ensure_div_laws(&mut arena, &mut declarations)
        .expect("emit division integer theory");
    let (_, _, wrap_laws) = theory
        .ensure_wrap_laws(&mut arena, &mut declarations)
        .expect("emit wrapping integer theory");
    let (_, _, _, floor_div) = theory
        .ensure_floor_div_laws(&mut arena, &mut declarations)
        .expect("emit floor division integer theory");
    let (_, _, binary_add) = theory
        .ensure_binary_add_laws(&mut arena, &mut declarations)
        .expect("emit binary addition integer theory");
    let (_, _, _, _, bw_ops, bw_laws) = theory
        .ensure_bitwise_laws(&mut arena, &mut declarations)
        .expect("emit bitwise integer theory");

    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature_with_attribution(&mut arena, &declarations, &mut budget)
        .unwrap_or_else(|err| {
            panic!(
                "declaration {} failed signature check: {:?}\ndecl: {:?}",
                err.declaration, err.error, declarations[err.declaration]
            )
        });
    let used = DEFAULT_CONVERSION_STEPS - budget.remaining();
    assert!(
        used < DEFAULT_CONVERSION_STEPS,
        "full integer theory checked in {used} steps"
    );

    // Every single declaration in the theory has an empty assumption closure.
    let key_theorems = [
        core.int,
        core.int_le,
        core.int_lt,
        order.int_eq_to_le,
        order.int_lt_to_le,
        order.int_le_trans,
        order.int_lt_trans,
        order.int_lt_le_trans,
        order.int_le_lt_trans,
        order.int_le_subst_left,
        order.int_le_subst_right,
        order.int_lt_subst_left,
        order.int_lt_subst_right,
        order.int_lt_irrefl,
        order.int_le_antisym,
        order.int_lt_to_add_one_le,
        order.int_add_one_le_to_lt,
        order.int_add_monotone,
        order.int_add_monotone_both,
        order.int_sub_le_antitone,
        order.int_sub_antitone,
        order.int_sub_monotone_antitone,
        order.int_sub_cancel_add_left,
        order.int_sub_cancel_add_right,
        order.int_double_zero,
        order.int_negate_zero,
        order.int_even_before_odd,
        order.int_odd_before_next_even,
        order.int_negate_order,
        order.int_divisor_case_split,
        mul.int_mul_comm,
        mul.int_mul_distrib_add,
        mul.int_mul_le_mono_right,
        mul.int_mul_le_mono_left,
        mul.int_mul_monotone_pos,
        mul.int_mul_antitone_neg,
        mul.int_mul_neg_left,
        mul.int_mul_assoc,
        pow2.int_pow2,
        pow2.int_pow2_zero,
        pow2.int_pow2_succ,
        pow2.int_pow2_double,
        pow2.int_pow2_odd,
        pow2.int_pow2_mono,
        clamp.int_clamp_nonneg,
        clamp.int_clamp_nonneg_nonneg,
        clamp.int_clamp_nonneg_of_nonneg,
        clamp.int_clamp_nonneg_of_le_zero,
        clamp.int_le_clamp_nonneg,
        clamp.int_clamp_nonneg_le_of_le,
        clamp.int_clamp_nonneg_mono,
        clamp.int_clamp_nonneg_lt_of_lt,
        clamp.int_clamp_range,
        clamp.int_clamp_range_def_eq,
        clamp.int_clamp_range_id,
        clamp.int_clamp_range_mono,
        clamp.int_sub_def_eq,
        clamp.int_sub_lt_monotone_antitone_left,
        clamp.int_sub_lt_monotone_antitone_right,
        clamp.int_lt_to_sub_pos,
        compare_ops.nat_eq_bool,
        compare_ops.nat_eq_bool_refl,
        compare_ops.nat_eq_bool_true_to_eq,
        compare_ops.int_is_nonneg,
        compare_ops.int_is_pos,
        compare_ops.int_le_bool,
        compare_ops.int_lt_bool,
        compare_ops.int_eq_bool,
        compare_ops.int_eq_bool_refl,
        compare_ops.int_eq_bool_true_to_eq,
        compare_ops.int_eq_to_eq_bool_true,
        compare.int_le_bool_true_to_le,
        compare.int_le_to_le_bool_true,
        compare.int_le_bool_false_to_lt,
        compare.int_lt_to_le_bool_false,
        compare.int_lt_bool_true_to_lt,
        compare.int_lt_to_lt_bool_true,
        compare.int_lt_bool_false_to_le,
        compare.int_le_to_lt_bool_false,
        compare.int_eq_bool_false_to_ne,
        compare.int_ne_to_eq_bool_false,
        div_ops.nat_rem,
        div_ops.nat_div,
        div_ops.int_abs_nat,
        div_ops.int_quot,
        div_ops.int_rem,
        div_laws.nat_div_rem_spec,
        div_laws.int_quot_rem_eq,
        div_laws.int_rem_nonneg,
        div_laws.int_rem_nonpos,
        div_laws.nat_rem_le_dividend,
        div_laws.int_rem_le_upper,
        div_laws.int_rem_ge_lower,
        div_laws.nat_div_le_dividend,
        div_laws.int_quot_le_dividend,
        div_laws.int_quot_lt_dividend,
        div_laws.int_div_bound_nonneg,
        div_laws.int_div_bound_nonpos,
        div_laws.nat_rem_lt,
        div_laws.int_rem_lt_pos,
        div_laws.int_rem_gt_neg_pos,
        div_laws.int_rem_neg_divisor,
        div_laws.int_quot_bound_pos_upper,
        div_laws.int_quot_bound_pos_lower,
        div_laws.int_quot_bound_neg_upper,
        div_laws.int_quot_bound_neg_lower,
        div_laws.int_rem_mul_zero_pos,
        div_laws.int_rem_mul_zero_neg,
        div_ops.int_euc_mod_adjust,
        div_ops.int_wrap_range,
        wrap_laws.int_rem_small,
        wrap_laws.int_euc_mod_adjust_of_nonneg,
        wrap_laws.int_wrap_range_id,
        div_ops.int_floor_div,
        floor_div.int_floor_div_lower,
        floor_div.int_floor_div_upper,
        bw_ops.int_and,
        bw_ops.int_or,
        bw_laws.int_and_comm,
        bw_laws.int_or_comm,
        bw_laws.int_and_zero_left,
        bw_laws.int_and_zero_right,
        bw_laws.int_or_zero_left,
        bw_laws.int_or_zero_right,
        bw_laws.int_double_nonneg,
        bw_laws.int_odd_nonneg,
        bw_laws.int_pow2_step,
        bw_laws.int_mul_pow2_zero,
        bw_laws.int_mul_pow2_step,
        bw_laws.int_and_double_double,
        bw_laws.int_and_double_odd,
        bw_laws.int_and_odd_double,
        bw_laws.int_and_odd_odd,
        bw_laws.int_or_double_double,
        bw_laws.int_or_double_odd,
        bw_laws.int_or_odd_double,
        bw_laws.int_or_odd_odd,
        bw_laws.int_and_nonneg,
        bw_laws.int_and_le_right,
        bw_laws.int_or_ge_left,
        bw_laws.int_or_ge_right,
        bw_laws.int_or_lt_pow2,
        bw_laws.int_and_split_pow2,
        bw_laws.int_or_split_pow2,
        binary_add.int_sub_add_cancel_right,
        binary_add.int_succ_double,
        binary_add.int_succ_odd,
        binary_add.int_add_dd,
        binary_add.int_add_do,
        binary_add.int_add_od,
        binary_add.int_add_oo,
    ];
    for decl in key_theorems {
        let term = arena.insert(Term::Constant {
            declaration: decl,
            levels: Vec::new(),
        });
        assert!(
            judgment_assumption_closure(&arena, &signature, &[term]).is_empty(),
            "declaration {decl} unexpectedly depends on an assumption"
        );
    }
}

#[test]
fn forged_multiply_and_pow2_order_conclusions_are_rejected_by_kernel() {
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let mut theory = IntegerTheory::default();
    let (c, _o, m, p) = theory
        .ensure_pow2_laws(&mut arena, &mut declarations)
        .expect("emit full integer theory");
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature(&mut arena, &declarations, &mut budget).expect("valid theory");
    let ctx = Context::empty().with_signature(signature);

    // Negative twin 1: reversed multiply order `a * c <= a * b` from `0 <= a` and `b <= c`
    let (bad_mul_term, bad_mul_ty) = {
        let b = Builder::new(&mut arena);
        let i = b.c0(c.int);
        let ty = b.pi("a", i, |b| {
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let y = b.var("y");
                    let zero = b.c0(c.int_zero);
                    let ha = b.app2(c.int_le, zero, a);
                    let hxy = b.app2(c.int_le, x, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let ax = b.app2(c.int_mul, a, x);
                    let concl = b.app2(c.int_le, ay, ax);
                    let r = b.arrow(hxy, concl);
                    b.arrow(ha, r)
                })
            })
        });
        let term = b.c0(m.int_mul_le_mono_left);
        (term, ty)
    };
    assert!(check_type(&mut arena, &ctx, bad_mul_term, bad_mul_ty, &mut budget).is_err());

    // Negative twin 2: reversed pow2 order `pow2 y <= pow2 x` from `0 <= x` and `x <= y`
    let (bad_pow2_term, bad_pow2_ty) = {
        let b = Builder::new(&mut arena);
        let i = b.c0(c.int);
        let ty = b.pi("x", i, |b| {
            b.pi("y", i, |b| {
                let x = b.var("x");
                let y = b.var("y");
                let zero = b.c0(c.int_zero);
                let hx = b.app2(c.int_le, zero, x);
                let hxy = b.app2(c.int_le, x, y);
                let px = b.app1(p.int_pow2, x);
                let py = b.app1(p.int_pow2, y);
                let concl = b.app2(c.int_le, py, px);
                let r = b.arrow(hxy, concl);
                b.arrow(hx, r)
            })
        });
        let term = b.c0(p.int_pow2_mono);
        (term, ty)
    };
    assert!(check_type(&mut arena, &ctx, bad_pow2_term, bad_pow2_ty, &mut budget).is_err());
}

#[test]
fn ieee_order_laws_check_without_assumptions() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (_, ieee) = theory
        .ensure_ieee_order_laws(&mut arena, &mut decls)
        .expect("emit ieee order laws");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "IeeeOrderLaws must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let sig = check_signature(&mut arena, &decls, &mut budget)
        .expect("IeeeOrderLaws signature checks cleanly");
    for decl in [
        ieee.ieee_eq_sym_eq,
        ieee.ieee_eq_sym,
        ieee.ieee_eq_trans,
        ieee.ieee_eq_to_le,
        ieee.ieee_lt_to_le,
        ieee.ieee_le_trans,
        ieee.ieee_lt_trans,
        ieee.ieee_lt_le_trans,
        ieee.ieee_le_lt_trans,
        ieee.ieee_eq_nonzero_finite_to_id,
    ] {
        assert!(sig.get(decl).is_some());
    }
}
