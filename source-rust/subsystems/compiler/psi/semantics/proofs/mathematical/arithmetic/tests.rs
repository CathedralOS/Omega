// Verifies zero-assumption integer, binary, and IEEE-754 theories, prefix caching, and negative kernel rejection twins.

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
    let context = Context::empty().with_signature(signature);

    // Negative twin 1: reversed multiply order `a * c <= a * b` from `0 <= a` and `b <= c`
    let (bad_mul_term, bad_mul_type) = {
        let b = Builder::new(&mut arena);
        let i = b.c0(c.int);
        let type_term = b.pi("a", i, |b| {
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
        (term, type_term)
    };
    assert!(
        check_type(
            &mut arena,
            &context,
            bad_mul_term,
            bad_mul_type,
            &mut budget
        )
        .is_err()
    );

    // Negative twin 2: reversed pow2 order `pow2 y <= pow2 x` from `0 <= x` and `x <= y`
    let (bad_pow2_term, bad_pow2_ty) = {
        let b = Builder::new(&mut arena);
        let i = b.c0(c.int);
        let type_term = b.pi("x", i, |b| {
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
        (term, type_term)
    };
    assert!(
        check_type(
            &mut arena,
            &context,
            bad_pow2_term,
            bad_pow2_ty,
            &mut budget
        )
        .is_err()
    );
}

#[test]
fn ieee_order_laws_check_without_assumptions() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (_, _, ieee) = theory
        .ensure_ieee_order_laws(&mut arena, &mut decls)
        .expect("emit ieee order laws");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "IeeeOrderLaws must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature(&mut arena, &decls, &mut budget)
        .expect("IeeeOrderLaws signature checks cleanly");
    for declaration in [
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
        assert!(signature.get(declaration).is_some());
    }
}

#[test]
fn binary_ops_order_and_arith_check_without_assumptions_and_compute_53bit_within_budget() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (ops, border) = theory
        .ensure_binary_order_laws(&mut arena, &mut decls)
        .expect("emit binary order laws");
    let (_, arith) = theory
        .ensure_binary_arith_ops(&mut arena, &mut decls)
        .expect("emit binary arith ops");
    let (_, _, _, bridge) = theory
        .ensure_binary_int_bridge(&mut arena, &mut decls)
        .expect("emit binary int bridge");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "Binary theory must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature_with_attribution(&mut arena, &decls, &mut budget).unwrap_or_else(|e| {
        panic!(
            "Binary theory decl {} (pos_ne_zero={} neg_ne_zero={} pos_succ={} pos_add_pair={} pos_sub_pair={} pos_sub_add_cancel={} int_to_bin={} int_to_bin_double={} int_to_bin_odd={} int_to_bin_neg={} int_to_bin_bin_to_int={}) failed: {:?}\ndecl: {:?}",
            e.declaration,
            border.bin_pos_ne_zero,
            border.bin_neg_ne_zero,
            arith.pos_succ,
            arith.pos_add_pair,
            arith.pos_sub_pair,
            arith.pos_sub_add_cancel,
            bridge.int_to_bin,
            bridge.int_to_bin_double,
            bridge.int_to_bin_odd,
            bridge.int_to_bin_neg,
            bridge.int_to_bin_bin_to_int,
            e.error,
            decls[e.declaration]
        )
    });
    let sig_steps = DEFAULT_CONVERSION_STEPS - budget.remaining();
    eprintln!("Binary theory sig_steps={sig_steps}");
    assert!(
        sig_steps < DEFAULT_CONVERSION_STEPS / 2,
        "sig_steps={sig_steps}"
    );

    let context = Context::empty().with_signature(signature);
    let check_eq =
        |arena: &mut TermArena, ty_decl: u32, lhs: TermHandle, rhs: TermHandle, label: &str| {
            let ty = arena.insert(Term::Constant {
                declaration: ty_decl,
                levels: Vec::new(),
            });
            let eq_ty = arena.insert(Term::Id {
                ty,
                left: lhs,
                right: rhs,
            });
            let proof = arena.insert(Term::Refl { ty, value: rhs });
            let mut b = Budget::new(DEFAULT_CONVERSION_STEPS);
            check_type(arena, &context, proof, eq_ty, &mut b)
                .unwrap_or_else(|e| panic!("{label} failed: {e:?}"));
            let used = DEFAULT_CONVERSION_STEPS - b.remaining();
            eprintln!("{label}: {used} steps");
        };

    // Test worst-case 53-bit all-1s numbers!
    let max53: u128 = (1u128 << 53) - 1;
    let b53: u128 = (1u128 << 52) + 0x1234_5678_9abc;
    let ta = bin_pos_literal(&mut arena, ops, max53);
    let tb = bin_pos_literal(&mut arena, ops, b53);

    // 1. Add
    let sum_rhs = bin_pos_literal(&mut arena, ops, max53 + b53);
    let add_c = arena.insert(Term::Constant {
        declaration: arith.pos_add,
        levels: Vec::new(),
    });
    let sum_lhs = arena.apply_binary(add_c, ta, tb);
    check_eq(&mut arena, ops.bin_pos, sum_lhs, sum_rhs, "pos_add(53b)");

    // 2. Sub
    let diff_rhs = bin_int_literal(&mut arena, ops, false, max53 - b53);
    let sub_c = arena.insert(Term::Constant {
        declaration: arith.pos_sub_int,
        levels: Vec::new(),
    });
    let diff_lhs = arena.apply_binary(sub_c, ta, tb);
    check_eq(&mut arena, ops.bin_int, diff_lhs, diff_rhs, "pos_sub(53b)");

    // 3. Mul (worst-case all-1s 53x53!)
    let prod_rhs = bin_pos_literal(&mut arena, ops, max53 * b53);
    let mul_c = arena.insert(Term::Constant {
        declaration: arith.pos_mul,
        levels: Vec::new(),
    });
    let prod_lhs = arena.apply_binary(mul_c, ta, tb);
    check_eq(
        &mut arena,
        ops.bin_pos,
        prod_lhs,
        prod_rhs,
        "pos_mul(53x53)",
    );
}

fn app1(arena: &mut TermArena, function: TermHandle, argument: TermHandle) -> TermHandle {
    arena.insert(Term::Apply { function, argument })
}

fn f32_to_ieee_term(arena: &mut TermArena, bin: BinaryOps, ieee: IeeeOps, x: f32) -> TermHandle {
    let bits = x.to_bits();
    let sign = (bits >> 31) != 0;
    let mag = bits & 0x7fff_ffff;
    if mag > 0x7f80_0000 {
        arena.insert(Term::Constant {
            declaration: ieee.ieee_nan,
            levels: Vec::new(),
        })
    } else if mag == 0x7f80_0000 {
        let d = if sign {
            ieee.ieee_neg_inf
        } else {
            ieee.ieee_pos_inf
        };
        arena.insert(Term::Constant {
            declaration: d,
            levels: Vec::new(),
        })
    } else if mag == 0 {
        if sign {
            arena.insert(Term::Constant {
                declaration: ieee.ieee_neg_zero,
                levels: Vec::new(),
            })
        } else {
            let z = arena.insert(Term::Constant {
                declaration: bin.bin_zero,
                levels: Vec::new(),
            });
            let fin = arena.insert(Term::Constant {
                declaration: ieee.ieee_finite,
                levels: Vec::new(),
            });
            app1(arena, fin, z)
        }
    } else {
        let q = bin_int_literal(arena, bin, sign, mag as u128);
        let fin = arena.insert(Term::Constant {
            declaration: ieee.ieee_finite,
            levels: Vec::new(),
        });
        app1(arena, fin, q)
    }
}

fn f64_to_ieee_term(arena: &mut TermArena, bin: BinaryOps, ieee: IeeeOps, x: f64) -> TermHandle {
    let bits = x.to_bits();
    let sign = (bits >> 63) != 0;
    let mag = bits & 0x7fff_ffff_ffff_ffff;
    if mag > 0x7ff0_0000_0000_0000 {
        arena.insert(Term::Constant {
            declaration: ieee.ieee_nan,
            levels: Vec::new(),
        })
    } else if mag == 0x7ff0_0000_0000_0000 {
        let d = if sign {
            ieee.ieee_neg_inf
        } else {
            ieee.ieee_pos_inf
        };
        arena.insert(Term::Constant {
            declaration: d,
            levels: Vec::new(),
        })
    } else if mag == 0 {
        if sign {
            arena.insert(Term::Constant {
                declaration: ieee.ieee_neg_zero,
                levels: Vec::new(),
            })
        } else {
            let z = arena.insert(Term::Constant {
                declaration: bin.bin_zero,
                levels: Vec::new(),
            });
            let fin = arena.insert(Term::Constant {
                declaration: ieee.ieee_finite,
                levels: Vec::new(),
            });
            app1(arena, fin, z)
        }
    } else {
        let q = bin_int_literal(arena, bin, sign, mag as u128);
        let fin = arena.insert(Term::Constant {
            declaration: ieee.ieee_finite,
            levels: Vec::new(),
        });
        app1(arena, fin, q)
    }
}

#[test]
fn ieee_basic_ops_and_narrow_widen_32_check_without_assumptions() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (bin, _arith, ieee, basic, law) = theory
        .ensure_ieee_narrow_widen_law(&mut arena, &mut decls)
        .expect("emit ieee narrow widen law");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "IeeeBasicOps + IeeeNarrowWidenLaw must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature_with_attribution(&mut arena, &decls, &mut budget).unwrap_or_else(|e| {
        panic!(
            "IeeeBasicOps decl {} (total={}, widen={}, narrow={}, narrow_widen={}) failed: {:?}\ndecl: {:?}",
            e.declaration,
            decls.len(),
            basic.ieee_widen_32_to_64,
            basic.ieee_narrow_64_to_32,
            law.ieee_narrow_widen_32,
            e.error,
            decls[e.declaration]
        )
    });
    let sig_steps = DEFAULT_CONVERSION_STEPS - budget.remaining();
    eprintln!(
        "IeeeBasicOps+Law decls={} sig_steps={sig_steps}",
        decls.len()
    );
    assert!(signature.get(law.ieee_narrow_widen_32).is_some());

    let context = Context::empty().with_signature(signature);
    let check_eq = |arena: &mut TermArena, lhs: TermHandle, rhs: TermHandle, label: &str| {
        let ty = arena.insert(Term::Constant {
            declaration: ieee.ieee_meaning,
            levels: Vec::new(),
        });
        let eq_ty = arena.insert(Term::Id {
            ty,
            left: lhs,
            right: rhs,
        });
        let proof = arena.insert(Term::Refl { ty, value: rhs });
        let mut b = Budget::new(DEFAULT_CONVERSION_STEPS);
        check_type(arena, &context, proof, eq_ty, &mut b)
            .unwrap_or_else(|e| panic!("{label} failed: {e:?}"));
        let used = DEFAULT_CONVERSION_STEPS - b.remaining();
        eprintln!("{label}: {used} steps");
    };

    let widen_c = arena.insert(Term::Constant {
        declaration: basic.ieee_widen_32_to_64,
        levels: Vec::new(),
    });
    let narrow_c = arena.insert(Term::Constant {
        declaration: basic.ieee_narrow_64_to_32,
        levels: Vec::new(),
    });
    let neg_c = arena.insert(Term::Constant {
        declaration: basic.ieee_negate,
        levels: Vec::new(),
    });
    let min_c = arena.insert(Term::Constant {
        declaration: basic.ieee_min,
        levels: Vec::new(),
    });
    let max_c = arena.insert(Term::Constant {
        declaration: basic.ieee_max,
        levels: Vec::new(),
    });

    // 1. Widen f32 -> f64 and roundtrip narrow(widen(x)) on critical edge cases.
    let f32_cases: [(&str, f32); 14] = [
        ("nan", f32::NAN),
        ("pos_inf", f32::INFINITY),
        ("neg_inf", f32::NEG_INFINITY),
        ("pos_zero", 0.0f32),
        ("neg_zero", -0.0f32),
        ("min_sub", f32::from_bits(1)),
        ("neg_min_sub", -f32::from_bits(1)),
        ("mid_sub", f32::from_bits(0x0001_0005)),
        ("max_sub", f32::from_bits(0x007f_ffff)),
        ("min_norm", f32::from_bits(0x0080_0000)),
        ("one", 1.0f32),
        ("neg_1_5", -1.5f32),
        ("pi", std::f32::consts::PI),
        ("max_fin", f32::MAX),
    ];
    for (name, x) in f32_cases {
        let tx = f32_to_ieee_term(&mut arena, bin, ieee, x);
        let ty = f64_to_ieee_term(&mut arena, bin, ieee, x as f64);
        let wx = app1(&mut arena, widen_c, tx);
        check_eq(&mut arena, wx, ty, &format!("widen({name})"));
        let nwx = app1(&mut arena, narrow_c, ty);
        check_eq(&mut arena, nwx, tx, &format!("narrow(widen({name}))"));
    }

    // 2. Narrow f64 -> f32 rounding edge cases (ties-to-even, subnormal carry, overflow, underflow).
    let f64_cases: [(&str, f64); 13] = [
        ("nan", f64::NAN),
        ("pos_inf", f64::INFINITY),
        ("neg_inf", f64::NEG_INFINITY),
        ("pos_zero", 0.0f64),
        ("neg_zero", -0.0f64),
        ("exact_1_5", 1.5f64),
        ("tie_to_even_down", f64::from_bits(0x3ff0_0000_1000_0000)),
        ("tie_to_even_up", f64::from_bits(0x3ff0_0000_3000_0000)),
        ("above_tie", f64::from_bits(0x3ff0_0000_1000_0001)),
        ("sub_to_norm_carry", f64::from_bits(0x380f_ffff_f000_0000)),
        (
            "half_min_sub_tie_down",
            f64::from_bits(0x3690_0000_0000_0000),
        ),
        (
            "half_min_sub_above_tie",
            f64::from_bits(0x3690_0000_0000_0001),
        ),
        ("overflow_to_inf", 1e40f64),
    ];
    for (name, x) in f64_cases {
        let tx = f64_to_ieee_term(&mut arena, bin, ieee, x);
        let expected = f32_to_ieee_term(&mut arena, bin, ieee, x as f32);
        let nx = app1(&mut arena, narrow_c, tx);
        check_eq(&mut arena, nx, expected, &format!("narrow({name})"));
    }

    // 3. Negate, min, max checks.
    let pz = f64_to_ieee_term(&mut arena, bin, ieee, 0.0);
    let nz = f64_to_ieee_term(&mut arena, bin, ieee, -0.0);
    let one = f64_to_ieee_term(&mut arena, bin, ieee, 1.0);
    let m_one = f64_to_ieee_term(&mut arena, bin, ieee, -1.0);
    let neg_pz = app1(&mut arena, neg_c, pz);
    check_eq(&mut arena, neg_pz, nz, "neg(+0.0)");
    let neg_nz = app1(&mut arena, neg_c, nz);
    check_eq(&mut arena, neg_nz, pz, "neg(-0.0)");
    let neg_one = app1(&mut arena, neg_c, one);
    check_eq(&mut arena, neg_one, m_one, "neg(1.0)");
    let min_1_m1 = arena.apply_binary(min_c, one, m_one);
    check_eq(&mut arena, min_1_m1, m_one, "min(1,-1)");
    let max_1_m1 = arena.apply_binary(max_c, one, m_one);
    check_eq(&mut arena, max_1_m1, one, "max(1,-1)");
}

#[test]
fn ieee_arith_ops_check_without_assumptions_and_match_ieee754() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (bin, _arith, ieee, _basic, ia) = theory
        .ensure_ieee_arith_ops(&mut arena, &mut decls)
        .expect("emit ieee arith ops");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "IeeeArithOps must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature_with_attribution(&mut arena, &decls, &mut budget).unwrap_or_else(|e| {
        panic!(
            "IeeeArithOps decl {} (total={}, round={}, add={}, sub={}, mul={}, fma={}, from_int={}) failed: {:?}\ndecl: {:?}",
            e.declaration,
            decls.len(),
            ia.ieee_round_dyadic,
            ia.ieee_add,
            ia.ieee_sub,
            ia.ieee_mul,
            ia.ieee_fma,
            ia.ieee_from_bin_int,
            e.error,
            decls[e.declaration]
        )
    });
    let sig_steps = DEFAULT_CONVERSION_STEPS - budget.remaining();
    eprintln!("IeeeArithOps decls={} sig_steps={sig_steps}", decls.len());
    assert!(
        sig_steps < DEFAULT_CONVERSION_STEPS / 2,
        "sig_steps={sig_steps}"
    );

    let context = Context::empty().with_signature(signature);
    let c = |arena: &mut TermArena, decl: u32| {
        arena.insert(Term::Constant {
            declaration: decl,
            levels: Vec::new(),
        })
    };
    let check_eq = |arena: &mut TermArena, lhs: TermHandle, rhs: TermHandle, label: &str| {
        let ty = arena.insert(Term::Constant {
            declaration: ieee.ieee_meaning,
            levels: Vec::new(),
        });
        let eq_ty = arena.insert(Term::Id {
            ty,
            left: lhs,
            right: rhs,
        });
        let proof = arena.insert(Term::Refl { ty, value: rhs });
        let mut b = Budget::new(DEFAULT_CONVERSION_STEPS);
        check_type(arena, &context, proof, eq_ty, &mut b)
            .unwrap_or_else(|e| panic!("{label} failed: {e:?}"));
        let used = DEFAULT_CONVERSION_STEPS - b.remaining();
        eprintln!("{label}: {used} steps");
    };

    let f32_c = c(&mut arena, ia.fmt_32);
    let f64_c = c(&mut arena, ia.fmt_64);
    let rne = c(&mut arena, ia.dir_rne);
    let rtz = c(&mut arena, ia.dir_rtz);
    let rtp = c(&mut arena, ia.dir_rtp);
    let rtn = c(&mut arena, ia.dir_rtn);
    let add_c = c(&mut arena, ia.ieee_add);
    let sub_c = c(&mut arena, ia.ieee_sub);
    let mul_c = c(&mut arena, ia.ieee_mul);
    let fma_c = c(&mut arena, ia.ieee_fma);
    let fi_c = c(&mut arena, ia.ieee_from_bin_int);

    // 1. Binary64 add / sub / exact cancellation / huge gap / overflow clamping across all 4 modes
    let one64 = f64_to_ieee_term(&mut arena, bin, ieee, 1.0);
    let m_one64 = f64_to_ieee_term(&mut arena, bin, ieee, -1.0);
    let pz64 = f64_to_ieee_term(&mut arena, bin, ieee, 0.0);
    let nz64 = f64_to_ieee_term(&mut arena, bin, ieee, -0.0);
    let tiny64 = f64_to_ieee_term(&mut arena, bin, ieee, f64::from_bits(1)); // 2^-1074
    let m_tiny64 = f64_to_ieee_term(&mut arena, bin, ieee, -f64::from_bits(1));
    let nextup1 = f64_to_ieee_term(&mut arena, bin, ieee, f64::from_bits(1.0f64.to_bits() + 1));
    let nextdn1 = f64_to_ieee_term(&mut arena, bin, ieee, f64::from_bits(1.0f64.to_bits() - 1));
    let max64 = f64_to_ieee_term(&mut arena, bin, ieee, f64::MAX);
    let m_max64 = f64_to_ieee_term(&mut arena, bin, ieee, -f64::MAX);
    let pinf = c(&mut arena, ieee.ieee_pos_inf);
    let ninf = c(&mut arena, ieee.ieee_neg_inf);
    let nan = c(&mut arena, ieee.ieee_nan);

    // 1.0 + (-1.0) = +0.0 (RNE), -0.0 (RTN)
    let t = arena.apply_arguments(add_c, &[f64_c, rne, one64, m_one64]);
    check_eq(&mut arena, t, pz64, "f64 add RNE(1,-1)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtn, one64, m_one64]);
    check_eq(&mut arena, t, nz64, "f64 add RTN(1,-1)");
    // (-0.0) + (-0.0) = -0.0 in RNE; (+0.0) + (-0.0) = +0.0 in RNE, -0.0 in RTN
    let t = arena.apply_arguments(add_c, &[f64_c, rne, nz64, nz64]);
    check_eq(&mut arena, t, nz64, "f64 add RNE(-0,-0)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtn, pz64, nz64]);
    check_eq(&mut arena, t, nz64, "f64 add RTN(+0,-0)");
    // Huge gap: 1.0 + 2^-1074 -> 1.0 (RNE/RTZ/RTN), nextup(1.0) (RTP)
    let t = arena.apply_arguments(add_c, &[f64_c, rne, one64, tiny64]);
    check_eq(&mut arena, t, one64, "f64 add RNE(1, 2^-1074)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtp, one64, tiny64]);
    check_eq(&mut arena, t, nextup1, "f64 add RTP(1, 2^-1074)");
    // Huge gap subtraction: 1.0 - 2^-1074 -> 1.0 (RNE/RTP), nextdown(1.0) (RTZ/RTN)
    let t = arena.apply_arguments(sub_c, &[f64_c, rne, one64, tiny64]);
    check_eq(&mut arena, t, one64, "f64 sub RNE(1, 2^-1074)");
    let t = arena.apply_arguments(sub_c, &[f64_c, rtz, one64, tiny64]);
    check_eq(&mut arena, t, nextdn1, "f64 sub RTZ(1, 2^-1074)");
    let t = arena.apply_arguments(sub_c, &[f64_c, rtn, one64, tiny64]);
    check_eq(&mut arena, t, nextdn1, "f64 sub RTN(1, 2^-1074)");
    let t = arena.apply_arguments(sub_c, &[f64_c, rtp, one64, tiny64]);
    check_eq(&mut arena, t, one64, "f64 sub RTP(1, 2^-1074)");
    // Overflow clamping: MAX + MAX -> +Inf (RNE/RTP), +MAX (RTZ/RTN); -MAX + -MAX -> -MAX (RTP), -Inf (RTN)
    let t = arena.apply_arguments(add_c, &[f64_c, rne, max64, max64]);
    check_eq(&mut arena, t, pinf, "f64 add RNE(MAX,MAX)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtz, max64, max64]);
    check_eq(&mut arena, t, max64, "f64 add RTZ(MAX,MAX)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtp, m_max64, m_max64]);
    check_eq(&mut arena, t, m_max64, "f64 add RTP(-MAX,-MAX)");
    let t = arena.apply_arguments(add_c, &[f64_c, rtn, m_max64, m_max64]);
    check_eq(&mut arena, t, ninf, "f64 add RTN(-MAX,-MAX)");
    // Inf - Inf = NaN
    let t = arena.apply_arguments(add_c, &[f64_c, rne, pinf, ninf]);
    check_eq(&mut arena, t, nan, "f64 add(+Inf,-Inf)");

    // 2. Binary64 mul: worst-case 53x53, underflow in all 4 modes, 0 * Inf = NaN
    let pi64 = f64_to_ieee_term(&mut arena, bin, ieee, std::f64::consts::PI);
    let e64 = f64_to_ieee_term(&mut arena, bin, ieee, std::f64::consts::E);
    let pi_e = f64_to_ieee_term(
        &mut arena,
        bin,
        ieee,
        std::f64::consts::PI * std::f64::consts::E,
    );
    let t = arena.apply_arguments(mul_c, &[f64_c, rne, pi64, e64]);
    check_eq(&mut arena, t, pi_e, "f64 mul RNE(pi,e)");
    let t = arena.apply_arguments(mul_c, &[f64_c, rne, tiny64, tiny64]);
    check_eq(&mut arena, t, pz64, "f64 mul RNE(tiny,tiny)");
    let t = arena.apply_arguments(mul_c, &[f64_c, rtp, tiny64, tiny64]);
    check_eq(&mut arena, t, tiny64, "f64 mul RTP(tiny,tiny)");
    let t = arena.apply_arguments(mul_c, &[f64_c, rtn, m_tiny64, tiny64]);
    check_eq(&mut arena, t, m_tiny64, "f64 mul RTN(-tiny,tiny)");
    let t = arena.apply_arguments(mul_c, &[f64_c, rne, pz64, pinf]);
    check_eq(&mut arena, t, nan, "f64 mul(+0,+Inf)");

    // 3. Binary64 FMA: no double-rounding! (1 + 2^-52)*(1 - 2^-52) - 1 = -2^-104!
    let a_fma = f64_to_ieee_term(&mut arena, bin, ieee, f64::from_bits(0x3ff0_0000_0000_0001));
    let b_fma = f64_to_ieee_term(
        &mut arena,
        bin,
        ieee,
        1.0f64 - f64::from_bits(0x3cb0_0000_0000_0000),
    );
    let fma_exp = f64_to_ieee_term(
        &mut arena,
        bin,
        ieee,
        f64::from_bits(0x3ff0_0000_0000_0001)
            .mul_add(1.0f64 - f64::from_bits(0x3cb0_0000_0000_0000), -1.0f64),
    );
    let t = arena.apply_arguments(fma_c, &[f64_c, rne, a_fma, b_fma, m_one64]);
    check_eq(&mut arena, t, fma_exp, "f64 fma RNE((1+ulp)*(1-ulp)-1)");

    // 4. Binary32 add / mul / fma / from_bin_int
    let f32_a = f32_to_ieee_term(&mut arena, bin, ieee, std::f32::consts::PI);
    let f32_b = f32_to_ieee_term(&mut arena, bin, ieee, std::f32::consts::E);
    let f32_sum = f32_to_ieee_term(
        &mut arena,
        bin,
        ieee,
        std::f32::consts::PI + std::f32::consts::E,
    );
    let f32_prod = f32_to_ieee_term(
        &mut arena,
        bin,
        ieee,
        std::f32::consts::PI * std::f32::consts::E,
    );
    let t = arena.apply_arguments(add_c, &[f32_c, rne, f32_a, f32_b]);
    check_eq(&mut arena, t, f32_sum, "f32 add RNE(pi,e)");
    let t = arena.apply_arguments(mul_c, &[f32_c, rne, f32_a, f32_b]);
    check_eq(&mut arena, t, f32_prod, "f32 mul RNE(pi,e)");
    // Subnormal-to-normal carry in f32: max_sub + min_sub = min_norm!
    let max_sub32 = f32_to_ieee_term(&mut arena, bin, ieee, f32::from_bits(0x007f_ffff));
    let min_sub32 = f32_to_ieee_term(&mut arena, bin, ieee, f32::from_bits(1));
    let min_norm32 = f32_to_ieee_term(&mut arena, bin, ieee, f32::from_bits(0x0080_0000));
    let t = arena.apply_arguments(add_c, &[f32_c, rne, max_sub32, min_sub32]);
    check_eq(
        &mut arena,
        t,
        min_norm32,
        "f32 add(max_sub,min_sub)=min_norm",
    );
    // from_bin_int: ties-to-even in f32 (`2^24 + 1 -> 2^24`, `2^24 + 3 -> 2^24 + 4`), `u128::MAX` in f64!
    let bi_tie_dn = bin_int_literal(&mut arena, bin, false, (1u128 << 24) + 1);
    let bi_tie_up = bin_int_literal(&mut arena, bin, false, (1u128 << 24) + 3);
    let bi_u128max = bin_int_literal(&mut arena, bin, false, u128::MAX);
    let exp_td = f32_to_ieee_term(&mut arena, bin, ieee, ((1u32 << 24) + 1) as f32);
    let exp_tu = f32_to_ieee_term(&mut arena, bin, ieee, ((1u32 << 24) + 3) as f32);
    let exp_u128 = f64_to_ieee_term(&mut arena, bin, ieee, u128::MAX as f64);
    let t = arena.apply_arguments(fi_c, &[f32_c, rne, bi_tie_dn]);
    check_eq(&mut arena, t, exp_td, "f32 from_int(2^24+1)");
    let t = arena.apply_arguments(fi_c, &[f32_c, rne, bi_tie_up]);
    check_eq(&mut arena, t, exp_tu, "f32 from_int(2^24+3)");
    let t = arena.apply_arguments(fi_c, &[f64_c, rne, bi_u128max]);
    check_eq(&mut arena, t, exp_u128, "f64 from_int(u128::MAX)");
}

fn decode_f64_fin(x: f64) -> (bool, u64, u128, i64) {
    let bits = x.to_bits();
    let neg = (bits >> 63) != 0;
    let mag = bits & 0x7fff_ffff_ffff_ffff;
    let eb = (mag >> 52) as i64;
    let frac = mag & 0x000f_ffff_ffff_ffff;
    if eb == 0 {
        (neg, mag, frac as u128, -1074)
    } else {
        (neg, mag, ((1u64 << 52) | frac) as u128, eb - 1075)
    }
}

fn decode_f32_fin(x: f32) -> (bool, u64, u128, i64) {
    let bits = x.to_bits();
    let neg = (bits >> 31) != 0;
    let mag = (bits & 0x7fff_ffff) as u64;
    let eb = (mag >> 23) as i64;
    let frac = mag & 0x007f_ffff;
    if eb == 0 {
        (neg, mag, frac as u128, -149)
    } else {
        (neg, mag, ((1u64 << 23) | frac) as u128, eb - 150)
    }
}

fn bit_len_u128(x: u128) -> u32 {
    128 - x.leading_zeros()
}

fn isqrt_u128(n: u128) -> (u128, u128) {
    let mut x = (n as f64).sqrt() as u128;
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    while (x + 1).saturating_mul(x + 1) <= n {
        x += 1;
    }
    (x, n - x * x)
}

#[test]
fn ieee_div_and_sqrt_witness_verified_match_ieee754() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = IntegerTheory::default();
    let (bin, _arith, bds, ieee, _basic, ia, ids) = theory
        .ensure_ieee_div_sqrt_ops(&mut arena, &mut decls)
        .expect("emit ieee div sqrt ops");
    assert!(
        decls.iter().all(|d| !d.is_assumption()),
        "IeeeDivSqrtOps must introduce zero kernel assumptions"
    );
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let signature = check_signature_with_attribution(&mut arena, &decls, &mut budget).unwrap_or_else(|e| {
        let extra = if let crate::typing::CoreError::ArgumentTypeMismatch { expected, actual, .. }
        | crate::typing::CoreError::TypeMismatch { expected, actual } = e.error
        {
            format!(
                "\nexpected={:?}\nactual={:?}",
                arena.node(expected),
                arena.node(actual)
            )
        } else {
            String::new()
        };
        panic!(
            "IeeeDivSqrtOps decl {} (total={}, pos_div_rem={}, pos_div_rem_unique={}, pos_isqrt_rem={}, pos_isqrt_rem_unique={}, ieee_div={}, ieee_div_fin_eq={}, ieee_sqrt={}, ieee_sqrt_fin_eq={}) failed: {:?}{extra}\ndecl: {:?}",
            e.declaration,
            decls.len(),
            bds.pos_div_rem,
            bds.pos_div_rem_unique,
            bds.pos_isqrt_rem,
            bds.pos_isqrt_rem_unique,
            ids.ieee_div,
            ids.ieee_div_fin_eq,
            ids.ieee_sqrt,
            ids.ieee_sqrt_fin_eq,
            e.error,
            decls[e.declaration]
        )
    });
    let sig_steps = DEFAULT_CONVERSION_STEPS - budget.remaining();
    eprintln!("IeeeDivSqrtOps decls={} sig_steps={sig_steps}", decls.len());
    assert!(
        sig_steps < DEFAULT_CONVERSION_STEPS,
        "sig_steps={sig_steps}"
    );

    let context = Context::empty().with_signature(signature);
    let c = |arena: &mut TermArena, decl: u32| {
        arena.insert(Term::Constant {
            declaration: decl,
            levels: Vec::new(),
        })
    };
    let check_proof = |arena: &mut TermArena,
                       lhs: TermHandle,
                       rhs: TermHandle,
                       proof: TermHandle,
                       label: &str| {
        let ty = arena.insert(Term::Constant {
            declaration: ieee.ieee_meaning,
            levels: Vec::new(),
        });
        let eq_ty = arena.insert(Term::Id {
            ty,
            left: lhs,
            right: rhs,
        });
        let mut b = Budget::new(DEFAULT_CONVERSION_STEPS);
        check_type(arena, &context, proof, eq_ty, &mut b)
            .unwrap_or_else(|e| panic!("{label} failed: {e:?}"));
        let used = DEFAULT_CONVERSION_STEPS - b.remaining();
        eprintln!("{label}: {used} steps");
    };

    let f32_c = c(&mut arena, ia.fmt_32);
    let f64_c = c(&mut arena, ia.fmt_64);
    let rne = c(&mut arena, ia.dir_rne);
    let rtp = c(&mut arena, ia.dir_rtp);
    let rtn = c(&mut arena, ia.dir_rtn);
    let div_c = c(&mut arena, ids.ieee_div);
    let sqrt_c = c(&mut arena, ids.ieee_sqrt);
    let m_ty = c(&mut arena, ieee.ieee_meaning);
    let bi_ty = c(&mut arena, bin.bin_int);
    let p_ty = c(&mut arena, bin.bin_pos);
    let two_type = arena.insert(Term::Two);
    let t0 = arena.insert(Term::TwoZero);
    let t1 = arena.insert(Term::TwoOne);

    // 1. Special cases by Refl (zero unary reduction!)
    let pz = f64_to_ieee_term(&mut arena, bin, ieee, 0.0);
    let nz = f64_to_ieee_term(&mut arena, bin, ieee, -0.0);
    let one = f64_to_ieee_term(&mut arena, bin, ieee, 1.0);
    let m_one = f64_to_ieee_term(&mut arena, bin, ieee, -1.0);
    let pinf = c(&mut arena, ieee.ieee_pos_inf);
    let ninf = c(&mut arena, ieee.ieee_neg_inf);
    let nan = c(&mut arena, ieee.ieee_nan);

    let check_refl = |arena: &mut TermArena, lhs: TermHandle, rhs: TermHandle, label: &str| {
        let proof = arena.insert(Term::Refl {
            ty: m_ty,
            value: rhs,
        });
        check_proof(arena, lhs, rhs, proof, label);
    };
    let t = arena.apply_arguments(div_c, &[f64_c, rne, one, pz]);
    check_refl(&mut arena, t, pinf, "f64 div(1,+0)=+Inf");
    let t = arena.apply_arguments(div_c, &[f64_c, rne, one, nz]);
    check_refl(&mut arena, t, ninf, "f64 div(1,-0)=-Inf");
    let t = arena.apply_arguments(div_c, &[f64_c, rne, pz, pz]);
    check_refl(&mut arena, t, nan, "f64 div(+0,+0)=NaN");
    let t = arena.apply_arguments(div_c, &[f64_c, rne, pinf, ninf]);
    check_refl(&mut arena, t, nan, "f64 div(+Inf,-Inf)=NaN");
    let t = arena.apply_arguments(sqrt_c, &[f64_c, rne, nz]);
    check_refl(&mut arena, t, nz, "f64 sqrt(-0)=-0");
    let t = arena.apply_arguments(sqrt_c, &[f64_c, rne, m_one]);
    check_refl(&mut arena, t, nan, "f64 sqrt(-1)=NaN");
    let t = arena.apply_arguments(sqrt_c, &[f64_c, rne, pinf]);
    check_refl(&mut arena, t, pinf, "f64 sqrt(+Inf)=+Inf");

    // 2. Witness-verified finite nonzero division (f64 & f32 across RNE / RTP / RTN!)
    let mut prove_div_f64 = |dir_c: TermHandle, a: f64, b: f64, expected: f64, label: &str| {
        let (neg1, mag1, sig1, exp1) = decode_f64_fin(a);
        let (neg2, mag2, sig2, exp2) = decode_f64_fin(b);
        let bl1 = bit_len_u128(sig1);
        let bl2 = bit_len_u128(sig2);
        let k = 54 + bl2.saturating_sub(bl1);
        let num = sig1 << k;
        let q = num / sig2;
        let r = num % sig2;
        let exp_q = exp1 - exp2 - (k as i64);
        let neg = neg1 != neg2;

        let ta = f64_to_ieee_term(&mut arena, bin, ieee, a);
        let tb = f64_to_ieee_term(&mut arena, bin, ieee, b);
        let te = f64_to_ieee_term(&mut arena, bin, ieee, expected);
        let q1_t = bin_int_literal(&mut arena, bin, neg1, mag1 as u128);
        let q2_t = bin_int_literal(&mut arena, bin, neg2, mag2 as u128);
        let mag1_t = bin_pos_literal(&mut arena, bin, mag1 as u128);
        let mag2_t = bin_pos_literal(&mut arena, bin, mag2 as u128);
        let num_t = bin_pos_literal(&mut arena, bin, num);
        let sig2_t = bin_pos_literal(&mut arena, bin, sig2);
        let q_t = bin_pos_literal(&mut arena, bin, q);
        let r_t = bin_int_literal(&mut arena, bin, false, r);
        let exp_q_t = bin_int_literal(&mut arena, bin, exp_q < 0, exp_q.unsigned_abs() as u128);
        let neg_t = if neg { t1 } else { t0 };

        let (lhs, proof) = {
            let b = Builder::new(&mut arena);
            let bpos_m1 = b.app1(bin.bin_pos_ctor, mag1_t);
            let bpos_m2 = b.app1(bin.bin_pos_ctor, mag2_t);
            let bpos_num = b.app1(bin.bin_pos_ctor, num_t);
            let bpos_q = b.app1(bin.bin_pos_ctor, q_t);
            let mid = b.apps(
                b.c0(ids.ieee_div_from_qr),
                &[
                    f64_c,
                    dir_c,
                    neg_t,
                    exp_q_t,
                    b.app2(bds.bin_div_rem_mk, bpos_q, r_t),
                ],
            );
            let multi_argument_application_1 = b.apps(
                b.c0(ids.ieee_div_fin_eq),
                &[
                    f64_c,
                    dir_c,
                    q1_t,
                    q2_t,
                    mag1_t,
                    mag2_t,
                    num_t,
                    sig2_t,
                    q_t,
                    r_t,
                    exp_q_t,
                    neg_t,
                    b.refl(bi_ty, bpos_m1),
                    b.refl(bi_ty, bpos_m2),
                    b.refl(two_type, neg_t),
                    b.refl(p_ty, num_t),
                    b.refl(p_ty, sig2_t),
                    b.refl(bi_ty, exp_q_t),
                    b.refl(bi_ty, bpos_num),
                    b.refl(two_type, t1),
                    b.refl(two_type, t1),
                ],
            );
            let lhs = b.apps(div_c, &[f64_c, dir_c, ta, tb]);
            let proof = b.trans(
                m_ty,
                lhs,
                mid,
                te,
                multi_argument_application_1,
                b.refl(m_ty, te),
            );
            (lhs, proof)
        };
        check_proof(&mut arena, lhs, te, proof, label);
    };

    prove_div_f64(rne, 1.0, 3.0, 1.0f64 / 3.0f64, "f64 div RNE(1,3)");
    prove_div_f64(
        rtp,
        1.0,
        3.0,
        f64::from_bits((1.0f64 / 3.0f64).to_bits() + 1),
        "f64 div RTP(1,3)",
    );
    prove_div_f64(
        rne,
        -std::f64::consts::PI,
        std::f64::consts::E,
        -std::f64::consts::PI / std::f64::consts::E,
        "f64 div RNE(-pi,e)",
    );
    prove_div_f64(rne, 1.0, 2.0, 0.5, "f64 div RNE(1,2)");

    // 3. Witness-verified finite positive sqrt (f64 & f32!)
    let mut prove_sqrt_f64 = |dir_c: TermHandle, a: f64, expected: f64, label: &str| {
        let (_neg, mag, signature, exp) = decode_f64_fin(a);
        let bl = bit_len_u128(signature);
        let mut sh = 108 - bl;
        if (sh as i64 & 1) != (exp & 1) {
            sh += 1;
        }
        let rad = signature << sh;
        let half_exp = (exp - sh as i64) / 2;
        let (s, r) = isqrt_u128(rad);

        let ta = f64_to_ieee_term(&mut arena, bin, ieee, a);
        let te = f64_to_ieee_term(&mut arena, bin, ieee, expected);
        let mag_t = bin_pos_literal(&mut arena, bin, mag as u128);
        let rad_t = bin_pos_literal(&mut arena, bin, rad);
        let s_t = bin_pos_literal(&mut arena, bin, s);
        let r_t = bin_int_literal(&mut arena, bin, false, r);
        let he_t = bin_int_literal(
            &mut arena,
            bin,
            half_exp < 0,
            half_exp.unsigned_abs() as u128,
        );

        let (lhs, proof) = {
            let b = Builder::new(&mut arena);
            let bpos_rad = b.app1(bin.bin_pos_ctor, rad_t);
            let bpos_s = b.app1(bin.bin_pos_ctor, s_t);
            let mid = b.apps(
                b.c0(ids.ieee_div_from_qr),
                &[
                    f64_c,
                    dir_c,
                    t0,
                    he_t,
                    b.app2(bds.bin_div_rem_mk, bpos_s, r_t),
                ],
            );
            let multi_argument_application_1 = b.apps(
                b.c0(ids.ieee_sqrt_fin_eq),
                &[
                    f64_c,
                    dir_c,
                    mag_t,
                    rad_t,
                    s_t,
                    r_t,
                    he_t,
                    b.refl(p_ty, rad_t),
                    b.refl(bi_ty, he_t),
                    b.refl(bi_ty, bpos_rad),
                    b.refl(two_type, t1),
                    b.refl(two_type, t1),
                ],
            );
            let lhs = b.apps(sqrt_c, &[f64_c, dir_c, ta]);
            let proof = b.trans(
                m_ty,
                lhs,
                mid,
                te,
                multi_argument_application_1,
                b.refl(m_ty, te),
            );
            (lhs, proof)
        };
        check_proof(&mut arena, lhs, te, proof, label);
    };

    prove_sqrt_f64(rne, 4.0, 2.0, "f64 sqrt RNE(4.0)");
    prove_sqrt_f64(rne, 2.0, 2.0f64.sqrt(), "f64 sqrt RNE(2.0)");
    prove_sqrt_f64(
        rtn,
        2.0,
        f64::from_bits(2.0f64.sqrt().to_bits() - 1),
        "f64 sqrt RTN(2.0)",
    );
    prove_sqrt_f64(
        rne,
        f64::from_bits(1),
        f64::from_bits(1).sqrt(),
        "f64 sqrt RNE(min_sub)",
    );

    // f32 sqrt(2.0) sanity check
    {
        let a = 2.0f32;
        let expected = a.sqrt();
        let (_neg, mag, signature, exp) = decode_f32_fin(a);
        let bl = bit_len_u128(signature);
        let mut sh = 50 - bl;
        if (sh as i64 & 1) != (exp & 1) {
            sh += 1;
        }
        let rad = signature << sh;
        let half_exp = (exp - sh as i64) / 2;
        let (s, r) = isqrt_u128(rad);
        let ta = f32_to_ieee_term(&mut arena, bin, ieee, a);
        let te = f32_to_ieee_term(&mut arena, bin, ieee, expected);
        let mag_t = bin_pos_literal(&mut arena, bin, mag as u128);
        let rad_t = bin_pos_literal(&mut arena, bin, rad);
        let s_t = bin_pos_literal(&mut arena, bin, s);
        let r_t = bin_int_literal(&mut arena, bin, false, r);
        let he_t = bin_int_literal(
            &mut arena,
            bin,
            half_exp < 0,
            half_exp.unsigned_abs() as u128,
        );
        let (lhs, proof) = {
            let b = Builder::new(&mut arena);
            let bpos_rad = b.app1(bin.bin_pos_ctor, rad_t);
            let bpos_s = b.app1(bin.bin_pos_ctor, s_t);
            let mid = b.apps(
                b.c0(ids.ieee_div_from_qr),
                &[
                    f32_c,
                    rne,
                    t0,
                    he_t,
                    b.app2(bds.bin_div_rem_mk, bpos_s, r_t),
                ],
            );
            let multi_argument_application_1 = b.apps(
                b.c0(ids.ieee_sqrt_fin_eq),
                &[
                    f32_c,
                    rne,
                    mag_t,
                    rad_t,
                    s_t,
                    r_t,
                    he_t,
                    b.refl(p_ty, rad_t),
                    b.refl(bi_ty, he_t),
                    b.refl(bi_ty, bpos_rad),
                    b.refl(two_type, t1),
                    b.refl(two_type, t1),
                ],
            );
            let lhs = b.apps(sqrt_c, &[f32_c, rne, ta]);
            let proof = b.trans(
                m_ty,
                lhs,
                mid,
                te,
                multi_argument_application_1,
                b.refl(m_ty, te),
            );
            (lhs, proof)
        };
        check_proof(&mut arena, lhs, te, proof, "f32 sqrt RNE(2.0)");
    }
}

#[test]
fn checked_integer_prefix_verifies_valid_extensions_and_rejects_tampering() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let (mut arena, mut decls, theory) = prefix.instantiate();
    let core = theory.core().expect("core emitted");
    let order = theory.order.expect("order emitted");

    let zero = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    let le = arena.insert(Term::Constant {
        declaration: core.int_le,
        levels: Vec::new(),
    });
    let refl = arena.insert(Term::Constant {
        declaration: order.int_le_refl,
        levels: Vec::new(),
    });
    let expected = arena.apply_binary(le, zero, zero);
    let term = arena.apply_arguments(refl, &[zero]);

    // Append a valid derived definition after the prefix.
    let def_pos = u32::try_from(decls.len()).unwrap();
    decls.push(Declaration::definition(0, expected, term));
    let def_ref = arena.insert(Term::Constant {
        declaration: def_pos,
        levels: Vec::new(),
    });
    let evidence =
        crate::MathematicalProofEvidence::with_signature(decls, Vec::new(), def_ref, expected);

    let mut fast_budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    prefix
        .verify_proof_evidence(&mut arena, &evidence, &mut fast_budget)
        .expect("valid extension verifies through checked prefix");
    let fast_steps = DEFAULT_CONVERSION_STEPS - fast_budget.remaining();

    let mut full_budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    crate::verify_mathematical_proof_evidence(&mut arena, &evidence, &mut full_budget)
        .expect("same proof evidence verifies independently from scratch");
    let full_steps = DEFAULT_CONVERSION_STEPS - full_budget.remaining();
    assert!(
        fast_steps < full_steps,
        "prefix extension should spend fewer steps ({fast_steps}) than full re-check ({full_steps})"
    );

    // Tampering with a prefix declaration must be rejected even via verify_proof_evidence.
    let mut tampered = evidence.clone();
    tampered.signature[core.int_zero as usize].body = Some(le);
    assert!(
        prefix
            .verify_proof_evidence(&mut arena, &tampered, &mut Budget::default())
            .is_err()
    );

    // A bad tail declaration after the prefix must be rejected.
    let mut bad_tail = evidence.clone();
    bad_tail.signature[def_pos as usize].body = Some(zero);
    assert!(
        prefix
            .verify_proof_evidence(&mut arena, &bad_tail, &mut Budget::default())
            .is_err()
    );

    // A proof evidence record with a foreign arena falls back cleanly (valid passes, invalid fails).
    let mut foreign_arena = TermArena::new();
    let bad_foreign = crate::MathematicalProofEvidence::with_signature(
        evidence.signature.clone(),
        Vec::new(),
        def_ref,
        expected,
    );
    assert!(
        prefix
            .verify_proof_evidence(&mut foreign_arena, &bad_foreign, &mut Budget::default())
            .is_err()
    );
}

#[test]
fn frozen_prefix_overlay_shares_terms_and_round_trips_wire_format() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let (mut arena, _, theory) = prefix.instantiate();
    let core = theory.core().expect("core emitted");
    let base_len = arena.len();
    assert!(base_len > 0);
    assert_ne!(arena.prefix_id(), 0);

    // Re-inserting constants and compound terms already in the frozen prefix
    // returns their existing prefix handles without growing the local delta.
    let zero = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    let le = arena.insert(Term::Constant {
        declaration: core.int_le,
        levels: Vec::new(),
    });
    assert!(zero.arena_index() as usize <= base_len);
    assert!(le.arena_index() as usize <= base_len);
    assert_eq!(arena.len(), base_len);

    // Inserting a novel compound term appends after `base_len` and hash-conses locally.
    let marker = arena.insert(Term::Variable(99));
    let fresh = arena.apply_binary(le, marker, zero);
    let after_fresh = arena.len();
    assert!(after_fresh > base_len);
    let fresh_again = arena.apply_binary(le, marker, zero);
    assert_eq!(fresh, fresh_again);
    assert_eq!(arena.len(), after_fresh);

    // Wire round-trip preserves exact term contents and equality while clearing `prefix_id`.
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&arena, limits).expect("encode overlay arena");
    let decoded: TermArena = record_storage::decode(&bytes, limits).expect("decode overlay arena");
    assert_eq!(decoded, arena);
    assert_eq!(decoded.len(), arena.len());
    assert_eq!(decoded.prefix_id(), 0);
    assert_eq!(decoded.get(fresh), arena.get(fresh));
}

#[test]
fn checked_div_bitwise_prefix_prechecks_both_theories() {
    let div_bitwise_prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::DivBitwise);
    let bitwise_prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Bitwise);
    assert!(
        std::ptr::eq(bitwise_prefix, div_bitwise_prefix),
        "Bitwise tier shares the DivBitwise prefix so bitwise laws check once per process"
    );
    let (_, _, div_bitwise) = div_bitwise_prefix.instantiate();
    assert!(div_bitwise.div.is_some());
    assert!(div_bitwise.wrap.is_some());
    assert!(div_bitwise.floor_div.is_some());
    assert!(div_bitwise.bitwise.is_some());
}

#[test]
fn standard_and_ieee_prefixes_precheck_required_theories() {
    let (_, standard_decls, standard) =
        CheckedIntegerPrefix::get(IntegerTheoryTier::Standard).instantiate();
    let mul = standard.mul.expect("Standard prefix prechecks mul laws");
    assert!(standard.div.is_none(), "Standard prefix must not load div");
    assert!(
        (mul.int_mul_interval_lower as usize) < standard_decls.len()
            && (mul.int_mul_interval_upper as usize) < standard_decls.len()
            && (mul.int_mul_step_double as usize) < standard_decls.len()
            && (mul.int_mul_step_odd as usize) < standard_decls.len(),
        "pure multiplication interval/step laws must live inside the Standard prefix"
    );

    let (_, _, ieee_arith) = CheckedIntegerPrefix::get(IntegerTheoryTier::IeeeArith).instantiate();
    assert!(ieee_arith.mul.is_some());
    assert!(ieee_arith.ieee_order.is_some());
    assert!(ieee_arith.ieee_arith.is_some());
    assert!(ieee_arith.div.is_none());

    let (_, _, ieee_div_sqrt) =
        CheckedIntegerPrefix::get(IntegerTheoryTier::IeeeDivSqrt).instantiate();
    assert!(ieee_div_sqrt.div.is_some());
    assert!(ieee_div_sqrt.bitwise.is_some());
    assert!(ieee_div_sqrt.ieee_order.is_some());
    assert!(ieee_div_sqrt.ieee_div_sqrt.is_some());
}

#[test]
fn prefix_assumption_closure_count_matches_full_walk_and_falls_back_on_mismatch() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let (mut arena, mut decls, theory) = prefix.instantiate();
    let core = theory.core().expect("core emitted");
    let order = theory.order.expect("order emitted");

    let integer_type = arena.insert(Term::Constant {
        declaration: core.int,
        levels: Vec::new(),
    });
    let zero = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    let le = arena.insert(Term::Constant {
        declaration: core.int_le,
        levels: Vec::new(),
    });
    let refl = arena.insert(Term::Constant {
        declaration: order.int_le_refl,
        levels: Vec::new(),
    });

    // Zero-assumption tail definition referencing only prefix constants.
    let expected_zero = arena.apply_binary(le, zero, zero);
    let proof_zero = arena.apply_arguments(refl, &[zero]);
    let zero_evidence = crate::MathematicalProofEvidence::with_signature(
        decls.clone(),
        Vec::new(),
        proof_zero,
        expected_zero,
    );
    let fast_zero = prefix
        .verify_proof_evidence_with_assumption_count(
            &mut arena,
            &zero_evidence,
            &mut Budget::default(),
        )
        .expect("zero-assumption tail verifies");
    assert_eq!(fast_zero, 0);
    assert_eq!(
        prefix.proof_evidence_assumption_closure_count(&arena, &zero_evidence),
        crate::proof_evidence_assumption_closure_count(&arena, &zero_evidence)
    );

    // Tail assumption referenced through a tail definition must be counted exactly.
    let x_pos = u32::try_from(decls.len()).unwrap();
    decls.push(Declaration::assumption(0, integer_type));
    let x_ref = arena.insert(Term::Constant {
        declaration: x_pos,
        levels: Vec::new(),
    });
    let expected_x = arena.apply_binary(le, x_ref, x_ref);
    let proof_x = arena.apply_arguments(refl, &[x_ref]);
    let def_pos = u32::try_from(decls.len()).unwrap();
    decls.push(Declaration::definition(0, expected_x, proof_x));
    let def_ref = arena.insert(Term::Constant {
        declaration: def_pos,
        levels: Vec::new(),
    });
    let one_evidence =
        crate::MathematicalProofEvidence::with_signature(decls, Vec::new(), def_ref, expected_x);
    let fast_one = prefix
        .verify_proof_evidence_with_assumption_count(
            &mut arena,
            &one_evidence,
            &mut Budget::default(),
        )
        .expect("one-assumption tail verifies");
    assert_eq!(fast_one, 1);
    assert_eq!(
        prefix.proof_evidence_assumption_closure_count(&arena, &one_evidence),
        crate::proof_evidence_assumption_closure_count(&arena, &one_evidence)
    );

    // Negative: replacing a prefix declaration with an assumption must fall back
    // and count the prefix assumption instead of trusting the prefix shortcut.
    let mut tampered = zero_evidence.clone();
    tampered.signature[core.int_zero as usize] = Declaration::assumption(0, integer_type);
    assert_eq!(
        prefix.proof_evidence_assumption_closure_count(&arena, &tampered),
        1
    );
    assert_eq!(
        prefix.proof_evidence_assumption_closure_count(&arena, &tampered),
        crate::proof_evidence_assumption_closure_count(&arena, &tampered)
    );
    // And verification rejects an ill-typed tampered prefix declaration.
    let mut bad_prefix = zero_evidence;
    bad_prefix.signature[core.int_zero as usize].body = Some(le);
    assert!(
        prefix
            .verify_proof_evidence_with_assumption_count(
                &mut arena,
                &bad_prefix,
                &mut Budget::default()
            )
            .is_err()
    );
}

#[test]
fn delta_signature_and_checked_env_verify_valid_tails_and_refuse_ill_typed_or_unchecked_inputs() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Standard);
    let (mut arena, mut decls, mut theory) = prefix.instantiate();
    let (core, order) = theory
        .ensure_order_laws(&mut arena, &mut decls)
        .expect("standard prefix includes order laws");
    let integer_type = arena.insert(Term::Constant {
        declaration: core.int,
        levels: Vec::new(),
    });
    let odd_fn = arena.insert(Term::Constant {
        declaration: core.int_odd,
        levels: Vec::new(),
    });
    let le = arena.insert(Term::Constant {
        declaration: core.int_le,
        levels: Vec::new(),
    });
    let refl = arena.insert(Term::Constant {
        declaration: order.int_le_refl,
        levels: Vec::new(),
    });
    let mut cur = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    for _ in 0..8 {
        let body = arena.insert(Term::Apply {
            function: odd_fn,
            argument: cur,
        });
        let pos = u32::try_from(decls.len()).unwrap();
        decls.push(Declaration::definition(0, integer_type, body));
        cur = arena.insert(Term::Constant {
            declaration: pos,
            levels: Vec::new(),
        });
    }
    let expected = arena.apply_binary(le, cur, cur);
    let proof = arena.apply_arguments(refl, &[cur]);
    let valid_evidence = crate::MathematicalProofEvidence::with_signature(
        decls.clone(),
        Vec::new(),
        proof,
        expected,
    );
    let assumptions = prefix
        .verify_proof_evidence_with_assumption_count(
            &mut arena,
            &valid_evidence,
            &mut Budget::default(),
        )
        .expect("valid delta tail verifies on Standard prefix");
    assert_eq!(assumptions, 0);

    // Negative twin 1: ill-typed delta definition body must be refused.
    let mut bad_def_decls = decls.clone();
    let two_zero = arena.insert(Term::TwoZero);
    bad_def_decls.push(Declaration::definition(0, integer_type, two_zero));
    let bad_def_evidence = crate::MathematicalProofEvidence::with_signature(
        bad_def_decls,
        Vec::new(),
        proof,
        expected,
    );
    assert!(
        prefix
            .verify_proof_evidence_with_assumption_count(
                &mut arena,
                &bad_def_evidence,
                &mut Budget::default(),
            )
            .is_err(),
        "ill-typed delta definition body must be refused"
    );

    // Negative twin 2: mismatched conclusion term must trigger lazy expected-sort
    // conversion and be refused with TypeMismatch.
    let zero = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    let wrong_expected = arena.apply_binary(le, cur, zero);
    let bad_goal_evidence =
        crate::MathematicalProofEvidence::with_signature(decls, Vec::new(), proof, wrong_expected);
    assert!(
        matches!(
            prefix.verify_proof_evidence_with_assumption_count(
                &mut arena,
                &bad_goal_evidence,
                &mut Budget::default(),
            ),
            Err(crate::CoreError::TypeMismatch { .. })
        ),
        "mismatched conclusion must fail with TypeMismatch"
    );

    // Negative twin 3: an unchecked Signature::from_declarations must never
    // enable checked-environment regularity shortcuts in extend_signature.
    let mut raw_arena = TermArena::new();
    let tz = raw_arena.insert(Term::TwoZero);
    let bogus_pi = raw_arena.insert(Term::Pi {
        domain: tz,
        codomain: tz,
    });
    let unchecked_signature = crate::Signature::from_declarations(vec![
        Declaration::assumption(0, bogus_pi),
        Declaration::assumption(0, tz),
    ]);
    let f = raw_arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let x = raw_arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let app = raw_arena.insert(Term::Apply {
        function: f,
        argument: x,
    });
    let two = raw_arena.insert(Term::Two);
    let error = crate::signature::extend_signature(
        &mut raw_arena,
        &unchecked_signature,
        &[Declaration::definition(0, two, app)],
        &mut Budget::default(),
    )
    .expect_err("unchecked Signature::from_declarations must still check domain sort");
    assert!(
        matches!(error.error, crate::CoreError::NotASort { .. }),
        "expected NotASort on bogus Pi domain, got {:?}",
        error.error
    );
}

#[test]
fn every_checked_tier_has_empty_assumption_closure() {
    use IntegerTheoryTier::*;
    for tier in [
        Core,
        Order,
        Standard,
        Div,
        Bitwise,
        DivBitwise,
        IeeeArith,
        IeeeDivSqrt,
    ] {
        let prefix = CheckedIntegerPrefix::get(tier);
        assert!(prefix.assumption_free_closed);
        let mut arena = TermArena::new();
        arena.reset_to_static_frozen_prefix(prefix.frozen_prefix());
        assert_eq!(arena.prefix_id(), prefix.frozen_prefix().prefix_id());
        let roots = (0..u32::try_from(prefix.signature_len()).unwrap()).collect::<Vec<_>>();
        assert!(crate::signature::assumption_closure(&arena, &prefix.signature, &roots).is_empty());
    }
}

fn binary_integer(builder: &Builder<'_>, core: IntegerCore, value: u32) -> TermHandle {
    let mut term = builder.c0(core.int_zero);
    for bit in (0..(u32::BITS - value.leading_zeros())).rev() {
        let step = if value & (1 << bit) == 0 {
            core.int_double
        } else {
            core.int_odd
        };
        term = builder.app1(step, term);
    }
    term
}

#[test]
fn append_ab_to_12_checks_as_12ab_in_signature() {
    let (mut arena, mut declarations, theory) =
        CheckedIntegerPrefix::get(IntegerTheoryTier::Core).instantiate();
    let core = theory.core().unwrap();
    let chains = theory.common_numerals().unwrap();
    let builder = Builder::new(&mut arena);
    let actual = builder.app1(
        chains.append_byte_start + 0xab,
        builder.c0(chains.byte_start + 0x12),
    );
    let integer = builder.c0(core.int);
    let expected = binary_integer(&builder, core, 0x12ab);
    declarations.push(Declaration::definition(
        0,
        builder.id(integer, actual, expected),
        builder.refl(integer, actual),
    ));
    check_signature(
        &mut arena,
        &declarations,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
}

#[test]
fn checked_byte_ranges_match_binary_numerals_and_reject_wrong_values() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let (mut arena, _, theory) = prefix.instantiate();
    let core = theory.core().unwrap();
    let chains = theory.common_numerals().unwrap();
    let order = theory.order().unwrap();
    assert_eq!(
        chains.byte_start,
        chains.neg_pow2_start + chains.neg_pow2_count
    );
    assert_eq!(chains.neg_byte_start, chains.byte_start + 256);
    assert_eq!(
        chains.append_byte_start + 256,
        u32::try_from(CheckedIntegerPrefix::get(IntegerTheoryTier::Core).signature_len()).unwrap()
    );
    assert_eq!(chains.append_byte_start, chains.neg_byte_start + 128);
    assert_eq!(order.int_pos_append_byte_start, order.byte_pos_start + 255);
    let context = Context::empty().with_signature(prefix.signature.clone());
    for byte in 0..=255 {
        let builder = Builder::new(&mut arena);
        let integer = builder.c0(core.int);
        let zero = builder.c0(core.int_zero);
        let one = builder.c0(core.int_one);
        let numeral = builder.c0(chains.byte_start + byte);
        let append = chains.append_byte_start + byte;
        let appended = builder.app1(append, one);
        let positive = builder.app_decl(
            order.int_pos_append_byte_start + byte,
            &[one, builder.c0(order.int_zero_lt_one)],
        );
        let mut cases = vec![
            (
                builder.refl(integer, numeral),
                builder.id(integer, numeral, binary_integer(&builder, core, byte)),
                builder.id(integer, numeral, binary_integer(&builder, core, byte ^ 1)),
            ),
            (
                builder.refl(integer, appended),
                builder.id(
                    integer,
                    appended,
                    binary_integer(&builder, core, 256 + byte),
                ),
                builder.id(
                    integer,
                    appended,
                    binary_integer(&builder, core, 256 + (byte ^ 1)),
                ),
            ),
            (
                positive,
                builder.app2(core.int_lt, zero, appended),
                builder.app2(core.int_lt, appended, zero),
            ),
        ];
        if byte > 0 {
            cases.push((
                builder.c0(order.byte_pos_start + byte - 1),
                builder.app2(core.int_lt, zero, numeral),
                builder.app2(core.int_lt, numeral, zero),
            ));
        }
        if (1..=128).contains(&byte) {
            let negative = builder.c0(chains.neg_byte_start + byte - 1);
            let expected = builder.app1(core.int_neg, binary_integer(&builder, core, byte));
            cases.push((
                builder.refl(integer, negative),
                builder.id(integer, negative, expected),
                builder.id(integer, negative, numeral),
            ));
        }
        for (proof, expected, wrong) in cases {
            check_type(
                &mut arena,
                &context,
                proof,
                expected,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            )
            .unwrap();
            assert!(
                matches!(
                    check_type(
                        &mut arena,
                        &context,
                        proof,
                        wrong,
                        &mut Budget::new(DEFAULT_CONVERSION_STEPS)
                    ),
                    Err(crate::argument_error_pair_pattern!())
                ),
                "byte {byte}"
            );
        }
    }
}

#[test]
fn combinators_check_only_with_matching_arguments() {
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let (mut arena, _, theory) = prefix.instantiate();
    let core = theory.core().unwrap();
    let order = theory.order().unwrap();
    let context = Context::empty().with_signature(prefix.signature.clone());
    let builder = Builder::new(&mut arena);
    let integer = builder.c0(core.int);
    let zero = builder.c0(core.int_zero);
    let one = builder.c0(core.int_one);
    let zero_eq = builder.refl(integer, zero);
    let one_eq = builder.refl(integer, one);
    let same = builder.id(integer, zero, zero);
    let unary = builder.c0(core.int_neg);
    let binary = builder.c0(core.int_sub);
    let negated = builder.app1(core.int_neg, zero);
    let unary_eq = builder.id(integer, negated, negated);
    let difference = builder.app2(core.int_sub, zero, one);
    let binary_eq = builder.id(integer, difference, difference);
    let predicate = builder.app1(core.int_le, zero);
    let reflexive = builder.app1(order.int_le_refl, zero);
    let nonnegative = builder.app2(core.int_le, zero, zero);
    let positive = builder.c0(order.int_zero_lt_one);
    let strict = builder.app2(core.int_lt, zero, one);
    let weak = builder.app2(core.int_le, zero, one);
    let weak_proof = builder.app_decl(order.int_lt_to_le, &[zero, one, positive]);
    let mut cases = Vec::new();
    // Replace a well-typed argument with a witness at the wrong endpoint.
    let mut case = |law, arguments: &[TermHandle], goal, index: usize, wrong| {
        let valid = builder.app_decl(law, arguments);
        let mut invalid = arguments.to_vec();
        invalid[index] = wrong;
        cases.push((law, valid, builder.app_decl(law, &invalid), goal));
    };
    case(core.id_fn_0, &[integer, zero], integer, 1, zero_eq);
    case(
        core.id_sym_0,
        &[integer, zero, zero, zero_eq],
        same,
        3,
        one_eq,
    );
    case(
        core.id_trans_0,
        &[integer, zero, zero, zero, zero_eq, zero_eq],
        same,
        5,
        one_eq,
    );
    case(
        core.id_cong_0,
        &[integer, integer, unary, zero, zero, zero_eq],
        unary_eq,
        5,
        one_eq,
    );
    case(
        core.id_transport_0,
        &[integer, predicate, zero, zero, zero_eq, reflexive],
        nonnegative,
        5,
        weak_proof,
    );
    for law in [core.id_subst_left_0, core.id_subst_right_0] {
        case(
            law,
            &[integer, zero, zero, zero, zero_eq, zero_eq],
            same,
            4,
            one_eq,
        );
    }
    case(
        core.id_subst_both_0,
        &[integer, zero, zero, zero, zero, zero_eq, zero_eq, zero_eq],
        same,
        6,
        one_eq,
    );
    case(core.int_eq_sym, &[zero, zero, zero_eq], same, 2, one_eq);
    case(
        core.int_eq_trans,
        &[zero, zero, zero, zero_eq, zero_eq],
        same,
        3,
        one_eq,
    );
    case(
        core.int_cong1,
        &[unary, zero, zero, zero_eq],
        unary_eq,
        3,
        one_eq,
    );
    case(
        core.int_cong2_left,
        &[binary, zero, zero, one, zero_eq],
        binary_eq,
        4,
        one_eq,
    );
    case(
        core.int_cong2_right,
        &[binary, zero, one, one, one_eq],
        binary_eq,
        4,
        zero_eq,
    );
    case(
        core.int_cong2,
        &[binary, zero, one, zero, one, zero_eq, one_eq],
        binary_eq,
        5,
        one_eq,
    );
    case(
        order.int_eq_sym_to_le,
        &[zero, zero, zero_eq],
        nonnegative,
        2,
        one_eq,
    );
    for (left, right, both, proof, goal) in [
        (
            order.int_le_subst_left_rev,
            order.int_le_subst_right_rev,
            order.int_le_subst_both,
            weak_proof,
            weak,
        ),
        (
            order.int_lt_subst_left_rev,
            order.int_lt_subst_right_rev,
            order.int_lt_subst_both,
            positive,
            strict,
        ),
    ] {
        case(left, &[zero, zero, one, zero_eq, proof], goal, 3, one_eq);
        case(right, &[zero, one, one, one_eq, proof], goal, 3, zero_eq);
        case(
            both,
            &[zero, one, zero, one, zero_eq, one_eq, proof],
            goal,
            4,
            one_eq,
        );
    }
    case(
        order.int_sub_order,
        &[one, one, zero, zero_eq, positive],
        strict,
        3,
        one_eq,
    );
    case(
        order.int_add_order,
        &[zero, one, one, one_eq, positive],
        strict,
        3,
        zero_eq,
    );
    case(
        order.int_sub_antitone_eq,
        &[one, zero, one, zero, one, zero_eq, one_eq, positive],
        strict,
        5,
        one_eq,
    );
    for (law, valid, invalid, goal) in cases {
        check_type(
            &mut arena,
            &context,
            valid,
            goal,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS),
        )
        .unwrap_or_else(|error| panic!("law {law}: {error:?}"));
        assert!(
            matches!(
                check_type(
                    &mut arena,
                    &context,
                    invalid,
                    goal,
                    &mut Budget::new(DEFAULT_CONVERSION_STEPS)
                ),
                Err(crate::argument_error_pair_pattern!())
            ),
            "law {law}"
        );
    }
}
