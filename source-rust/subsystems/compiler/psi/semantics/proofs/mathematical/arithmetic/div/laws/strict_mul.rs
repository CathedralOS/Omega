// Emits strict quotient interval bounds and exact-multiple zero-remainder laws
// (`int_rem_mul_zero_{pos,neg}`), assembling the complete `IntegerDivLaws` bundle.

use super::bounds::DivBoundLaws;
use super::core_rem::DivCoreRemLaws;
use super::*;

pub(super) fn emit_strict_mul_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    div_ops: IntegerDivOps,
    cr: &DivCoreRemLaws,
    bd: &DivBoundLaws,
) -> Option<IntegerDivLaws> {
    let DivCoreRemLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        nat_add_comm,
        nat_div_rem_spec,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        nat_rem_le_dividend,
        int_rem_le_upper,
        int_rem_ge_lower,
        nat_div_le_dividend,
        int_quot_le_dividend,
        int_quot_lt_dividend,
    } = *cr;
    let DivBoundLaws {
        int_div_bound_nonneg,
        int_div_bound_nonpos,
        nat_rem_lt,
        int_rem_lt_pos,
        int_rem_gt_neg_pos,
        int_rem_neg_divisor,
        int_quot_bound_pos_upper,
        int_quot_bound_pos_lower,
        int_quot_bound_neg_upper,
        int_quot_bound_neg_lower,
    } = *bd;
    // Helper: given `q_le_k : int_le (int_quot (k * b) b) k` and `k_le_q : int_le k (int_quot (k * b) b)`,
    // derive `Id Int (int_rem (k * b) b) int_zero`.
    let rem_mul_zero_from_bounds = |builder: &Builder<'_>,
                                    witness_nat: TermHandle,
                                    bb: TermHandle,
                                    q_le_k: TermHandle,
                                    k_le_q: TermHandle|
     -> TermHandle {
        let int_type = builder.c0(core.int);
        let kb = builder.app2(core.int_mul, witness_nat, bb);
        let quotient = builder.app2(div_ops.int_quot, kb, bb);
        let remainder_term = builder.app2(div_ops.int_rem, kb, bb);
        let qb = builder.app2(core.int_mul, quotient, bb);
        let q_eq_k = builder.apps(
            builder.c0(order_laws.int_le_antisym),
            &[quotient, witness_nat, q_le_k, k_le_q],
        );
        let mul_b = builder.lam("_x", int_type, |builder| {
            builder.app2(core.int_mul, builder.var("_x"), builder.shift(bb, 0, 1))
        });
        let qb_eq_kb = builder.cong(int_type, int_type, mul_b, quotient, witness_nat, q_eq_k);
        let add_r = builder.lam("_x", int_type, |builder| {
            builder.app2(
                core.int_add,
                builder.var("_x"),
                builder.shift(remainder_term, 0, 1),
            )
        });
        let kb_plus_r_eq_qb_plus_r = builder.cong(
            int_type,
            int_type,
            add_r,
            kb,
            qb,
            builder.sym(int_type, qb, kb, qb_eq_kb),
        );
        let kb_plus_r_eq_kb = builder.trans(
            int_type,
            builder.app2(core.int_add, kb, remainder_term),
            builder.app2(core.int_add, qb, remainder_term),
            kb,
            kb_plus_r_eq_qb_plus_r,
            builder.app2(int_quot_rem_eq, kb, bb),
        );
        let r_plus_kb_eq_kb = builder.trans(
            int_type,
            builder.app2(core.int_add, remainder_term, kb),
            builder.app2(core.int_add, kb, remainder_term),
            kb,
            builder.app2(order_laws.int_add_comm, remainder_term, kb),
            kb_plus_r_eq_kb,
        );
        let r_eq_sub = builder.apps(
            builder.c0(order_laws.int_add_right_inv),
            &[remainder_term, kb, kb, r_plus_kb_eq_kb],
        );
        builder.trans(
            int_type,
            remainder_term,
            builder.app2(core.int_sub, kb, kb),
            builder.c0(core.int_zero),
            r_eq_sub,
            builder.app1(order_laws.int_sub_self_zero, kb),
        )
    };

    // 23. int_rem_mul_zero_pos : Π(k b : Int). int_le int_one b -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_pos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("k", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let step_nat = builder.var("k");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_le, builder.c0(core.int_one), bb),
                        builder.id(
                            int_type,
                            builder.app2(
                                div_ops.int_rem,
                                builder.app2(core.int_mul, step_nat, bb),
                                bb,
                            ),
                            builder.c0(core.int_zero),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("k", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let bb = builder.var("b");
                    builder.lam(
                        "hb",
                        builder.app2(core.int_le, builder.c0(core.int_one), bb),
                        |builder| {
                            let step_nat = builder.var("k");
                            let bb = builder.var("b");
                            let hb = builder.var("hb");
                            let kb = builder.app2(core.int_mul, step_nat, bb);
                            let refl_kb = builder.app1(order_laws.int_le_refl, kb);
                            let q_le_k = builder.apps(
                                builder.c0(int_quot_bound_pos_upper),
                                &[bb, kb, step_nat, hb, refl_kb],
                            );
                            let k_le_q = builder.apps(
                                builder.c0(int_quot_bound_pos_lower),
                                &[bb, kb, step_nat, hb, refl_kb],
                            );
                            rem_mul_zero_from_bounds(builder, step_nat, bb, q_le_k, k_le_q)
                        },
                    )
                })
            })
        },
    )?;

    // 24. int_rem_mul_zero_neg : Π(k b : Int). int_le b int_neg_one -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_neg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("k", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let step_nat = builder.var("k");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                        builder.id(
                            int_type,
                            builder.app2(
                                div_ops.int_rem,
                                builder.app2(core.int_mul, step_nat, bb),
                                bb,
                            ),
                            builder.c0(core.int_zero),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("k", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let bb = builder.var("b");
                    builder.lam(
                        "hb",
                        builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                        |builder| {
                            let step_nat = builder.var("k");
                            let bb = builder.var("b");
                            let hb = builder.var("hb");
                            let kb = builder.app2(core.int_mul, step_nat, bb);
                            let refl_kb = builder.app1(order_laws.int_le_refl, kb);
                            let q_le_k = builder.apps(
                                builder.c0(int_quot_bound_neg_upper),
                                &[bb, kb, step_nat, hb, refl_kb],
                            );
                            let k_le_q = builder.apps(
                                builder.c0(int_quot_bound_neg_lower),
                                &[bb, kb, step_nat, hb, refl_kb],
                            );
                            rem_mul_zero_from_bounds(builder, step_nat, bb, q_le_k, k_le_q)
                        },
                    )
                })
            })
        },
    )?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one =
        |builder: &Builder<'_>, left_term: TermHandle, right_term: TermHandle, h_lt: TermHandle| {
            let int_type = builder.c0(core.int);
            let one = builder.c0(core.int_one);
            let neg_one = builder.app1(core.int_neg, one);
            let x1 = builder.app2(core.int_add, left_term, one);
            let x1_le_y = builder.apps(
                builder.c0(order_laws.int_lt_to_add_one_le),
                &[left_term, right_term, h_lt],
            );
            let added = builder.apps(
                builder.c0(order_laws.int_add_monotone),
                &[x1, right_term, neg_one, x1_le_y],
            );
            let lhs0 = builder.app2(core.int_add, x1, neg_one);
            let s1 = builder.app2(
                core.int_add,
                left_term,
                builder.app2(core.int_add, one, neg_one),
            );
            let s2 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
            let e1 = builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[left_term, one, neg_one],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                builder.lam("t", int_type, |builder| {
                    builder.app2(
                        core.int_add,
                        builder.shift(left_term, 0, 1),
                        builder.var("t"),
                    )
                }),
                builder.app2(core.int_add, one, neg_one),
                builder.c0(core.int_zero),
                builder.app1(order_laws.int_add_neg_right, one),
            );
            let e3 = builder.app1(order_laws.int_add_zero_right, left_term);
            let lhs_eq =
                builder.trans_chain(int_type, lhs0, &[(s1, e1), (s2, e2), (left_term, e3)]);
            builder.apps(
                builder.c0(order_laws.int_le_subst_left),
                &[
                    lhs0,
                    left_term,
                    builder.app2(core.int_sub, right_term, one),
                    lhs_eq,
                    added,
                ],
            )
        };

    // 23. int_quot_bound_pos_upper_strict : Π(b a c : Int). 0 <= c -> 1 <= b -> a < (c + 1) * b -> int_quot a b <= c
    let int_quot_bound_pos_upper_strict = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("b", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("c", int_type, |builder| {
                        let bb = builder.var("b");
                        let dividend = builder.var("a");
                        let cc = builder.var("c");
                        let c1 = builder.app2(core.int_add, cc, builder.c0(core.int_one));
                        builder.arrow(
                            builder.app2(core.int_le, builder.c0(core.int_zero), cc),
                            builder.arrow(
                                builder.app2(core.int_le, builder.c0(core.int_one), bb),
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        dividend,
                                        builder.app2(core.int_mul, c1, bb),
                                    ),
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(div_ops.int_quot, dividend, bb),
                                        cc,
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("b", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("c", int_type, |builder| {
                        let hc_ty =
                            builder.app2(core.int_le, builder.c0(core.int_zero), builder.var("c"));
                        builder.lam("hc", hc_ty, |builder| {
                            let hb_ty = builder.app2(
                                core.int_le,
                                builder.c0(core.int_one),
                                builder.var("b"),
                            );
                            builder.lam("hb", hb_ty, |builder| {
                                let ha_ty = builder.app2(
                                    core.int_lt,
                                    builder.var("a"),
                                    builder.app2(
                                        core.int_mul,
                                        builder.app2(
                                            core.int_add,
                                            builder.var("c"),
                                            builder.c0(core.int_one),
                                        ),
                                        builder.var("b"),
                                    ),
                                );
                                builder.lam("ha", ha_ty, |builder| {
                                    let bb = builder.var("b");
                                    let dividend = builder.var("a");
                                    let cc = builder.var("c");
                                    let quotient = builder.app2(div_ops.int_quot, dividend, bb);
                                    let target = builder.app2(core.int_le, quotient, cc);
                                    int_le_or_lt_elim(
                                        builder,
                                        core,
                                        order_laws,
                                        builder.c0(core.int_zero),
                                        dividend,
                                        target,
                                        |builder, h_0_le_a| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let target = builder.app2(core.int_le, quotient, cc);
                                            int_le_or_lt_elim(
                                                builder,
                                                core,
                                                order_laws,
                                                quotient,
                                                cc,
                                                target,
                                                |_builder, h_le| h_le,
                                                |builder, h_c_lt_q| {
                                                    let bb = builder.var("b");
                                                    let dividend = builder.var("a");
                                                    let cc = builder.var("c");
                                                    let hb = builder.var("hb");
                                                    let ha = builder.var("ha");
                                                    let h0a = builder.shift(h_0_le_a, 0, 2);
                                                    let quotient = builder.app2(
                                                        div_ops.int_quot,
                                                        dividend,
                                                        bb,
                                                    );
                                                    let c1 = builder.app2(
                                                        core.int_add,
                                                        cc,
                                                        builder.c0(core.int_one),
                                                    );
                                                    let c1_le_q = builder.apps(
                                                        builder.c0(order_laws.int_lt_to_add_one_le),
                                                        &[cc, quotient, h_c_lt_q],
                                                    );
                                                    let c1b = builder.app2(core.int_mul, c1, bb);
                                                    let qb =
                                                        builder.app2(core.int_mul, quotient, bb);
                                                    let c1b_le_qb = builder.apps(
                                                        builder.c0(mul_laws.int_mul_monotone_pos),
                                                        &[c1, quotient, bb, c1_le_q, hb],
                                                    );
                                                    let qb_le_a = builder.apps(
                                                        builder.c0(int_div_bound_nonneg),
                                                        &[dividend, bb, h0a],
                                                    );
                                                    let c1b_le_a = builder.apps(
                                                        builder.c0(order_laws.int_le_trans),
                                                        &[c1b, qb, dividend, c1b_le_qb, qb_le_a],
                                                    );
                                                    let c1b_lt_c1b = builder.apps(
                                                        builder.c0(order_laws.int_le_lt_trans),
                                                        &[c1b, dividend, c1b, c1b_le_a, ha],
                                                    );
                                                    let absurd = builder.app2(
                                                        order_laws.int_lt_irrefl,
                                                        c1b,
                                                        c1b_lt_c1b,
                                                    );
                                                    builder.empty_elim(
                                                        builder.app2(core.int_le, quotient, cc),
                                                        absurd,
                                                    )
                                                },
                                            )
                                        },
                                        |builder, h_a_lt_0| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let hc = builder.var("hc");
                                            let hb = builder.var("hb");
                                            let zero = builder.c0(core.int_zero);
                                            let a_le_0 = builder.apps(
                                                builder.c0(order_laws.int_lt_to_le),
                                                &[dividend, zero, h_a_lt_0],
                                            );
                                            let z_eq_0b = builder.sym(
                                                int_type,
                                                builder.app2(core.int_mul, zero, bb),
                                                zero,
                                                builder.app1(mul_laws.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = builder.apps(
                                                builder.c0(order_laws.int_le_subst_right),
                                                &[
                                                    dividend,
                                                    zero,
                                                    builder.app2(core.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let q_le_0 = builder.apps(
                                                builder.c0(int_quot_bound_pos_upper),
                                                &[bb, dividend, zero, hb, a_le_0b],
                                            );
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[quotient, zero, cc, q_le_0, hc],
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24. int_quot_bound_pos_lower_strict : Π(b a c : Int). c <= 0 -> 1 <= b -> (c - 1) * b < a -> c <= int_quot a b
    let int_quot_bound_pos_lower_strict = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("b", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("c", int_type, |builder| {
                        let bb = builder.var("b");
                        let dividend = builder.var("a");
                        let cc = builder.var("c");
                        let cm1 = builder.app2(core.int_sub, cc, builder.c0(core.int_one));
                        builder.arrow(
                            builder.app2(core.int_le, cc, builder.c0(core.int_zero)),
                            builder.arrow(
                                builder.app2(core.int_le, builder.c0(core.int_one), bb),
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        builder.app2(core.int_mul, cm1, bb),
                                        dividend,
                                    ),
                                    builder.app2(
                                        core.int_le,
                                        cc,
                                        builder.app2(div_ops.int_quot, dividend, bb),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("b", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("c", int_type, |builder| {
                        let hc_ty =
                            builder.app2(core.int_le, builder.var("c"), builder.c0(core.int_zero));
                        builder.lam("hc", hc_ty, |builder| {
                            let hb_ty = builder.app2(
                                core.int_le,
                                builder.c0(core.int_one),
                                builder.var("b"),
                            );
                            builder.lam("hb", hb_ty, |builder| {
                                let ha_ty = builder.app2(
                                    core.int_lt,
                                    builder.app2(
                                        core.int_mul,
                                        builder.app2(
                                            core.int_sub,
                                            builder.var("c"),
                                            builder.c0(core.int_one),
                                        ),
                                        builder.var("b"),
                                    ),
                                    builder.var("a"),
                                );
                                builder.lam("ha", ha_ty, |builder| {
                                    let bb = builder.var("b");
                                    let dividend = builder.var("a");
                                    let cc = builder.var("c");
                                    let quotient = builder.app2(div_ops.int_quot, dividend, bb);
                                    let target = builder.app2(core.int_le, cc, quotient);
                                    int_le_or_lt_elim(
                                        builder,
                                        core,
                                        order_laws,
                                        dividend,
                                        builder.c0(core.int_zero),
                                        target,
                                        |builder, h_a_le_0| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let target = builder.app2(core.int_le, cc, quotient);
                                            int_le_or_lt_elim(
                                                builder,
                                                core,
                                                order_laws,
                                                cc,
                                                quotient,
                                                target,
                                                |_builder, h_le| h_le,
                                                |builder, h_q_lt_c| {
                                                    let bb = builder.var("b");
                                                    let dividend = builder.var("a");
                                                    let cc = builder.var("c");
                                                    let hb = builder.var("hb");
                                                    let ha = builder.var("ha");
                                                    let ha0 = builder.shift(h_a_le_0, 0, 2);
                                                    let quotient = builder.app2(
                                                        div_ops.int_quot,
                                                        dividend,
                                                        bb,
                                                    );
                                                    let cm1 = builder.app2(
                                                        core.int_sub,
                                                        cc,
                                                        builder.c0(core.int_one),
                                                    );
                                                    let q_le_cm1 = lt_to_le_sub_one(
                                                        builder, quotient, cc, h_q_lt_c,
                                                    );
                                                    let cm1b = builder.app2(core.int_mul, cm1, bb);
                                                    let qb =
                                                        builder.app2(core.int_mul, quotient, bb);
                                                    let qb_le_cm1b = builder.apps(
                                                        builder.c0(mul_laws.int_mul_monotone_pos),
                                                        &[quotient, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let a_le_qb = builder.apps(
                                                        builder.c0(int_div_bound_nonpos),
                                                        &[dividend, bb, ha0],
                                                    );
                                                    let a_le_cm1b = builder.apps(
                                                        builder.c0(order_laws.int_le_trans),
                                                        &[dividend, qb, cm1b, a_le_qb, qb_le_cm1b],
                                                    );
                                                    let cm1b_lt_cm1b = builder.apps(
                                                        builder.c0(order_laws.int_lt_le_trans),
                                                        &[cm1b, dividend, cm1b, ha, a_le_cm1b],
                                                    );
                                                    let absurd = builder.app2(
                                                        order_laws.int_lt_irrefl,
                                                        cm1b,
                                                        cm1b_lt_cm1b,
                                                    );
                                                    builder.empty_elim(
                                                        builder.app2(core.int_le, cc, quotient),
                                                        absurd,
                                                    )
                                                },
                                            )
                                        },
                                        |builder, h_0_lt_a| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let hc = builder.var("hc");
                                            let hb = builder.var("hb");
                                            let zero = builder.c0(core.int_zero);
                                            let z_le_a = builder.apps(
                                                builder.c0(order_laws.int_lt_to_le),
                                                &[zero, dividend, h_0_lt_a],
                                            );
                                            let z_eq_0b = builder.sym(
                                                int_type,
                                                builder.app2(core.int_mul, zero, bb),
                                                zero,
                                                builder.app1(mul_laws.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = builder.apps(
                                                builder.c0(order_laws.int_le_subst_left),
                                                &[
                                                    zero,
                                                    builder.app2(core.int_mul, zero, bb),
                                                    dividend,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let z_le_q = builder.apps(
                                                builder.c0(int_quot_bound_pos_lower),
                                                &[bb, dividend, zero, hb, zb_le_a],
                                            );
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[cc, zero, quotient, hc, z_le_q],
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 25. int_quot_bound_neg_upper_strict : Π(b a c : Int). 0 <= c -> b <= -1 -> (c + 1) * b < a -> int_quot a b <= c
    let int_quot_bound_neg_upper_strict = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("b", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("c", int_type, |builder| {
                        let bb = builder.var("b");
                        let dividend = builder.var("a");
                        let cc = builder.var("c");
                        let c1 = builder.app2(core.int_add, cc, builder.c0(core.int_one));
                        builder.arrow(
                            builder.app2(core.int_le, builder.c0(core.int_zero), cc),
                            builder.arrow(
                                builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        builder.app2(core.int_mul, c1, bb),
                                        dividend,
                                    ),
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(div_ops.int_quot, dividend, bb),
                                        cc,
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("b", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("c", int_type, |builder| {
                        let hc_ty =
                            builder.app2(core.int_le, builder.c0(core.int_zero), builder.var("c"));
                        builder.lam("hc", hc_ty, |builder| {
                            let hb_ty = builder.app2(
                                core.int_le,
                                builder.var("b"),
                                builder.c0(core.int_neg_one),
                            );
                            builder.lam("hb", hb_ty, |builder| {
                                let ha_ty = builder.app2(
                                    core.int_lt,
                                    builder.app2(
                                        core.int_mul,
                                        builder.app2(
                                            core.int_add,
                                            builder.var("c"),
                                            builder.c0(core.int_one),
                                        ),
                                        builder.var("b"),
                                    ),
                                    builder.var("a"),
                                );
                                builder.lam("ha", ha_ty, |builder| {
                                    let bb = builder.var("b");
                                    let dividend = builder.var("a");
                                    let cc = builder.var("c");
                                    let quotient = builder.app2(div_ops.int_quot, dividend, bb);
                                    let target = builder.app2(core.int_le, quotient, cc);
                                    int_le_or_lt_elim(
                                        builder,
                                        core,
                                        order_laws,
                                        dividend,
                                        builder.c0(core.int_zero),
                                        target,
                                        |builder, h_a_le_0| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let target = builder.app2(core.int_le, quotient, cc);
                                            int_le_or_lt_elim(
                                                builder,
                                                core,
                                                order_laws,
                                                quotient,
                                                cc,
                                                target,
                                                |_builder, h_le| h_le,
                                                |builder, h_c_lt_q| {
                                                    let bb = builder.var("b");
                                                    let dividend = builder.var("a");
                                                    let cc = builder.var("c");
                                                    let hb = builder.var("hb");
                                                    let ha = builder.var("ha");
                                                    let ha0 = builder.shift(h_a_le_0, 0, 2);
                                                    let quotient = builder.app2(
                                                        div_ops.int_quot,
                                                        dividend,
                                                        bb,
                                                    );
                                                    let c1 = builder.app2(
                                                        core.int_add,
                                                        cc,
                                                        builder.c0(core.int_one),
                                                    );
                                                    let c1_le_q = builder.apps(
                                                        builder.c0(order_laws.int_lt_to_add_one_le),
                                                        &[cc, quotient, h_c_lt_q],
                                                    );
                                                    let c1b = builder.app2(core.int_mul, c1, bb);
                                                    let qb =
                                                        builder.app2(core.int_mul, quotient, bb);
                                                    let qb_le_c1b = builder.apps(
                                                        builder.c0(mul_laws.int_mul_antitone_neg),
                                                        &[c1, quotient, bb, c1_le_q, hb],
                                                    );
                                                    let a_le_qb = builder.apps(
                                                        builder.c0(int_div_bound_nonpos),
                                                        &[dividend, bb, ha0],
                                                    );
                                                    let a_le_c1b = builder.apps(
                                                        builder.c0(order_laws.int_le_trans),
                                                        &[dividend, qb, c1b, a_le_qb, qb_le_c1b],
                                                    );
                                                    let c1b_lt_c1b = builder.apps(
                                                        builder.c0(order_laws.int_lt_le_trans),
                                                        &[c1b, dividend, c1b, ha, a_le_c1b],
                                                    );
                                                    let absurd = builder.app2(
                                                        order_laws.int_lt_irrefl,
                                                        c1b,
                                                        c1b_lt_c1b,
                                                    );
                                                    builder.empty_elim(
                                                        builder.app2(core.int_le, quotient, cc),
                                                        absurd,
                                                    )
                                                },
                                            )
                                        },
                                        |builder, h_0_lt_a| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let hc = builder.var("hc");
                                            let hb = builder.var("hb");
                                            let zero = builder.c0(core.int_zero);
                                            let z_le_a = builder.apps(
                                                builder.c0(order_laws.int_lt_to_le),
                                                &[zero, dividend, h_0_lt_a],
                                            );
                                            let z_eq_0b = builder.sym(
                                                int_type,
                                                builder.app2(core.int_mul, zero, bb),
                                                zero,
                                                builder.app1(mul_laws.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = builder.apps(
                                                builder.c0(order_laws.int_le_subst_left),
                                                &[
                                                    zero,
                                                    builder.app2(core.int_mul, zero, bb),
                                                    dividend,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let q_le_0 = builder.apps(
                                                builder.c0(int_quot_bound_neg_upper),
                                                &[bb, dividend, zero, hb, zb_le_a],
                                            );
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[quotient, zero, cc, q_le_0, hc],
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 26. int_quot_bound_neg_lower_strict : Π(b a c : Int). c <= 0 -> b <= -1 -> a < (c - 1) * b -> c <= int_quot a b
    let int_quot_bound_neg_lower_strict = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("b", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("c", int_type, |builder| {
                        let bb = builder.var("b");
                        let dividend = builder.var("a");
                        let cc = builder.var("c");
                        let cm1 = builder.app2(core.int_sub, cc, builder.c0(core.int_one));
                        builder.arrow(
                            builder.app2(core.int_le, cc, builder.c0(core.int_zero)),
                            builder.arrow(
                                builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        dividend,
                                        builder.app2(core.int_mul, cm1, bb),
                                    ),
                                    builder.app2(
                                        core.int_le,
                                        cc,
                                        builder.app2(div_ops.int_quot, dividend, bb),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("b", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("c", int_type, |builder| {
                        let hc_ty =
                            builder.app2(core.int_le, builder.var("c"), builder.c0(core.int_zero));
                        builder.lam("hc", hc_ty, |builder| {
                            let hb_ty = builder.app2(
                                core.int_le,
                                builder.var("b"),
                                builder.c0(core.int_neg_one),
                            );
                            builder.lam("hb", hb_ty, |builder| {
                                let ha_ty = builder.app2(
                                    core.int_lt,
                                    builder.var("a"),
                                    builder.app2(
                                        core.int_mul,
                                        builder.app2(
                                            core.int_sub,
                                            builder.var("c"),
                                            builder.c0(core.int_one),
                                        ),
                                        builder.var("b"),
                                    ),
                                );
                                builder.lam("ha", ha_ty, |builder| {
                                    let bb = builder.var("b");
                                    let dividend = builder.var("a");
                                    let cc = builder.var("c");
                                    let quotient = builder.app2(div_ops.int_quot, dividend, bb);
                                    let target = builder.app2(core.int_le, cc, quotient);
                                    int_le_or_lt_elim(
                                        builder,
                                        core,
                                        order_laws,
                                        builder.c0(core.int_zero),
                                        dividend,
                                        target,
                                        |builder, h_0_le_a| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let target = builder.app2(core.int_le, cc, quotient);
                                            int_le_or_lt_elim(
                                                builder,
                                                core,
                                                order_laws,
                                                cc,
                                                quotient,
                                                target,
                                                |_builder, h_le| h_le,
                                                |builder, h_q_lt_c| {
                                                    let bb = builder.var("b");
                                                    let dividend = builder.var("a");
                                                    let cc = builder.var("c");
                                                    let hb = builder.var("hb");
                                                    let ha = builder.var("ha");
                                                    let h0a = builder.shift(h_0_le_a, 0, 2);
                                                    let quotient = builder.app2(
                                                        div_ops.int_quot,
                                                        dividend,
                                                        bb,
                                                    );
                                                    let cm1 = builder.app2(
                                                        core.int_sub,
                                                        cc,
                                                        builder.c0(core.int_one),
                                                    );
                                                    let q_le_cm1 = lt_to_le_sub_one(
                                                        builder, quotient, cc, h_q_lt_c,
                                                    );
                                                    let cm1b = builder.app2(core.int_mul, cm1, bb);
                                                    let qb =
                                                        builder.app2(core.int_mul, quotient, bb);
                                                    let cm1b_le_qb = builder.apps(
                                                        builder.c0(mul_laws.int_mul_antitone_neg),
                                                        &[quotient, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let qb_le_a = builder.apps(
                                                        builder.c0(int_div_bound_nonneg),
                                                        &[dividend, bb, h0a],
                                                    );
                                                    let cm1b_le_a = builder.apps(
                                                        builder.c0(order_laws.int_le_trans),
                                                        &[cm1b, qb, dividend, cm1b_le_qb, qb_le_a],
                                                    );
                                                    let cm1b_lt_cm1b = builder.apps(
                                                        builder.c0(order_laws.int_le_lt_trans),
                                                        &[cm1b, dividend, cm1b, cm1b_le_a, ha],
                                                    );
                                                    let absurd = builder.app2(
                                                        order_laws.int_lt_irrefl,
                                                        cm1b,
                                                        cm1b_lt_cm1b,
                                                    );
                                                    builder.empty_elim(
                                                        builder.app2(core.int_le, cc, quotient),
                                                        absurd,
                                                    )
                                                },
                                            )
                                        },
                                        |builder, h_a_lt_0| {
                                            let bb = builder.var("b");
                                            let dividend = builder.var("a");
                                            let cc = builder.var("c");
                                            let hc = builder.var("hc");
                                            let hb = builder.var("hb");
                                            let zero = builder.c0(core.int_zero);
                                            let a_le_0 = builder.apps(
                                                builder.c0(order_laws.int_lt_to_le),
                                                &[dividend, zero, h_a_lt_0],
                                            );
                                            let z_eq_0b = builder.sym(
                                                int_type,
                                                builder.app2(core.int_mul, zero, bb),
                                                zero,
                                                builder.app1(mul_laws.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = builder.apps(
                                                builder.c0(order_laws.int_le_subst_right),
                                                &[
                                                    dividend,
                                                    zero,
                                                    builder.app2(core.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let quotient =
                                                builder.app2(div_ops.int_quot, dividend, bb);
                                            let z_le_q = builder.apps(
                                                builder.c0(int_quot_bound_neg_lower),
                                                &[bb, dividend, zero, hb, a_le_0b],
                                            );
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[cc, zero, quotient, hc, z_le_q],
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerDivLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        nat_add_comm,
        nat_div_rem_spec,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        nat_rem_le_dividend,
        int_rem_le_upper,
        int_rem_ge_lower,
        nat_div_le_dividend,
        int_quot_le_dividend,
        int_quot_lt_dividend,
        int_div_bound_nonneg,
        int_div_bound_nonpos,
        nat_rem_lt,
        int_rem_lt_pos,
        int_rem_gt_neg_pos,
        int_rem_neg_divisor,
        int_quot_bound_pos_upper,
        int_quot_bound_pos_lower,
        int_quot_bound_neg_upper,
        int_quot_bound_neg_lower,
        int_quot_bound_pos_upper_strict,
        int_quot_bound_pos_lower_strict,
        int_quot_bound_neg_upper_strict,
        int_quot_bound_neg_lower_strict,
        int_rem_mul_zero_pos,
        int_rem_mul_zero_neg,
    })
}
