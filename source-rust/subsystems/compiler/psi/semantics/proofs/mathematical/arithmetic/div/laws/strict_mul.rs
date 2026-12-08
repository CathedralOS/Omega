use super::bounds::DivBoundLaws;
use super::core_rem::DivCoreRemLaws;
use super::*;

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_strict_mul_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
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
    let rem_mul_zero_from_bounds = |b: &Builder<'_>,
                                    k: TermHandle,
                                    bb: TermHandle,
                                    q_le_k: TermHandle,
                                    k_le_q: TermHandle|
     -> TermHandle {
        let i = b.c0(c.int);
        let kb = b.app2(c.int_mul, k, bb);
        let q = b.app2(d.int_quot, kb, bb);
        let r = b.app2(d.int_rem, kb, bb);
        let qb = b.app2(c.int_mul, q, bb);
        let q_eq_k = b.apps(b.c0(o.int_le_antisym), &[q, k, q_le_k, k_le_q]);
        let mul_b = b.lam("_x", i, |b| {
            b.app2(c.int_mul, b.var("_x"), b.shift(bb, 0, 1))
        });
        let qb_eq_kb = b.cong(i, i, mul_b, q, k, q_eq_k);
        let add_r = b.lam("_x", i, |b| {
            b.app2(c.int_add, b.var("_x"), b.shift(r, 0, 1))
        });
        let kb_plus_r_eq_qb_plus_r = b.cong(i, i, add_r, kb, qb, b.sym(i, qb, kb, qb_eq_kb));
        let kb_plus_r_eq_kb = b.trans(
            i,
            b.app2(c.int_add, kb, r),
            b.app2(c.int_add, qb, r),
            kb,
            kb_plus_r_eq_qb_plus_r,
            b.app2(int_quot_rem_eq, kb, bb),
        );
        let r_plus_kb_eq_kb = b.trans(
            i,
            b.app2(c.int_add, r, kb),
            b.app2(c.int_add, kb, r),
            kb,
            b.app2(o.int_add_comm, r, kb),
            kb_plus_r_eq_kb,
        );
        let r_eq_sub = b.apps(b.c0(o.int_add_right_inv), &[r, kb, kb, r_plus_kb_eq_kb]);
        b.trans(
            i,
            r,
            b.app2(c.int_sub, kb, kb),
            b.c0(c.int_zero),
            r_eq_sub,
            b.app1(o.int_sub_self_zero, kb),
        )
    };

    // 23. int_rem_mul_zero_pos : Π(k b : Int). int_le int_one b -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("b", i, |b| {
                    let k = b.var("k");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, b.c0(c.int_one), bb),
                        b.id(
                            i,
                            b.app2(d.int_rem, b.app2(c.int_mul, k, bb), bb),
                            b.c0(c.int_zero),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("b", i, |b| {
                    let bb = b.var("b");
                    b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                        let k = b.var("k");
                        let bb = b.var("b");
                        let hb = b.var("hb");
                        let kb = b.app2(c.int_mul, k, bb);
                        let refl_kb = b.app1(o.int_le_refl, kb);
                        let q_le_k =
                            b.apps(b.c0(int_quot_bound_pos_upper), &[bb, kb, k, hb, refl_kb]);
                        let k_le_q =
                            b.apps(b.c0(int_quot_bound_pos_lower), &[bb, kb, k, hb, refl_kb]);
                        rem_mul_zero_from_bounds(b, k, bb, q_le_k, k_le_q)
                    })
                })
            })
        },
    )?;

    // 24. int_rem_mul_zero_neg : Π(k b : Int). int_le b int_neg_one -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("b", i, |b| {
                    let k = b.var("k");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                        b.id(
                            i,
                            b.app2(d.int_rem, b.app2(c.int_mul, k, bb), bb),
                            b.c0(c.int_zero),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("b", i, |b| {
                    let bb = b.var("b");
                    b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                        let k = b.var("k");
                        let bb = b.var("b");
                        let hb = b.var("hb");
                        let kb = b.app2(c.int_mul, k, bb);
                        let refl_kb = b.app1(o.int_le_refl, kb);
                        let q_le_k =
                            b.apps(b.c0(int_quot_bound_neg_upper), &[bb, kb, k, hb, refl_kb]);
                        let k_le_q =
                            b.apps(b.c0(int_quot_bound_neg_lower), &[bb, kb, k, hb, refl_kb]);
                        rem_mul_zero_from_bounds(b, k, bb, q_le_k, k_le_q)
                    })
                })
            })
        },
    )?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one = |b: &Builder<'_>, x: TermHandle, y: TermHandle, h_lt: TermHandle| {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let neg_one = b.app1(c.int_neg, one);
        let x1 = b.app2(c.int_add, x, one);
        let x1_le_y = b.apps(b.c0(o.int_lt_to_add_one_le), &[x, y, h_lt]);
        let added = b.apps(b.c0(o.int_add_monotone), &[x1, y, neg_one, x1_le_y]);
        let lhs0 = b.app2(c.int_add, x1, neg_one);
        let s1 = b.app2(c.int_add, x, b.app2(c.int_add, one, neg_one));
        let s2 = b.app2(c.int_add, x, b.c0(c.int_zero));
        let e1 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_one]);
        let e2 = b.cong(
            i,
            i,
            b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
            b.app2(c.int_add, one, neg_one),
            b.c0(c.int_zero),
            b.app1(o.int_add_neg_right, one),
        );
        let e3 = b.app1(o.int_add_zero_right, x);
        let lhs_eq = b.trans_chain(i, lhs0, &[(s1, e1), (s2, e2), (x, e3)]);
        b.apps(
            b.c0(o.int_le_subst_left),
            &[lhs0, x, b.app2(c.int_sub, y, one), lhs_eq, added],
        )
    };

    // Helper: from `z < 0` derive `z <= -1`.
    let lt_zero_to_le_neg_one = |b: &Builder<'_>, z: TermHandle, h_lt: TermHandle| {
        let i = b.c0(c.int);
        let zero = b.c0(c.int_zero);
        let one = b.c0(c.int_one);
        let m1 = b.c0(c.int_neg_one);
        let z_le_sub = lt_to_le_sub_one(b, z, zero, h_lt);
        let sub_0_1 = b.app2(c.int_sub, zero, one);
        let eq_m1 = b.app1(o.int_add_zero_left, b.app1(c.int_neg, one));
        let _ = i;
        b.apps(
            b.c0(o.int_le_subst_right),
            &[z, sub_0_1, m1, eq_m1, z_le_sub],
        )
    };

    // Helper: from `0 <= a`, `1 <= b` -> `0 <= a * b` (unused) / from `x <= y` and `z <= -1` derive `z * y <= z * x`.
    let mul_antitone_left = |b: &Builder<'_>,
                             z: TermHandle,
                             x: TermHandle,
                             y: TermHandle,
                             h_xy: TermHandle,
                             h_z: TermHandle| {
        let yz_le_xz = b.apps(b.c0(m.int_mul_antitone_neg), &[x, y, z, h_xy, h_z]);
        let s1 = b.apps(
            b.c0(o.int_le_subst_left),
            &[
                b.app2(c.int_mul, y, z),
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(m.int_mul_comm, y, z),
                yz_le_xz,
            ],
        );
        b.apps(
            b.c0(o.int_le_subst_right),
            &[
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(c.int_mul, z, x),
                b.app2(m.int_mul_comm, x, z),
                s1,
            ],
        )
    };

    // 23. int_quot_bound_pos_upper_strict : Π(b a c : Int). 0 <= c -> 1 <= b -> a < (c + 1) * b -> int_quot a b <= c
    let int_quot_bound_pos_upper_strict = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_zero), cc),
                            b.arrow(
                                b.app2(c.int_le, b.c0(c.int_one), bb),
                                b.arrow(
                                    b.app2(c.int_lt, a, b.app2(c.int_mul, c1, bb)),
                                    b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.c0(c.int_zero), b.var("c"));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.c0(c.int_one), b.var("b"));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.var("a"),
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_add, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, q, cc);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        b.c0(c.int_zero),
                                        a,
                                        target,
                                        |b, h_0_le_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, q, cc);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                q,
                                                cc,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_c_lt_q| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let h0a = b.shift(h_0_le_a, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                                                    let c1_le_q = b.apps(
                                                        b.c0(o.int_lt_to_add_one_le),
                                                        &[cc, q, h_c_lt_q],
                                                    );
                                                    let c1b = b.app2(c.int_mul, c1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let c1b_le_qb = b.apps(
                                                        b.c0(m.int_mul_monotone_pos),
                                                        &[c1, q, bb, c1_le_q, hb],
                                                    );
                                                    let qb_le_a = b.apps(
                                                        b.c0(int_div_bound_nonneg),
                                                        &[a, bb, h0a],
                                                    );
                                                    let c1b_le_a = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[c1b, qb, a, c1b_le_qb, qb_le_a],
                                                    );
                                                    let c1b_lt_c1b = b.apps(
                                                        b.c0(o.int_le_lt_trans),
                                                        &[c1b, a, c1b, c1b_le_a, ha],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, c1b, c1b_lt_c1b);
                                                    b.empty_elim(b.app2(c.int_le, q, cc), absurd)
                                                },
                                            )
                                        },
                                        |b, h_a_lt_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let a_le_0 =
                                                b.apps(b.c0(o.int_lt_to_le), &[a, zero, h_a_lt_0]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    a,
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let q_le_0 = b.apps(
                                                b.c0(int_quot_bound_pos_upper),
                                                &[bb, a, zero, hb, a_le_0b],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[q, zero, cc, q_le_0, hc])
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
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let cm1 = b.app2(c.int_sub, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, cc, b.c0(c.int_zero)),
                            b.arrow(
                                b.app2(c.int_le, b.c0(c.int_one), bb),
                                b.arrow(
                                    b.app2(c.int_lt, b.app2(c.int_mul, cm1, bb), a),
                                    b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.var("c"), b.c0(c.int_zero));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.c0(c.int_one), b.var("b"));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_sub, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                    b.var("a"),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, cc, q);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        a,
                                        b.c0(c.int_zero),
                                        target,
                                        |b, h_a_le_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, cc, q);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                cc,
                                                q,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_q_lt_c| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let ha0 = b.shift(h_a_le_0, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let cm1 =
                                                        b.app2(c.int_sub, cc, b.c0(c.int_one));
                                                    let q_le_cm1 =
                                                        lt_to_le_sub_one(b, q, cc, h_q_lt_c);
                                                    let cm1b = b.app2(c.int_mul, cm1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let qb_le_cm1b = b.apps(
                                                        b.c0(m.int_mul_monotone_pos),
                                                        &[q, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let a_le_qb = b.apps(
                                                        b.c0(int_div_bound_nonpos),
                                                        &[a, bb, ha0],
                                                    );
                                                    let a_le_cm1b = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[a, qb, cm1b, a_le_qb, qb_le_cm1b],
                                                    );
                                                    let cm1b_lt_cm1b = b.apps(
                                                        b.c0(o.int_lt_le_trans),
                                                        &[cm1b, a, cm1b, ha, a_le_cm1b],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, cm1b, cm1b_lt_cm1b);
                                                    b.empty_elim(b.app2(c.int_le, cc, q), absurd)
                                                },
                                            )
                                        },
                                        |b, h_0_lt_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let z_le_a =
                                                b.apps(b.c0(o.int_lt_to_le), &[zero, a, h_0_lt_a]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    a,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let z_le_q = b.apps(
                                                b.c0(int_quot_bound_pos_lower),
                                                &[bb, a, zero, hb, zb_le_a],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[cc, zero, q, hc, z_le_q])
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
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_zero), cc),
                            b.arrow(
                                b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                                b.arrow(
                                    b.app2(c.int_lt, b.app2(c.int_mul, c1, bb), a),
                                    b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.c0(c.int_zero), b.var("c"));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.var("b"), b.c0(c.int_neg_one));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_add, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                    b.var("a"),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, q, cc);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        a,
                                        b.c0(c.int_zero),
                                        target,
                                        |b, h_a_le_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, q, cc);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                q,
                                                cc,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_c_lt_q| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let ha0 = b.shift(h_a_le_0, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                                                    let c1_le_q = b.apps(
                                                        b.c0(o.int_lt_to_add_one_le),
                                                        &[cc, q, h_c_lt_q],
                                                    );
                                                    let c1b = b.app2(c.int_mul, c1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let qb_le_c1b = b.apps(
                                                        b.c0(m.int_mul_antitone_neg),
                                                        &[c1, q, bb, c1_le_q, hb],
                                                    );
                                                    let a_le_qb = b.apps(
                                                        b.c0(int_div_bound_nonpos),
                                                        &[a, bb, ha0],
                                                    );
                                                    let a_le_c1b = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[a, qb, c1b, a_le_qb, qb_le_c1b],
                                                    );
                                                    let c1b_lt_c1b = b.apps(
                                                        b.c0(o.int_lt_le_trans),
                                                        &[c1b, a, c1b, ha, a_le_c1b],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, c1b, c1b_lt_c1b);
                                                    b.empty_elim(b.app2(c.int_le, q, cc), absurd)
                                                },
                                            )
                                        },
                                        |b, h_0_lt_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let z_le_a =
                                                b.apps(b.c0(o.int_lt_to_le), &[zero, a, h_0_lt_a]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    a,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let q_le_0 = b.apps(
                                                b.c0(int_quot_bound_neg_upper),
                                                &[bb, a, zero, hb, zb_le_a],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[q, zero, cc, q_le_0, hc])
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
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let cm1 = b.app2(c.int_sub, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, cc, b.c0(c.int_zero)),
                            b.arrow(
                                b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                                b.arrow(
                                    b.app2(c.int_lt, a, b.app2(c.int_mul, cm1, bb)),
                                    b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.var("c"), b.c0(c.int_zero));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.var("b"), b.c0(c.int_neg_one));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.var("a"),
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_sub, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, cc, q);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        b.c0(c.int_zero),
                                        a,
                                        target,
                                        |b, h_0_le_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, cc, q);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                cc,
                                                q,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_q_lt_c| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let h0a = b.shift(h_0_le_a, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let cm1 =
                                                        b.app2(c.int_sub, cc, b.c0(c.int_one));
                                                    let q_le_cm1 =
                                                        lt_to_le_sub_one(b, q, cc, h_q_lt_c);
                                                    let cm1b = b.app2(c.int_mul, cm1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let cm1b_le_qb = b.apps(
                                                        b.c0(m.int_mul_antitone_neg),
                                                        &[q, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let qb_le_a = b.apps(
                                                        b.c0(int_div_bound_nonneg),
                                                        &[a, bb, h0a],
                                                    );
                                                    let cm1b_le_a = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[cm1b, qb, a, cm1b_le_qb, qb_le_a],
                                                    );
                                                    let cm1b_lt_cm1b = b.apps(
                                                        b.c0(o.int_le_lt_trans),
                                                        &[cm1b, a, cm1b, cm1b_le_a, ha],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, cm1b, cm1b_lt_cm1b);
                                                    b.empty_elim(b.app2(c.int_le, cc, q), absurd)
                                                },
                                            )
                                        },
                                        |b, h_a_lt_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let a_le_0 =
                                                b.apps(b.c0(o.int_lt_to_le), &[a, zero, h_a_lt_0]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    a,
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let z_le_q = b.apps(
                                                b.c0(int_quot_bound_neg_lower),
                                                &[bb, a, zero, hb, a_le_0b],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[cc, zero, q, hc, z_le_q])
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

    // 27. int_mul_interval_lower :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       c <= al*bl -> c <= al*bh -> c <= ah*bl -> c <= ah*bh -> c <= a*b
    let int_mul_interval_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, cc, b.app2(c.int_mul, a, bb));
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                cc,
                                                                b.app2(c.int_mul, al, bl),
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    cc,
                                                                    b.app2(c.int_mul, al, bh),
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        cc,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            cc,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bl")));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bh")));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bl")));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bh")));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), bb));
                                                                        int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_bl_le_al_b = b.apps(b.c0(m.int_mul_le_mono_left), &[al, bl, bb, h_0_le_al, b.var("hbl")]);
                                                                                        let al_b_le_a_b = b.apps(b.c0(m.int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bl), b.app2(c.int_mul, al, bb), b.var("hll"), al_bl_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let al_bh_le_al_b = mul_antitone_left(b, al, bb, bh, b.var("hbh"), al_le_m1);
                                                                                        let al_b_le_a_b = b.apps(b.c0(m.int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bh), b.app2(c.int_mul, al, bb), b.var("hlh"), al_bh_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_bl_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_left), &[ah, bl, bb, h_0_le_ah, b.var("hbl")]);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(m.int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bl), b.app2(c.int_mul, ah, bb), b.var("hhl"), ah_bl_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let ah_bh_le_ah_b = mul_antitone_left(b, ah, bb, bh, b.var("hbh"), ah_le_m1);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(m.int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bh), b.app2(c.int_mul, ah, bb), b.var("hhh"), ah_bh_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    })
                                                                })
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 28. int_mul_interval_upper :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       al*bl <= c -> al*bh <= c -> ah*bl <= c -> ah*bh <= c -> a*b <= c
    let int_mul_interval_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, b.app2(c.int_mul, a, bb), cc);
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                b.app2(c.int_mul, al, bl),
                                                                cc,
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    b.app2(c.int_mul, al, bh),
                                                                    cc,
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                        cc,
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                            cc,
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bl")), b.var("c"));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bh")), b.var("c"));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bl")), b.var("c"));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bh")), b.var("c"));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), bb), b.var("c"));
                                                                        int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bh = b.apps(b.c0(m.int_mul_le_mono_left), &[ah, bb, bh, h_0_le_ah, b.var("hbh")]);
                                                                                        let ab_le_ahbh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bh), a_b_le_ah_b, ah_b_le_ah_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bh), cc, ab_le_ahbh, b.var("hhh")])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bl = mul_antitone_left(b, ah, bl, bb, b.var("hbl"), ah_le_m1);
                                                                                        let ab_le_ahbl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bl), a_b_le_ah_b, ah_b_le_ah_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bl), cc, ab_le_ahbl, b.var("hhl")])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let a_b_le_al_b = b.apps(b.c0(m.int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bh = b.apps(b.c0(m.int_mul_le_mono_left), &[al, bb, bh, h_0_le_al, b.var("hbh")]);
                                                                                        let ab_le_albh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bh), a_b_le_al_b, al_b_le_al_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bh), cc, ab_le_albh, b.var("hlh")])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let a_b_le_al_b = b.apps(b.c0(m.int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bl = mul_antitone_left(b, al, bl, bb, b.var("hbl"), al_le_m1);
                                                                                        let ab_le_albl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bl), a_b_le_al_b, al_b_le_al_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bl), cc, ab_le_albl, b.var("hll")])
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    })
                                                                })
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 29. int_mul_step_double :
    //     Π(a b r ah rh : Int). Id Int (int_double ah) a -> Id Int (int_double rh) r ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_mul a b) r
    let int_mul_step_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                let h3 = b.id(
                                    i,
                                    b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                    b.var("rh"),
                                );
                                let g =
                                    b.id(i, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("r"));
                                b.arrow(h1, b.arrow(h2, b.arrow(h3, g)))
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                b.lam("ea", h1, |b| {
                                    let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                    b.lam("er", h2, |b| {
                                        let h3 = b.id(
                                            i,
                                            b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                            b.var("rh"),
                                        );
                                        b.lam("eh", h3, |b| {
                                            let a = b.var("a");
                                            let bb = b.var("b");
                                            let r = b.var("r");
                                            let ah = b.var("ah");
                                            let rh = b.var("rh");
                                            let dah = b.app1(c.int_double, ah);
                                            let ahb = b.app2(c.int_mul, ah, bb);
                                            let s0 = b.app2(c.int_mul, a, bb);
                                            let s1 = b.app2(c.int_mul, dah, bb);
                                            let s2 = b.app1(c.int_double, ahb);
                                            let s3 = b.app1(c.int_double, rh);
                                            let e01 = b.cong(
                                                i,
                                                i,
                                                b.lam("t", i, |b| {
                                                    b.app2(c.int_mul, b.var("t"), b.shift(bb, 0, 1))
                                                }),
                                                a,
                                                dah,
                                                b.sym(i, dah, a, b.var("ea")),
                                            );
                                            let e12 = b.app2(m.int_double_mul, ah, bb);
                                            let e23 = b.cong(
                                                i,
                                                i,
                                                b.c0(c.int_double),
                                                ahb,
                                                rh,
                                                b.var("eh"),
                                            );
                                            b.trans_chain(
                                                i,
                                                s0,
                                                &[
                                                    (s1, e01),
                                                    (s2, e12),
                                                    (s3, e23),
                                                    (r, b.var("er")),
                                                ],
                                            )
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 30. int_mul_step_odd :
    //     Π(a b r ah rh drh : Int). Id Int (int_odd ah) a -> Id Int (int_double rh) drh ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_add drh b) r -> Id Int (int_mul a b) r
    let int_mul_step_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                b.pi("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    let h2 =
                                        b.id(i, b.app1(c.int_double, b.var("rh")), b.var("drh"));
                                    let h3 = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                        b.var("rh"),
                                    );
                                    let h4 = b.id(
                                        i,
                                        b.app2(c.int_add, b.var("drh"), b.var("b")),
                                        b.var("r"),
                                    );
                                    let g = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("a"), b.var("b")),
                                        b.var("r"),
                                    );
                                    b.arrow(h1, b.arrow(h2, b.arrow(h3, b.arrow(h4, g))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                b.lam("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 = b.id(
                                            i,
                                            b.app1(c.int_double, b.var("rh")),
                                            b.var("drh"),
                                        );
                                        b.lam("ed", h2, |b| {
                                            let h3 = b.id(
                                                i,
                                                b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                                b.var("rh"),
                                            );
                                            b.lam("eh", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("drh"), b.var("b")),
                                                    b.var("r"),
                                                );
                                                b.lam("er", h4, |b| {
                                                    let a = b.var("a");
                                                    let bb = b.var("b");
                                                    let r = b.var("r");
                                                    let ah = b.var("ah");
                                                    let rh = b.var("rh");
                                                    let drh = b.var("drh");
                                                    let one = b.c0(c.int_one);
                                                    let oah = b.app1(c.int_odd, ah);
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dah1 = b.app2(c.int_add, dah, one);
                                                    let ahb = b.app2(c.int_mul, ah, bb);
                                                    let dah_b = b.app2(c.int_mul, dah, bb);
                                                    let one_b = b.app2(c.int_mul, one, bb);
                                                    let d_ahb = b.app1(c.int_double, ahb);
                                                    let d_rh = b.app1(c.int_double, rh);
                                                    let s0 = b.app2(c.int_mul, a, bb);
                                                    let s1 = b.app2(c.int_mul, oah, bb);
                                                    let s2 = b.app2(c.int_mul, dah1, bb);
                                                    let s3 = b.app2(c.int_add, dah_b, one_b);
                                                    let s4 = b.app2(c.int_add, d_ahb, one_b);
                                                    let s5 = b.app2(c.int_add, d_ahb, bb);
                                                    let s6 = b.app2(c.int_add, d_rh, bb);
                                                    let s7 = b.app2(c.int_add, drh, bb);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        oah,
                                                        b.sym(i, oah, a, b.var("ea")),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        oah,
                                                        dah1,
                                                        b.app1(o.int_odd_eq_add, ah),
                                                    );
                                                    let e23 = b.apps(
                                                        b.c0(m.int_mul_distrib_add_right),
                                                        &[dah, one, bb],
                                                    );
                                                    let e34 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(one_b, 0, 1),
                                                            )
                                                        }),
                                                        dah_b,
                                                        d_ahb,
                                                        b.app2(m.int_double_mul, ah, bb),
                                                    );
                                                    let e45 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(d_ahb, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        one_b,
                                                        bb,
                                                        b.app1(m.int_mul_one_left, bb),
                                                    );
                                                    let e56 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_ahb,
                                                        d_rh,
                                                        b.cong(
                                                            i,
                                                            i,
                                                            b.c0(c.int_double),
                                                            ahb,
                                                            rh,
                                                            b.var("eh"),
                                                        ),
                                                    );
                                                    let e67 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_rh,
                                                        drh,
                                                        b.var("ed"),
                                                    );
                                                    b.trans_chain(
                                                        i,
                                                        s0,
                                                        &[
                                                            (s1, e01),
                                                            (s2, e12),
                                                            (s3, e23),
                                                            (s4, e34),
                                                            (s5, e45),
                                                            (s6, e56),
                                                            (s7, e67),
                                                            (r, b.var("er")),
                                                        ],
                                                    )
                                                })
                                            })
                                        })
                                    })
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
        int_mul_interval_lower,
        int_mul_interval_upper,
        int_mul_step_double,
        int_mul_step_odd,
        int_rem_mul_zero_pos,
        int_rem_mul_zero_neg,
    })
}
