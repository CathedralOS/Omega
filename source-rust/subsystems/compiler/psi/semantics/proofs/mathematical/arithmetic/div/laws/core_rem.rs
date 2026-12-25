// Emits `nat_add` identities, `nat_div_rem_spec`, `int_quot_rem_eq`, remainder sign
// laws, and dividend-magnitude bounds (`DivCoreRemLaws`).

use super::*;

pub(super) struct DivCoreRemLaws {
    pub(super) nat_add_zero_right: u32,
    pub(super) nat_add_succ_right: u32,
    pub(super) nat_add_comm: u32,
    pub(super) nat_div_rem_spec: u32, // `q * d + r = a` for unary rollover `nat_div`/`nat_rem`.
    pub(super) int_quot_rem_eq: u32,  // `int_quot a b * b + int_rem a b = a` for all `a, b`.
    pub(super) int_rem_nonneg: u32,   // `0 <= a -> 0 <= int_rem a b`.
    pub(super) int_rem_nonpos: u32,   // `a <= 0 -> int_rem a b <= 0`.
    pub(super) nat_rem_le_dividend: u32,
    pub(super) int_rem_le_upper: u32,
    pub(super) int_rem_ge_lower: u32,
    pub(super) nat_div_le_dividend: u32,
    pub(super) int_quot_le_dividend: u32,
    pub(super) int_quot_lt_dividend: u32,
}

pub(super) fn emit_core_rem_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
) -> Option<DivCoreRemLaws> {
    // 1. nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_add_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app2(core.nat_add, left_term, builder.c0(core.nat_zero)),
                    left_term,
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app2(core.nat_add, left_term, builder.c0(core.nat_zero)),
                    left_term,
                )
            });
            let nat_zero_term = builder.refl(nat_type, builder.c0(core.nat_zero));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let ih_ty = builder.id(
                    nat_type,
                    builder.app2(core.nat_add, step_nat, builder.c0(core.nat_zero)),
                    step_nat,
                );
                builder.lam("ih", ih_ty, |builder| {
                    let step_nat = builder.var("k");
                    let ih = builder.var("ih");
                    builder.cong(
                        nat_type,
                        nat_type,
                        builder.c0(core.nat_succ),
                        builder.app2(core.nat_add, step_nat, builder.c0(core.nat_zero)),
                        step_nat,
                        ih,
                    )
                })
            });
            builder.lam("a", nat_type, |builder| {
                builder.apps(nrec, &[motive, nat_zero_term, succ_case, builder.var("a")])
            })
        },
    )?;

    // 2. nat_add_succ_right : Π(a b : Nat). Id Nat (nat_add a (S b)) (S (nat_add a b))
    let nat_add_succ_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bb = builder.var("b");
                    builder.id(
                        nat_type,
                        builder.app2(core.nat_add, left_term, builder.app1(core.nat_succ, bb)),
                        builder.app1(core.nat_succ, builder.app2(core.nat_add, left_term, bb)),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bb = builder.var("b");
                    let motive = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.id(
                            nat_type,
                            builder.app2(core.nat_add, step_nat, builder.app1(core.nat_succ, bb1)),
                            builder.app1(core.nat_succ, builder.app2(core.nat_add, step_nat, bb1)),
                        )
                    });
                    let zero_case = builder.refl(nat_type, builder.app1(core.nat_succ, bb));
                    let succ_case = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        let ih_ty = builder.id(
                            nat_type,
                            builder.app2(core.nat_add, step_nat, builder.app1(core.nat_succ, bb1)),
                            builder.app1(core.nat_succ, builder.app2(core.nat_add, step_nat, bb1)),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let step_nat = builder.var("k");
                            let ih = builder.var("ih");
                            let bb2 = builder.shift(bb, 0, 2);
                            builder.cong(
                                nat_type,
                                nat_type,
                                builder.c0(core.nat_succ),
                                builder.app2(
                                    core.nat_add,
                                    step_nat,
                                    builder.app1(core.nat_succ, bb2),
                                ),
                                builder
                                    .app1(core.nat_succ, builder.app2(core.nat_add, step_nat, bb2)),
                                ih,
                            )
                        })
                    });
                    builder.apps(nrec, &[motive, zero_case, succ_case, left_term])
                })
            })
        },
    )?;

    // 3. nat_add_comm : Π(a b : Nat). Id Nat (nat_add a b) (nat_add b a)
    let nat_add_comm = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bb = builder.var("b");
                    builder.id(
                        nat_type,
                        builder.app2(core.nat_add, left_term, bb),
                        builder.app2(core.nat_add, bb, left_term),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bb = builder.var("b");
                    let motive = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.id(
                            nat_type,
                            builder.app2(core.nat_add, step_nat, bb1),
                            builder.app2(core.nat_add, bb1, step_nat),
                        )
                    });
                    let nat_zero_term = builder.sym(
                        nat_type,
                        builder.app2(core.nat_add, bb, builder.c0(core.nat_zero)),
                        bb,
                        builder.app1(nat_add_zero_right, bb),
                    );
                    let succ_case = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        let ih_ty = builder.id(
                            nat_type,
                            builder.app2(core.nat_add, step_nat, bb1),
                            builder.app2(core.nat_add, bb1, step_nat),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let step_nat = builder.var("k");
                            let ih = builder.var("ih");
                            let bb2 = builder.shift(bb, 0, 2);
                            let e1 = builder.cong(
                                nat_type,
                                nat_type,
                                builder.c0(core.nat_succ),
                                builder.app2(core.nat_add, step_nat, bb2),
                                builder.app2(core.nat_add, bb2, step_nat),
                                ih,
                            );
                            let e2 = builder.sym(
                                nat_type,
                                builder.app2(
                                    core.nat_add,
                                    bb2,
                                    builder.app1(core.nat_succ, step_nat),
                                ),
                                builder
                                    .app1(core.nat_succ, builder.app2(core.nat_add, bb2, step_nat)),
                                builder.app2(nat_add_succ_right, bb2, step_nat),
                            );
                            builder.trans(
                                nat_type,
                                builder
                                    .app1(core.nat_succ, builder.app2(core.nat_add, step_nat, bb2)),
                                builder
                                    .app1(core.nat_succ, builder.app2(core.nat_add, bb2, step_nat)),
                                builder.app2(
                                    core.nat_add,
                                    bb2,
                                    builder.app1(core.nat_succ, step_nat),
                                ),
                                e1,
                                e2,
                            )
                        })
                    });
                    builder.apps(nrec, &[motive, nat_zero_term, succ_case, left_term])
                })
            })
        },
    )?;

    // 4. nat_div_rem_spec : Π(a b : Nat). Id Nat (nat_add (nat_mul (nat_div a b) b) (nat_rem a b)) a
    #[rustfmt::skip]
    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let quotient = builder.app2(div_ops.nat_div, dividend, bb);
                    let remainder_term = builder.app2(div_ops.nat_rem, dividend, bb);
                    builder.id(nat_type, builder.app2(core.nat_add, builder.app2(core.nat_mul, quotient, bb), remainder_term), dividend)
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        let quotient = builder.app2(div_ops.nat_div, step_nat, bb1);
                        let remainder_term = builder.app2(div_ops.nat_rem, step_nat, bb1);
                        builder.id(nat_type, builder.app2(core.nat_add, builder.app2(core.nat_mul, quotient, bb1), remainder_term), step_nat)
                    });
                    let nat_zero_term = builder.refl(nat_type, builder.c0(core.nat_zero));
                    let succ_case = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let bb1 = builder.shift(bb, 0, 1);
                        let quotient = builder.app2(div_ops.nat_div, step_nat, bb1);
                        let remainder_term = builder.app2(div_ops.nat_rem, step_nat, bb1);
                        let ih_ty = builder.id(nat_type, builder.app2(core.nat_add, builder.app2(core.nat_mul, quotient, bb1), remainder_term), step_nat);
                        builder.lam("ih", ih_ty, |builder| {
                            let step_nat = builder.var("k");
                            let bb2 = builder.shift(bb, 0, 2);
                            let quotient = builder.app2(div_ops.nat_div, step_nat, bb2);
                            let remainder_term = builder.app2(div_ops.nat_rem, step_nat, bb2);
                            let sr = builder.app1(core.nat_succ, remainder_term);
                            let sq = builder.app1(core.nat_succ, quotient);
                            let eq_bool = builder.app2(cmp.nat_eq_bool, sr, bb2);
                            let cm_n = builder.lam("_", two, |_| nat_type);
                            let case_motive = builder.lam("t", two, |builder| {
                                let tag_term = builder.var("t");
                                let eq_b = builder.shift(eq_bool, 0, 1);
                                let q1 = builder.shift(quotient, 0, 1);
                                let sq1 = builder.shift(sq, 0, 1);
                                let sr1 = builder.shift(sr, 0, 1);
                                let bb3 = builder.shift(bb2, 0, 1);
                                let k1 = builder.shift(step_nat, 0, 1);
                                let cm1 = builder.shift(cm_n, 0, 1);
                                let q_res = builder.case_two(cm1, q1, sq1, tag_term);
                                let r_res = builder.case_two(cm1, sr1, builder.c0(core.nat_zero), tag_term);
                                let goal = builder.id(
                                    nat_type,
                                    builder.app2(core.nat_add, builder.app2(core.nat_mul, q_res, bb3), r_res),
                                    builder.app1(core.nat_succ, k1),
                                );
                                builder.arrow(builder.id(two, eq_b, tag_term), goal)
                            });
                            let zero_branch = builder.lam("_h", builder.id(two, eq_bool, builder.two_zero()), |builder| {
                                let step_nat = builder.var("k");
                                let ih = builder.var("ih");
                                let bb3 = builder.shift(bb2, 0, 1);
                                let quotient = builder.app2(div_ops.nat_div, step_nat, bb3);
                                let remainder_term = builder.app2(div_ops.nat_rem, step_nat, bb3);
                                let qb = builder.app2(core.nat_mul, quotient, bb3);
                                let e1 = builder.app2(nat_add_succ_right, qb, remainder_term);
                                let e2 =
                                    builder.cong(nat_type, nat_type, builder.c0(core.nat_succ), builder.app2(core.nat_add, qb, remainder_term), step_nat, ih);
                                builder.trans(
                                    nat_type,
                                    builder.app2(core.nat_add, qb, builder.app1(core.nat_succ, remainder_term)),
                                    builder.app1(core.nat_succ, builder.app2(core.nat_add, qb, remainder_term)),
                                    builder.app1(core.nat_succ, step_nat),
                                    e1,
                                    e2,
                                )
                            });
                            let one_branch = builder.lam("h", builder.id(two, eq_bool, builder.two_one()), |builder| {
                                let step_nat = builder.var("k");
                                let ih = builder.var("ih");
                                let hypothesis = builder.var("h");
                                let bb3 = builder.shift(bb2, 0, 1);
                                let quotient = builder.app2(div_ops.nat_div, step_nat, bb3);
                                let remainder_term = builder.app2(div_ops.nat_rem, step_nat, bb3);
                                let sr = builder.app1(core.nat_succ, remainder_term);
                                let qb = builder.app2(core.nat_mul, quotient, bb3);
                                let b_plus_qb = builder.app2(core.nat_add, bb3, qb);
                                let lhs = builder.app2(core.nat_add, b_plus_qb, builder.c0(core.nat_zero));
                                let s2 = builder.app2(core.nat_add, qb, bb3);
                                let s3 = builder.app2(core.nat_add, qb, sr);
                                let s4 = builder.app1(core.nat_succ, builder.app2(core.nat_add, qb, remainder_term));
                                let rhs = builder.app1(core.nat_succ, step_nat);
                                let e1 = builder.app1(nat_add_zero_right, b_plus_qb);
                                let e2 = builder.app2(nat_add_comm, bb3, qb);
                                let sr_eq_b =
                                    builder.apps(builder.c0(cmp.nat_eq_bool_true_to_eq), &[sr, bb3, hypothesis]);
                                let b_eq_sr = builder.sym(nat_type, sr, bb3, sr_eq_b);
                                let add_qb = builder.lam("_z", nat_type, |builder| {
                                    builder.app2(core.nat_add, builder.shift(qb, 0, 1), builder.var("_z"))
                                });
                                let e3 = builder.cong(nat_type, nat_type, add_qb, bb3, sr, b_eq_sr);
                                let e4 = builder.app2(nat_add_succ_right, qb, remainder_term);
                                let e5 =
                                    builder.cong(nat_type, nat_type, builder.c0(core.nat_succ), builder.app2(core.nat_add, qb, remainder_term), step_nat, ih);
                                builder.trans_chain(
                                    nat_type,
                                    lhs,
                                    &[(b_plus_qb, e1), (s2, e2), (s3, e3), (s4, e4), (rhs, e5)],
                                )
                            });
                            let branched =
                                builder.case_two(case_motive, zero_branch, one_branch, eq_bool);
                            builder.apps(branched, &[builder.refl(two, eq_bool)])
                        })
                    });
                    builder.apps(nrec, &[motive, nat_zero_term, succ_case, dividend])
                })
            })
        },
    )?;

    // 5. int_quot_rem_eq : Π(a b : Int). Id Int (int_add (int_mul (int_quot a b) b) (int_rem a b)) a
    #[rustfmt::skip]
    let int_quot_rem_eq = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.id(
                        int_type,
                        builder.app2(
                            core.int_add,
                            builder.app2(core.int_mul, builder.app2(div_ops.int_quot, dividend, bb), bb),
                            builder.app2(div_ops.int_rem, dividend, bb),
                        ),
                        dividend,
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive_a = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.id(
                            int_type,
                            builder.app2(
                                core.int_add,
                                builder.app2(core.int_mul, builder.app2(div_ops.int_quot, value_term, bb1), bb1),
                                builder.app2(div_ops.int_rem, value_term, bb1),
                            ),
                            value_term,
                        )
                    });
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let motive_b = builder.lam("y", int_type, |builder| {
                            let right_term = builder.var("y");
                            let na1 = builder.shift(na, 0, 1);
                            let nna = builder.app1(core.int_nonneg, na1);
                            builder.id(
                                int_type,
                                builder.app2(
                                    core.int_add,
                                    builder.app2(core.int_mul, builder.app2(div_ops.int_quot, nna, right_term), right_term),
                                    builder.app2(div_ops.int_rem, nna, right_term),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, na1, nb)
                        });
                        let b_negsucc = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let snb = builder.app1(core.nat_succ, nb);
                            let quotient = builder.app2(div_ops.nat_div, na1, snb);
                            let remainder_term = builder.app2(div_ops.nat_rem, na1, snb);
                            let nq = builder.app1(core.int_nonneg, quotient);
                            let nr = builder.app1(core.int_nonneg, remainder_term);
                            let nsnb = builder.app1(core.int_nonneg, snb);
                            let neg_q = builder.app1(core.int_neg, nq);
                            let neg_nsnb = builder.app1(core.int_neg, nsnb); // = NegSucc nb
                            // mul (-nq) (-nsnb) = - (mul (-nq) nsnb) = - (- (mul nq nsnb)) = mul nq nsnb
                            let m0 = builder.app2(core.int_mul, neg_q, neg_nsnb);
                            let m1 = builder.app1(core.int_neg, builder.app2(core.int_mul, neg_q, nsnb));
                            let m2 =
                                builder.app1(core.int_neg, builder.app1(core.int_neg, builder.app2(core.int_mul, nq, nsnb)));
                            let m3 = builder.app2(core.int_mul, nq, nsnb);
                            let em1 = builder.app2(mul_laws.int_mul_neg_right, neg_q, nsnb);
                            let em2 = builder.cong(
                                int_type,
                                int_type,
                                builder.c0(core.int_neg),
                                builder.app2(core.int_mul, neg_q, nsnb),
                                builder.app1(core.int_neg, m3),
                                int_mul_neg_left(builder, core, mul_laws, nq, nsnb),
                            );
                            let em3 = builder.app1(order_laws.int_neg_neg, m3);
                            let mul_eq = builder.trans_chain(int_type, m0, &[(m1, em1), (m2, em2), (m3, em3)]);
                            let add_nr = builder.lam("_z", int_type, |builder| {
                                builder.app2(core.int_add, builder.var("_z"), builder.shift(nr, 0, 1))
                            });
                            let e1 = builder.cong(int_type, int_type, add_nr, m0, m3, mul_eq);
                            let e2 = nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, na1, snb);
                            builder.trans(
                                int_type,
                                builder.app2(core.int_add, m0, nr),
                                builder.app2(core.int_add, m3, nr),
                                builder.app1(core.int_nonneg, na1),
                                e1,
                                e2,
                            )
                        });
                        builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let motive_b = builder.lam("y", int_type, |builder| {
                            let right_term = builder.var("y");
                            let na1 = builder.shift(na, 0, 1);
                            let nna = builder.app1(core.int_negsucc, na1);
                            builder.id(
                                int_type,
                                builder.app2(
                                    core.int_add,
                                    builder.app2(core.int_mul, builder.app2(div_ops.int_quot, nna, right_term), right_term),
                                    builder.app2(div_ops.int_rem, nna, right_term),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let sna = builder.app1(core.nat_succ, na1);
                            let quotient = builder.app2(div_ops.nat_div, sna, nb);
                            let remainder_term = builder.app2(div_ops.nat_rem, sna, nb);
                            let nq = builder.app1(core.int_nonneg, quotient);
                            let nnb = builder.app1(core.int_nonneg, nb);
                            let nr = builder.app1(core.int_nonneg, remainder_term);
                            let mul_pos = builder.app2(core.int_mul, nq, nnb);
                            let neg_q = builder.app1(core.int_neg, nq);
                            let neg_r = builder.app1(core.int_neg, nr);
                            let lhs = builder.app2(core.int_add, builder.app2(core.int_mul, neg_q, nnb), neg_r);
                            let s1 = builder.app2(core.int_add, builder.app1(core.int_neg, mul_pos), neg_r);
                            let s2 = builder.app1(core.int_neg, builder.app2(core.int_add, mul_pos, nr));
                            let rhs = builder.app1(core.int_neg, builder.app1(core.int_nonneg, sna)); // = NegSucc na1
                            let add_neg_r = builder.lam("_z", int_type, |builder| {
                                builder.app2(core.int_add, builder.var("_z"), builder.shift(neg_r, 0, 1))
                            });
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                add_neg_r,
                                builder.app2(core.int_mul, neg_q, nnb),
                                builder.app1(core.int_neg, mul_pos),
                                int_mul_neg_left(builder, core, mul_laws, nq, nnb),
                            );
                            let e2 = builder.sym(int_type, s2, s1, builder.app2(order_laws.int_neg_add, mul_pos, nr));
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                builder.c0(core.int_neg),
                                builder.app2(core.int_add, mul_pos, nr),
                                builder.app1(core.int_nonneg, sna),
                                nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, sna, nb),
                            );
                            builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        let b_negsucc = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let sna = builder.app1(core.nat_succ, na1);
                            let snb = builder.app1(core.nat_succ, nb);
                            let quotient = builder.app2(div_ops.nat_div, sna, snb);
                            let remainder_term = builder.app2(div_ops.nat_rem, sna, snb);
                            let nq = builder.app1(core.int_nonneg, quotient);
                            let nsnb = builder.app1(core.int_nonneg, snb);
                            let nr = builder.app1(core.int_nonneg, remainder_term);
                            let mul_pos = builder.app2(core.int_mul, nq, nsnb);
                            let neg_nsnb = builder.app1(core.int_neg, nsnb); // = NegSucc nb
                            let neg_r = builder.app1(core.int_neg, nr);
                            let lhs = builder.app2(core.int_add, builder.app2(core.int_mul, nq, neg_nsnb), neg_r);
                            let s1 = builder.app2(core.int_add, builder.app1(core.int_neg, mul_pos), neg_r);
                            let s2 = builder.app1(core.int_neg, builder.app2(core.int_add, mul_pos, nr));
                            let rhs = builder.app1(core.int_neg, builder.app1(core.int_nonneg, sna));
                            let add_neg_r = builder.lam("_z", int_type, |builder| {
                                builder.app2(core.int_add, builder.var("_z"), builder.shift(neg_r, 0, 1))
                            });
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                add_neg_r,
                                builder.app2(core.int_mul, nq, neg_nsnb),
                                builder.app1(core.int_neg, mul_pos),
                                builder.app2(mul_laws.int_mul_neg_right, nq, nsnb),
                            );
                            let e2 = builder.sym(int_type, s2, s1, builder.app2(order_laws.int_neg_add, mul_pos, nr));
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                builder.c0(core.int_neg),
                                builder.app2(core.int_add, mul_pos, nr),
                                builder.app1(core.int_nonneg, sna),
                                nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, sna, snb),
                            );
                            builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // 6. int_rem_nonneg : Π(a b : Int). int_le int_zero a -> int_le int_zero (int_rem a b)
    let int_rem_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.arrow(
                        builder.app2(core.int_le, int_zero_term, dividend),
                        builder.app2(
                            core.int_le,
                            int_zero_term,
                            builder.app2(div_ops.int_rem, dividend, bb),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.arrow(
                            builder.app2(core.int_le, int_zero_term, value_term),
                            builder.app2(
                                core.int_le,
                                int_zero_term,
                                builder.app2(div_ops.int_rem, value_term, bb1),
                            ),
                        )
                    });
                    let nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h_ty = builder.app2(
                            core.int_le,
                            int_zero_term,
                            builder.app1(core.int_nonneg, na),
                        );
                        builder.lam("_h", h_ty, |builder| {
                            let na = builder.var("na");
                            let bb2 = builder.shift(bb, 0, 2);
                            let remainder_term = builder.app2(
                                div_ops.nat_rem,
                                na,
                                builder.app1(div_ops.int_abs_nat, bb2),
                            );
                            zero_le_nonneg(builder, core, order_laws, remainder_term)
                        })
                    });
                    let negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h_ty = builder.app2(
                            core.int_le,
                            int_zero_term,
                            builder.app1(core.int_negsucc, na),
                        );
                        builder.lam("h", h_ty, |builder| {
                            let na = builder.var("na");
                            let hypothesis = builder.var("h");
                            let bb2 = builder.shift(bb, 0, 2);
                            let int_zero_term = builder.c0(core.int_zero);
                            let absurd =
                                zero_le_negsucc_absurd(builder, core, order_laws, na, hypothesis);
                            let target = builder.app2(
                                core.int_le,
                                int_zero_term,
                                builder.app2(
                                    div_ops.int_rem,
                                    builder.app1(core.int_negsucc, na),
                                    bb2,
                                ),
                            );
                            builder.empty_elim(target, absurd)
                        })
                    });
                    builder.apps(irec, &[motive, nonneg, negsucc, dividend])
                })
            })
        },
    )?;

    // 7. int_rem_nonpos : Π(a b : Int). int_le a int_zero -> int_le (int_rem a b) int_zero
    let int_rem_nonpos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.arrow(
                        builder.app2(core.int_le, dividend, int_zero_term),
                        builder.app2(
                            core.int_le,
                            builder.app2(div_ops.int_rem, dividend, bb),
                            int_zero_term,
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.arrow(
                            builder.app2(core.int_le, value_term, int_zero_term),
                            builder.app2(
                                core.int_le,
                                builder.app2(div_ops.int_rem, value_term, bb1),
                                int_zero_term,
                            ),
                        )
                    });
                    let nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h_ty = builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, na),
                            int_zero_term,
                        );
                        builder.lam("h", h_ty, |builder| {
                            let na = builder.var("na");
                            let hypothesis = builder.var("h");
                            let bb2 = builder.shift(bb, 0, 2);
                            let int_zero_term = builder.c0(core.int_zero);
                            let nna = builder.app1(core.int_nonneg, na);
                            let ge_z = zero_le_nonneg(builder, core, order_laws, na);
                            let eq_z = builder.apps(
                                builder.c0(order_laws.int_le_antisym),
                                &[nna, int_zero_term, hypothesis, ge_z],
                            );
                            let pred = builder.lam("_x", int_type, |builder| {
                                let value_term = builder.var("_x");
                                let bb3 = builder.shift(bb2, 0, 1);
                                builder.app2(
                                    core.int_le,
                                    builder.app2(div_ops.int_rem, value_term, bb3),
                                    builder.c0(core.int_zero),
                                )
                            });
                            builder.transport(
                                int_type,
                                pred,
                                int_zero_term,
                                nna,
                                builder.sym(int_type, nna, int_zero_term, eq_z),
                                builder.app1(order_laws.int_le_refl, int_zero_term),
                            )
                        })
                    });
                    let negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h_ty = builder.app2(
                            core.int_le,
                            builder.app1(core.int_negsucc, na),
                            int_zero_term,
                        );
                        builder.lam("_h", h_ty, |builder| {
                            let na = builder.var("na");
                            let bb2 = builder.shift(bb, 0, 2);
                            let sna = builder.app1(core.nat_succ, na);
                            let remainder_term = builder.app2(
                                div_ops.nat_rem,
                                sna,
                                builder.app1(div_ops.int_abs_nat, bb2),
                            );
                            neg_nonneg_le_zero(builder, core, order_laws, remainder_term)
                        })
                    });
                    builder.apps(irec, &[motive, nonneg, negsucc, dividend])
                })
            })
        },
    )?;

    // 8. nat_rem_le_dividend : Π(a b : Nat). int_le (NonNeg (nat_rem a b)) (NonNeg a)
    let nat_rem_le_dividend = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, builder.app2(div_ops.nat_rem, dividend, bb)),
                        builder.app1(core.int_nonneg, dividend),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let quotient = builder.app2(div_ops.nat_div, dividend, bb);
                    let remainder_term = builder.app2(div_ops.nat_rem, dividend, bb);
                    let qb = builder.app2(core.nat_mul, quotient, bb);
                    let nr = builder.app1(core.int_nonneg, remainder_term);
                    let nqb = builder.app1(core.int_nonneg, qb);
                    let na = builder.app1(core.int_nonneg, dividend);
                    let e1 = builder.app2(order_laws.int_add_comm, nr, nqb);
                    let e2 = builder.app2(order_laws.int_add_nonneg_add, qb, remainder_term);
                    let e3 = builder.cong(
                        nat_type,
                        int_type,
                        builder.c0(core.int_nonneg),
                        builder.app2(core.nat_add, qb, remainder_term),
                        dividend,
                        builder.app2(nat_div_rem_spec, dividend, bb),
                    );
                    let eq = builder.trans_chain(
                        int_type,
                        builder.app2(core.int_add, nr, nqb),
                        &[
                            (builder.app2(core.int_add, nqb, nr), e1),
                            (
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app2(core.nat_add, qb, remainder_term),
                                ),
                                e2,
                            ),
                            (na, e3),
                        ],
                    );
                    builder.ascribe(builder.app2(core.int_le, nr, na), builder.pair(qb, eq))
                })
            })
        },
    )?;

    // 9. int_rem_le_upper : Π(a b u : Int). int_le a u -> int_le int_zero u -> int_le (int_rem a b) u
    #[rustfmt::skip]
    let int_rem_le_upper = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("u", int_type, |builder| {
                        let dividend = builder.var("a");
                        let bb = builder.var("b");
                        let upper_bound = builder.var("u");
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.arrow(
                            builder.app2(core.int_le, dividend, upper_bound),
                            builder.arrow(
                                builder.app2(core.int_le, int_zero_term, upper_bound),
                                builder.app2(core.int_le, builder.app2(div_ops.int_rem, dividend, bb), upper_bound),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("u", int_type, |builder| {
                        let dividend = builder.var("a");
                        let bb = builder.var("b");
                        let upper_bound = builder.var("u");
                        let motive = builder.lam("x", int_type, |builder| {
                            let value_term = builder.var("x");
                            let bb1 = builder.shift(bb, 0, 1);
                            let u1 = builder.shift(upper_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.arrow(
                                builder.app2(core.int_le, value_term, u1),
                                builder.arrow(
                                    builder.app2(core.int_le, int_zero_term, u1),
                                    builder.app2(core.int_le, builder.app2(div_ops.int_rem, value_term, bb1), u1),
                                ),
                            )
                        });
                        let nonneg = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let u1 = builder.shift(upper_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.lam(
                                "h_au",
                                builder.app2(core.int_le, builder.app1(core.int_nonneg, na), u1),
                                |builder| {
                                    let u2 = builder.shift(upper_bound, 0, 2);
                                    builder.lam("_h_0u", builder.app2(core.int_le, int_zero_term, u2), |builder| {
                                        let na = builder.var("na");
                                        let h_au = builder.var("h_au");
                                        let bb3 = builder.shift(bb, 0, 3);
                                        let u3 = builder.shift(upper_bound, 0, 3);
                                        let ad = builder.app1(div_ops.int_abs_nat, bb3);
                                        let remainder = builder.app1(core.int_nonneg, builder.app2(div_ops.nat_rem, na, ad));
                                        let nna = builder.app1(core.int_nonneg, na);
                                        builder.apps(
                                            builder.c0(order_laws.int_le_trans),
                                            &[
                                                remainder,
                                                nna,
                                                u3,
                                                builder.app2(nat_rem_le_dividend, na, ad),
                                                h_au,
                                            ],
                                        )
                                    })
                                },
                            )
                        });
                        let negsucc = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let u1 = builder.shift(upper_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.lam(
                                "_h_au",
                                builder.app2(core.int_le, builder.app1(core.int_negsucc, na), u1),
                                |builder| {
                                    let u2 = builder.shift(upper_bound, 0, 2);
                                    builder.lam("h_0u", builder.app2(core.int_le, int_zero_term, u2), |builder| {
                                        let na = builder.var("na");
                                        let h_0u = builder.var("h_0u");
                                        let bb3 = builder.shift(bb, 0, 3);
                                        let u3 = builder.shift(upper_bound, 0, 3);
                                        let int_zero_term = builder.c0(core.int_zero);
                                        let sna = builder.app1(core.nat_succ, na);
                                        let remainder_term = builder.app2(div_ops.nat_rem, sna, builder.app1(div_ops.int_abs_nat, bb3));
                                        let remainder = builder.app1(core.int_neg, builder.app1(core.int_nonneg, remainder_term));
                                        let rem_le_0 = neg_nonneg_le_zero(builder, core, order_laws, remainder_term);
                                        builder.apps(builder.c0(order_laws.int_le_trans), &[remainder, int_zero_term, u3, rem_le_0, h_0u])
                                    })
                                },
                            )
                        });
                        builder.apps(irec, &[motive, nonneg, negsucc, dividend])
                    })
                })
            })
        },
    )?;

    // 10. int_rem_ge_lower : Π(a b l : Int). int_le l a -> int_le l int_zero -> int_le l (int_rem a b)
    let int_rem_ge_lower = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("l", int_type, |builder| {
                        let dividend = builder.var("a");
                        let bb = builder.var("b");
                        let lower_bound = builder.var("l");
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.arrow(
                            builder.app2(core.int_le, lower_bound, dividend),
                            builder.arrow(
                                builder.app2(core.int_le, lower_bound, int_zero_term),
                                builder.app2(
                                    core.int_le,
                                    lower_bound,
                                    builder.app2(div_ops.int_rem, dividend, bb),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("l", int_type, |builder| {
                        let dividend = builder.var("a");
                        let bb = builder.var("b");
                        let lower_bound = builder.var("l");
                        let motive = builder.lam("x", int_type, |builder| {
                            let value_term = builder.var("x");
                            let bb1 = builder.shift(bb, 0, 1);
                            let l1 = builder.shift(lower_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.arrow(
                                builder.app2(core.int_le, l1, value_term),
                                builder.arrow(
                                    builder.app2(core.int_le, l1, int_zero_term),
                                    builder.app2(
                                        core.int_le,
                                        l1,
                                        builder.app2(div_ops.int_rem, value_term, bb1),
                                    ),
                                ),
                            )
                        });
                        let nonneg = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let l1 = builder.shift(lower_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.lam(
                                "_h_la",
                                builder.app2(core.int_le, l1, builder.app1(core.int_nonneg, na)),
                                |builder| {
                                    let l2 = builder.shift(lower_bound, 0, 2);
                                    builder.lam(
                                        "h_l0",
                                        builder.app2(core.int_le, l2, int_zero_term),
                                        |builder| {
                                            let na = builder.var("na");
                                            let h_l0 = builder.var("h_l0");
                                            let bb3 = builder.shift(bb, 0, 3);
                                            let l3 = builder.shift(lower_bound, 0, 3);
                                            let int_zero_term = builder.c0(core.int_zero);
                                            let remainder_term = builder.app2(
                                                div_ops.nat_rem,
                                                na,
                                                builder.app1(div_ops.int_abs_nat, bb3),
                                            );
                                            let remainder =
                                                builder.app1(core.int_nonneg, remainder_term);
                                            let z_le_rem = zero_le_nonneg(
                                                builder,
                                                core,
                                                order_laws,
                                                remainder_term,
                                            );
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[l3, int_zero_term, remainder, h_l0, z_le_rem],
                                            )
                                        },
                                    )
                                },
                            )
                        });
                        let negsucc = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let l1 = builder.shift(lower_bound, 0, 1);
                            let int_zero_term = builder.c0(core.int_zero);
                            builder.lam(
                                "h_la",
                                builder.app2(core.int_le, l1, builder.app1(core.int_negsucc, na)),
                                |builder| {
                                    let l2 = builder.shift(lower_bound, 0, 2);
                                    builder.lam(
                                        "_h_l0",
                                        builder.app2(core.int_le, l2, int_zero_term),
                                        |builder| {
                                            let na = builder.var("na");
                                            let h_la = builder.var("h_la");
                                            let bb3 = builder.shift(bb, 0, 3);
                                            let l3 = builder.shift(lower_bound, 0, 3);
                                            let sna = builder.app1(core.nat_succ, na);
                                            let ad = builder.app1(div_ops.int_abs_nat, bb3);
                                            let remainder_term =
                                                builder.app2(div_ops.nat_rem, sna, ad);
                                            let nr = builder.app1(core.int_nonneg, remainder_term);
                                            let nsna = builder.app1(core.int_nonneg, sna);
                                            let r_le_sna =
                                                builder.app2(nat_rem_le_dividend, sna, ad);
                                            // int_neg nsna is definitionally NegSucc na
                                            let neg_le = int_neg_le_antitone(
                                                builder, core, order_laws, nr, nsna, r_le_sna,
                                            );
                                            let remainder = builder.app1(core.int_neg, nr);
                                            builder.apps(
                                                builder.c0(order_laws.int_le_trans),
                                                &[
                                                    l3,
                                                    builder.app1(core.int_negsucc, na),
                                                    remainder,
                                                    h_la,
                                                    neg_le,
                                                ],
                                            )
                                        },
                                    )
                                },
                            )
                        });
                        builder.apps(irec, &[motive, nonneg, negsucc, dividend])
                    })
                })
            })
        },
    )?;

    // 11. nat_div_le_dividend : Π(a d : Nat). int_le (NonNeg (nat_div a (S d))) (NonNeg a)
    let nat_div_le_dividend = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("dd", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let dd = builder.var("dd");
                    builder.app2(
                        core.int_le,
                        builder.app1(
                            core.int_nonneg,
                            builder.app2(
                                div_ops.nat_div,
                                dividend,
                                builder.app1(core.nat_succ, dd),
                            ),
                        ),
                        builder.app1(core.int_nonneg, dividend),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("dd", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let dd = builder.var("dd");
                    let sdd = builder.app1(core.nat_succ, dd);
                    let quotient = builder.app2(div_ops.nat_div, dividend, sdd);
                    let remainder_term = builder.app2(div_ops.nat_rem, dividend, sdd);
                    let qd = builder.app2(core.nat_mul, quotient, dd);
                    let sum_term = builder.app2(core.nat_add, qd, remainder_term);
                    let nq = builder.app1(core.int_nonneg, quotient);
                    let ndd = builder.app1(core.int_nonneg, dd);
                    let nsdd = builder.app1(core.int_nonneg, sdd);
                    let nqd = builder.app1(core.int_nonneg, qd);
                    let nr = builder.app1(core.int_nonneg, remainder_term);
                    let nw = builder.app1(core.int_nonneg, sum_term);
                    let na = builder.app1(core.int_nonneg, dividend);
                    // nq + NonNeg (qd + r) = nq + (nqd + nr) = (nq + nqd) + nr = (nqd + nq) + nr
                    // = (int_mul nq ndd + nq) + nr = int_mul nq nsdd + nr = na
                    let lhs = builder.app2(core.int_add, nq, nw);
                    let s1 = builder.app2(core.int_add, nq, builder.app2(core.int_add, nqd, nr));
                    let s2 = builder.app2(core.int_add, builder.app2(core.int_add, nq, nqd), nr);
                    let s3 = builder.app2(core.int_add, builder.app2(core.int_add, nqd, nq), nr);
                    let mul_q_dd = builder.app2(core.int_mul, nq, ndd);
                    let s4 =
                        builder.app2(core.int_add, builder.app2(core.int_add, mul_q_dd, nq), nr);
                    let s5 = builder.app2(core.int_add, builder.app2(core.int_mul, nq, nsdd), nr);
                    let add_nq = builder.lam("_z", int_type, |builder| {
                        builder.app2(core.int_add, builder.shift(nq, 0, 1), builder.var("_z"))
                    });
                    let add_nr_r = builder.lam("_z", int_type, |builder| {
                        builder.app2(core.int_add, builder.var("_z"), builder.shift(nr, 0, 1))
                    });
                    let add_nq_r = builder.lam("_z", int_type, |builder| {
                        builder.app2(core.int_add, builder.var("_z"), builder.shift(nq, 0, 1))
                    });
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        add_nq,
                        nw,
                        builder.app2(core.int_add, nqd, nr),
                        builder.sym(
                            int_type,
                            builder.app2(core.int_add, nqd, nr),
                            nw,
                            builder.app2(order_laws.int_add_nonneg_add, qd, remainder_term),
                        ),
                    );
                    let e2 = builder.sym(
                        int_type,
                        s2,
                        s1,
                        builder.apps(builder.c0(order_laws.int_add_assoc), &[nq, nqd, nr]),
                    );
                    let e3 = builder.cong(
                        int_type,
                        int_type,
                        add_nr_r,
                        builder.app2(core.int_add, nq, nqd),
                        builder.app2(core.int_add, nqd, nq),
                        builder.app2(order_laws.int_add_comm, nq, nqd),
                    );
                    let e4 = builder.cong(
                        int_type,
                        int_type,
                        add_nr_r,
                        builder.app2(core.int_add, nqd, nq),
                        builder.app2(core.int_add, mul_q_dd, nq),
                        builder.cong(
                            int_type,
                            int_type,
                            add_nq_r,
                            nqd,
                            mul_q_dd,
                            builder.sym(
                                int_type,
                                mul_q_dd,
                                nqd,
                                builder.app2(mul_laws.int_mul_nonneg_nat, quotient, dd),
                            ),
                        ),
                    );
                    // int_succ (NonNeg dd) is definitionally NonNeg (Succ dd)
                    let e5 = builder.cong(
                        int_type,
                        int_type,
                        add_nr_r,
                        builder.app2(core.int_add, mul_q_dd, nq),
                        builder.app2(core.int_mul, nq, nsdd),
                        builder.sym(
                            int_type,
                            builder.app2(core.int_mul, nq, nsdd),
                            builder.app2(core.int_add, mul_q_dd, nq),
                            builder.app2(mul_laws.int_mul_succ_right, nq, ndd),
                        ),
                    );
                    let e6 = nonneg_div_rem_int(
                        builder,
                        core,
                        order_laws,
                        mul_laws,
                        div_ops,
                        nat_div_rem_spec,
                        dividend,
                        sdd,
                    );
                    let eq = builder.trans_chain(
                        int_type,
                        lhs,
                        &[(s1, e1), (s2, e2), (s3, e3), (s4, e4), (s5, e5), (na, e6)],
                    );
                    builder.ascribe(
                        builder.app2(core.int_le, nq, na),
                        builder.pair(sum_term, eq),
                    )
                })
            })
        },
    )?;

    // 12. int_quot_le_dividend : Π(a b : Int). int_le int_zero a -> int_lt int_zero b -> int_le (int_quot a b) a
    #[rustfmt::skip]
    let int_quot_le_dividend = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.arrow(
                        builder.app2(core.int_le, int_zero_term, dividend),
                        builder.arrow(
                            builder.app2(core.int_lt, int_zero_term, bb),
                            builder.app2(core.int_le, builder.app2(div_ops.int_quot, dividend, bb), dividend),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive_a = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.arrow(
                            builder.app2(core.int_le, int_zero_term, value_term),
                            builder.arrow(
                                builder.app2(core.int_lt, int_zero_term, bb1),
                                builder.app2(core.int_le, builder.app2(div_ops.int_quot, value_term, bb1), value_term),
                            ),
                        )
                    });
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.lam("_ha", builder.app2(core.int_le, int_zero_term, builder.app1(core.int_nonneg, na)), |builder| {
                            let na = builder.var("na");
                            let bb2 = builder.shift(bb1, 0, 1);
                            let motive_b = builder.lam("y", int_type, |builder| {
                                let right_term = builder.var("y");
                                let na1 = builder.shift(na, 0, 1);
                                let int_zero_term = builder.c0(core.int_zero);
                                let nna = builder.app1(core.int_nonneg, na1);
                                builder.arrow(
                                    builder.app2(core.int_lt, int_zero_term, right_term),
                                    builder.app2(core.int_le, builder.app2(div_ops.int_quot, nna, right_term), nna),
                                )
                            });
                            let b_nonneg = builder.lam("nb", nat_type, |builder| {
                                let na1 = builder.shift(na, 0, 1);
                                let nb = builder.var("nb");
                                let motive_nb = builder.lam("k", nat_type, |builder| {
                                    let step_nat = builder.var("k");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let int_zero_term = builder.c0(core.int_zero);
                                    let nna = builder.app1(core.int_nonneg, na2);
                                    let nk = builder.app1(core.int_nonneg, step_nat);
                                    builder.arrow(
                                        builder.app2(core.int_lt, int_zero_term, nk),
                                        builder.app2(
                                            core.int_le,
                                            builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, na2, step_nat)),
                                            nna,
                                        ),
                                    )
                                });
                                let nb_z = builder.lam(
                                    "hb",
                                    builder.app2(core.int_lt, builder.c0(core.int_zero), builder.c0(core.int_zero)),
                                    |builder| {
                                        let na2 = builder.shift(na1, 0, 1);
                                        let hb = builder.var("hb");
                                        let absurd = builder.app2(order_laws.int_lt_irrefl, builder.c0(core.int_zero), hb);
                                        let target = builder.app2(
                                            core.int_le,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(div_ops.nat_div, na2, builder.c0(core.nat_zero)),
                                            ),
                                            builder.app1(core.int_nonneg, na2),
                                        );
                                        builder.empty_elim(target, absurd)
                                    },
                                );
                                let nb_s = builder.lam("dd", nat_type, |builder| {
                                    let dd = builder.var("dd");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let ih_ty = builder.arrow(
                                        builder.app2(
                                            core.int_lt,
                                            builder.c0(core.int_zero),
                                            builder.app1(core.int_nonneg, dd),
                                        ),
                                        builder.app2(
                                            core.int_le,
                                            builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, na2, dd)),
                                            builder.app1(core.int_nonneg, na2),
                                        ),
                                    );
                                    builder.lam("_ih", ih_ty, |builder| {
                                        let dd = builder.var("dd");
                                        let hb_ty = builder.app2(
                                            core.int_lt,
                                            builder.c0(core.int_zero),
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, dd)),
                                        );
                                        builder.lam("_hb", hb_ty, |builder| {
                                            let dd = builder.var("dd");
                                            let na4 = builder.shift(na1, 0, 3);
                                            builder.app2(nat_div_le_dividend, na4, dd)
                                        })
                                    })
                                });
                                builder.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                            });
                            let b_negsucc = builder.lam("nb", nat_type, |builder| {
                                let na1 = builder.shift(na, 0, 1);
                                let nb = builder.var("nb");
                                let int_zero_term = builder.c0(core.int_zero);
                                let h_ty = builder.app2(core.int_lt, int_zero_term, builder.app1(core.int_negsucc, nb));
                                builder.lam("hb", h_ty, |builder| {
                                    let nb = builder.var("nb");
                                    let hb = builder.var("hb");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let int_zero_term = builder.c0(core.int_zero);
                                    let nnb = builder.app1(core.int_negsucc, nb);
                                    let le_z = builder.apps(builder.c0(order_laws.int_lt_to_le), &[int_zero_term, nnb, hb]);
                                    let absurd = zero_le_negsucc_absurd(builder, core, order_laws, nb, le_z);
                                    let nna = builder.app1(core.int_nonneg, na2);
                                    let target =
                                        builder.app2(core.int_le, builder.app2(div_ops.int_quot, nna, nnb), nna);
                                    builder.empty_elim(target, absurd)
                                })
                            });
                            builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb2])
                        })
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.lam("ha", builder.app2(core.int_le, int_zero_term, builder.app1(core.int_negsucc, na)), |builder| {
                            let bb2 = builder.shift(bb1, 0, 1);
                            builder.lam("_hb", builder.app2(core.int_lt, int_zero_term, bb2), |builder| {
                                let na = builder.var("na");
                                let ha = builder.var("ha");
                                let bb3 = builder.shift(bb1, 0, 2);
                                let absurd = zero_le_negsucc_absurd(builder, core, order_laws, na, ha);
                                let nna = builder.app1(core.int_negsucc, na);
                                let target = builder.app2(core.int_le, builder.app2(div_ops.int_quot, nna, bb3), nna);
                                builder.empty_elim(target, absurd)
                            })
                        })
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // 13. int_quot_lt_dividend : Π(a b : Int). int_lt int_zero a -> int_lt int_one b -> int_lt (int_quot a b) a
    #[rustfmt::skip]
    let int_quot_lt_dividend = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_lt, builder.c0(core.int_zero), dividend),
                        builder.arrow(
                            builder.app2(core.int_lt, builder.c0(core.int_one), bb),
                            builder.app2(core.int_lt, builder.app2(div_ops.int_quot, dividend, bb), dividend),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive_a = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.arrow(
                            builder.app2(core.int_lt, builder.c0(core.int_zero), value_term),
                            builder.arrow(
                                builder.app2(core.int_lt, builder.c0(core.int_one), bb1),
                                builder.app2(core.int_lt, builder.app2(div_ops.int_quot, value_term, bb1), value_term),
                            ),
                        )
                    });
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let motive_na = builder.lam("k", nat_type, |builder| {
                            let step_nat = builder.var("k");
                            let bb2 = builder.shift(bb1, 0, 1);
                            let nk = builder.app1(core.int_nonneg, step_nat);
                            builder.arrow(
                                builder.app2(core.int_lt, builder.c0(core.int_zero), nk),
                                builder.arrow(
                                    builder.app2(core.int_lt, builder.c0(core.int_one), bb2),
                                    builder.app2(core.int_lt, builder.app2(div_ops.int_quot, nk, bb2), nk),
                                ),
                            )
                        });
                        let na_z = builder.lam("ha", builder.app2(core.int_lt, builder.c0(core.int_zero), builder.c0(core.int_zero)), |builder| {
                            let bb2 = builder.shift(bb1, 0, 1);
                            builder.lam("_hb", builder.app2(core.int_lt, builder.c0(core.int_one), bb2), |builder| {
                                let ha = builder.var("ha");
                                let bb3 = builder.shift(bb1, 0, 2);
                                let int_zero_term = builder.c0(core.int_zero);
                                let absurd = builder.app2(order_laws.int_lt_irrefl, int_zero_term, ha);
                                builder.empty_elim(builder.app2(core.int_lt, builder.app2(div_ops.int_quot, int_zero_term, bb3), int_zero_term), absurd)
                            })
                        });
                        let na_s = builder.lam("a0", nat_type, |builder| {
                            let a0 = builder.var("a0");
                            let bb2 = builder.shift(bb1, 0, 1);
                            let ih_ty = builder.arrow(
                                builder.app2(core.int_lt, builder.c0(core.int_zero), builder.app1(core.int_nonneg, a0)),
                                builder.arrow(
                                    builder.app2(core.int_lt, builder.c0(core.int_one), bb2),
                                    builder.app2(
                                        core.int_lt,
                                        builder.app2(div_ops.int_quot, builder.app1(core.int_nonneg, a0), bb2),
                                        builder.app1(core.int_nonneg, a0),
                                    ),
                                ),
                            );
                            builder.lam("_ih", ih_ty, |builder| {
                                let a0 = builder.var("a0");
                                let bb3 = builder.shift(bb1, 0, 2);
                                let sa0 = builder.app1(core.nat_succ, a0);
                                let nsa0 = builder.app1(core.int_nonneg, sa0);
                                builder.lam("_ha", builder.app2(core.int_lt, builder.c0(core.int_zero), nsa0), |builder| {
                                    let a0 = builder.var("a0");
                                    let bb4 = builder.shift(bb3, 0, 1);
                                    let motive_b = builder.lam("y", int_type, |builder| {
                                        let right_term = builder.var("y");
                                        let a01 = builder.shift(a0, 0, 1);
                                        let nsa0 = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, a01));
                                        builder.arrow(
                                            builder.app2(core.int_lt, builder.c0(core.int_one), right_term),
                                            builder.app2(core.int_lt, builder.app2(div_ops.int_quot, nsa0, right_term), nsa0),
                                        )
                                    });
                                    let b_nonneg = builder.lam("nb", nat_type, |builder| {
                                        let a01 = builder.shift(a0, 0, 1);
                                        let nb = builder.var("nb");
                                        let motive_nb = builder.lam("m", nat_type, |builder| {
                                            let magnitude = builder.var("m");
                                            let a02 = builder.shift(a01, 0, 1);
                                            let sa0 = builder.app1(core.nat_succ, a02);
                                            let nsa0 = builder.app1(core.int_nonneg, sa0);
                                            builder.arrow(
                                                builder.app2(core.int_lt, builder.c0(core.int_one), builder.app1(core.int_nonneg, magnitude)),
                                                builder.app2(
                                                    core.int_lt,
                                                    builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, sa0, magnitude)),
                                                    nsa0,
                                                ),
                                            )
                                        });
                                        let nb_0 = builder.lam(
                                            "hb",
                                            builder.app2(core.int_lt, builder.c0(core.int_one), builder.c0(core.int_zero)),
                                            |builder| {
                                                let hb = builder.var("hb");
                                                let a02 = builder.shift(a01, 0, 1);
                                                let int_zero_term = builder.c0(core.int_zero);
                                                let one = builder.c0(core.int_one);
                                                // 0 <= 1 and 1 < 0 -> 0 < 0
                                                let le_01 = zero_le_nonneg(
                                                    builder,
                                                    core,
                                                    order_laws,
                                                    builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                                                );
                                                let lt_00 = builder.apps(builder.c0(order_laws.int_le_lt_trans), &[int_zero_term, one, int_zero_term, le_01, hb]);
                                                let absurd = builder.app2(order_laws.int_lt_irrefl, int_zero_term, lt_00);
                                                let sa0 = builder.app1(core.nat_succ, a02);
                                                let target = builder.app2(
                                                    core.int_lt,
                                                    builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, sa0, builder.c0(core.nat_zero))),
                                                    builder.app1(core.int_nonneg, sa0),
                                                );
                                                builder.empty_elim(target, absurd)
                                            },
                                        );
                                        let nb_s = builder.lam("m1", nat_type, |builder| {
                                            let m1 = builder.var("m1");
                                            let a02 = builder.shift(a01, 0, 1);
                                            let sa0 = builder.app1(core.nat_succ, a02);
                                            let nsa0 = builder.app1(core.int_nonneg, sa0);
                                            let ih1_ty = builder.arrow(
                                                builder.app2(core.int_lt, builder.c0(core.int_one), builder.app1(core.int_nonneg, m1)),
                                                builder.app2(
                                                    core.int_lt,
                                                    builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, sa0, m1)),
                                                    nsa0,
                                                ),
                                            );
                                            builder.lam("_ih1", ih1_ty, |builder| {
                                                let m1 = builder.var("m1");
                                                let a03 = builder.shift(a01, 0, 2);
                                                let motive_m1 = builder.lam("dd", nat_type, |builder| {
                                                    let dd = builder.var("dd");
                                                    let a04 = builder.shift(a03, 0, 1);
                                                    let sa0 = builder.app1(core.nat_succ, a04);
                                                    let nsa0 = builder.app1(core.int_nonneg, sa0);
                                                    let sdd = builder.app1(core.nat_succ, dd);
                                                    builder.arrow(
                                                        builder.app2(core.int_lt, builder.c0(core.int_one), builder.app1(core.int_nonneg, sdd)),
                                                        builder.app2(
                                                            core.int_lt,
                                                            builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, sa0, sdd)),
                                                            nsa0,
                                                        ),
                                                    )
                                                });
                                                let m1_0 = builder.lam(
                                                    "hb",
                                                    builder.app2(core.int_lt, builder.c0(core.int_one), builder.c0(core.int_one)),
                                                    |builder| {
                                                        let hb = builder.var("hb");
                                                        let a04 = builder.shift(a03, 0, 1);
                                                        let absurd = builder.app2(order_laws.int_lt_irrefl, builder.c0(core.int_one), hb);
                                                        let sa0 = builder.app1(core.nat_succ, a04);
                                                        let target = builder.app2(
                                                            core.int_lt,
                                                            builder.app1(
                                                                core.int_nonneg,
                                                                builder.app2(div_ops.nat_div, sa0, builder.app1(core.nat_succ, builder.c0(core.nat_zero))),
                                                            ),
                                                            builder.app1(core.int_nonneg, sa0),
                                                        );
                                                        builder.empty_elim(target, absurd)
                                                    },
                                                );
                                                let m1_s = builder.lam("d2", nat_type, |builder| {
                                                    let d2 = builder.var("d2");
                                                    let a04 = builder.shift(a03, 0, 1);
                                                    let sa0 = builder.app1(core.nat_succ, a04);
                                                    let nsa0 = builder.app1(core.int_nonneg, sa0);
                                                    let sd2 = builder.app1(core.nat_succ, d2);
                                                    let ih2_ty = builder.arrow(
                                                        builder.app2(core.int_lt, builder.c0(core.int_one), builder.app1(core.int_nonneg, sd2)),
                                                        builder.app2(
                                                            core.int_lt,
                                                            builder.app1(core.int_nonneg, builder.app2(div_ops.nat_div, sa0, sd2)),
                                                            nsa0,
                                                        ),
                                                    );
                                                    builder.lam("_ih2", ih2_ty, |builder| {
                                                        let d2 = builder.var("d2");
                                                        let ssd2 = builder.app1(core.nat_succ, builder.app1(core.nat_succ, d2));
                                                        let hb_ty = builder.app2(
                                                            core.int_lt,
                                                            builder.c0(core.int_one),
                                                            builder.app1(core.int_nonneg, ssd2),
                                                        );
                                                        builder.lam("_hb", hb_ty, |builder| {
                                                            // Main case: a = Succ a0, b = Succ (Succ d2).
                                                            // Let q = nat_div (Succ a0) (Succ (Succ d2)), r = nat_rem ...
                                                            // Case split on q:
                                                            // - q = 0: 0 < Succ a0 via witness a0!
                                                            // - q = Succ q0: q*(2 + d2) + r = (q + 1) + (q0 + q*d2 + r) = Succ a0!
                                                            let d2 = builder.var("d2");
                                                            let a06 = builder.shift(a03, 0, 3);
                                                            let sa0 = builder.app1(core.nat_succ, a06);
                                                            let nsa0 = builder.app1(core.int_nonneg, sa0);
                                                            let sd2 = builder.app1(core.nat_succ, d2);
                                                            let ssd2 = builder.app1(core.nat_succ, sd2);
                                                            let q_val = builder.app2(div_ops.nat_div, sa0, ssd2);
                                                            let r_val = builder.app2(div_ops.nat_rem, sa0, ssd2);
                                                            let eq_base = nonneg_div_rem_int(
                                                                builder,
                                                                core,
                                                                order_laws,
                                                                mul_laws,
                                                                div_ops,
                                                                nat_div_rem_spec,
                                                                sa0,
                                                                ssd2,
                                                            );
                                                            let q_motive = builder.lam("qv", nat_type, |builder| {
                                                                let qv = builder.var("qv");
                                                                let nsa0_1 = builder.shift(nsa0, 0, 1);
                                                                let ssd2_1 = builder.shift(ssd2, 0, 1);
                                                                let r_1 = builder.shift(r_val, 0, 1);
                                                                let eq_ty = builder.id(
                                                                    int_type,
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.app2(
                                                                            core.int_mul,
                                                                            builder.app1(core.int_nonneg, qv),
                                                                            builder.app1(core.int_nonneg, ssd2_1),
                                                                        ),
                                                                        builder.app1(core.int_nonneg, r_1),
                                                                    ),
                                                                    nsa0_1,
                                                                );
                                                                builder.arrow(
                                                                    eq_ty,
                                                                    builder.app2(core.int_lt, builder.app1(core.int_nonneg, qv), nsa0_1),
                                                                )
                                                            });
                                    let q_z = builder.lam(
                                        "_eq",
                                                                builder.id(
                                                                    int_type,
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.app2(
                                                                            core.int_mul,
                                                                            builder.c0(core.int_zero),
                                                                            builder.app1(core.int_nonneg, ssd2),
                                                                        ),
                                                                        builder.app1(core.int_nonneg, r_val),
                                                                    ),
                                                                    nsa0,
                                                                ),
                                                                |builder| {
                                                                    let a07 = builder.shift(a06, 0, 1);
                                                                    let int_zero_term = builder.c0(core.int_zero);
                                                                    let one = builder.c0(core.int_one);
                                                                    let na0 = builder.app1(core.int_nonneg, a07);
                                                                    let nsa0 = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, a07));
                                                                    let lhs = builder.app2(core.int_add, builder.app2(core.int_add, int_zero_term, one), na0);
                                                                    let s1 = builder.app2(core.int_add, one, na0);
                                                                    let add_na0_r = builder.lam("_x", int_type, |builder| {
                                                                        builder.app2(core.int_add, builder.var("_x"), builder.shift(na0, 0, 1))
                                                                    });
                                                                    let e1 = builder.cong(
                                                                        int_type,
                                                                        int_type,
                                                                        add_na0_r,
                                                                        builder.app2(core.int_add, int_zero_term, one),
                                                                        one,
                                                                        builder.app1(order_laws.int_add_zero_left, one),
                                                                    );
                                                                    let e2 = builder.app2(
                                                                        order_laws.int_add_nonneg_add,
                                                                        builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                                                                        a07,
                                                                    );
                                                                    let eq = builder.trans(int_type, lhs, s1, nsa0, e1, e2);
                                                                    builder.ascribe(builder.app2(core.int_lt, int_zero_term, nsa0), builder.pair(a07, eq))
                                                                },
                                                            );
                                                            let q_s = builder.lam("q0", nat_type, |builder| {
                                                                let q0 = builder.var("q0");
                                                                let nsa0_1 = builder.shift(nsa0, 0, 1);
                                                                let ssd2_1 = builder.shift(ssd2, 0, 1);
                                                                let r_1 = builder.shift(r_val, 0, 1);
                                                                let ih_ty = builder.arrow(
                                                                    builder.id(
                                                                        int_type,
                                                                        builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(
                                                                                core.int_mul,
                                                                                builder.app1(core.int_nonneg, q0),
                                                                                builder.app1(core.int_nonneg, ssd2_1),
                                                                            ),
                                                                            builder.app1(core.int_nonneg, r_1),
                                                                        ),
                                                                        nsa0_1,
                                                                    ),
                                                                    builder.app2(core.int_lt, builder.app1(core.int_nonneg, q0), nsa0_1),
                                                                );
                                                                builder.lam("_ihq", ih_ty, |builder| {
                                                                    let q0 = builder.var("q0");
                                                                    let sq0 = builder.app1(core.nat_succ, q0);
                                                                    let nsq0 = builder.app1(core.int_nonneg, sq0);
                                                                    let nsa0_2 = builder.shift(nsa0, 0, 2);
                                                                    let ssd2_2 = builder.shift(ssd2, 0, 2);
                                                                    let r_2 = builder.shift(r_val, 0, 2);
                                                                    let heq_ty = builder.id(
                                                                        int_type,
                                                                        builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(
                                                                                core.int_mul,
                                                                                nsq0,
                                                                                builder.app1(core.int_nonneg, ssd2_2),
                                                                            ),
                                                                            builder.app1(core.int_nonneg, r_2),
                                                                        ),
                                                                        nsa0_2,
                                                                    );
                                                                    builder.lam("heq", heq_ty, |builder| {
                                                                        // Goal: int_lt (NonNeg (Succ q0)) (NonNeg (Succ a0))
                                                                        // i.e. Σ w. (nsq0 + 1) + NonNeg w = nsa0
                                                                        // Choose w = q0 + (sq0 * d2 + r)
                                                                        let q0 = builder.var("q0");
                                                                        let heq = builder.var("heq");
                                                                        let d2_3 = builder.shift(d2, 0, 3);
                                                                        let r_3 = builder.shift(r_val, 0, 3);
                                                                        let nsa0_3 = builder.shift(nsa0, 0, 3);
                                                                        let sq0 = builder.app1(core.nat_succ, q0);
                                                                        let nq0 = builder.app1(core.int_nonneg, q0);
                                                                        let nsq0 = builder.app1(core.int_nonneg, sq0);
                                                                        let nd2 = builder.app1(core.int_nonneg, d2_3);
                                                                        let nsd2 = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, d2_3));
                                                                        let nssd2 = builder.app1(
                                                                            core.int_nonneg,
                                                                            builder.app1(core.nat_succ, builder.app1(core.nat_succ, d2_3)),
                                                                        );
                                                                        let nr = builder.app1(core.int_nonneg, r_3);
                                                                        let one = builder.c0(core.int_one);
                                                                        let qd = builder.app2(core.nat_mul, sq0, d2_3);
                                                                        let nqd = builder.app1(core.int_nonneg, qd);
                                                                        let qd_r = builder.app2(core.nat_add, qd, r_3);
                                                                        let nqd_r = builder.app1(core.int_nonneg, qd_r);
                                                                        let sum_term = builder.app2(core.nat_add, q0, qd_r);
                                                                        let nw = builder.app1(core.int_nonneg, sum_term);
                                                                        let q_plus_1 = builder.app2(core.int_add, nsq0, one);
                                                                        let lhs = builder.app2(core.int_add, q_plus_1, nw);
                                                                        // Step 1: (nsq0 + 1) + NonNeg (q0 + (qd + r))
                                                                        //       = (nsq0 + 1) + (nq0 + nqd_r)
                                                                        let s1 = builder.app2(core.int_add, q_plus_1, builder.app2(core.int_add, nq0, nqd_r));
                                                                        // Step 2: = ((nsq0 + 1) + nq0) + nqd_r
                                                                        let s2 = builder.app2(core.int_add, builder.app2(core.int_add, q_plus_1, nq0), nqd_r);
                                                                        // Step 3: = (nsq0 + (1 + nq0)) + nqd_r
                                                                        let s3 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, nsq0, builder.app2(core.int_add, one, nq0)),
                                                                            nqd_r,
                                                                        );
                                                                        // Step 4: = (nsq0 + nsq0) + nqd_r
                                                                        let s4 = builder.app2(core.int_add, builder.app2(core.int_add, nsq0, nsq0), nqd_r);
                                                                        // Step 5: = (nsq0 + nsq0) + (nqd + nr)
                                                                        let s5 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, nsq0, nsq0),
                                                                            builder.app2(core.int_add, nqd, nr),
                                                                        );
                                                                        // Step 6: = ((nsq0 + nsq0) + nqd) + nr
                                                                        let s6 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, nsq0, nsq0), nqd),
                                                                            nr,
                                                                        );
                                                                        // Step 7: = (nqd + (nsq0 + nsq0)) + nr
                                                                        let s7 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, nqd, builder.app2(core.int_add, nsq0, nsq0)),
                                                                            nr,
                                                                        );
                                                                        // Step 8: = ((nqd + nsq0) + nsq0) + nr
                                                                        let s8 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, nqd, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 9: = ((mul nsq0 nd2 + nsq0) + nsq0) + nr
                                                                        let mul_d2 = builder.app2(core.int_mul, nsq0, nd2);
                                                                        let s9 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, mul_d2, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 10: = (mul nsq0 nsd2 + nsq0) + nr
                                                                        let mul_sd2 = builder.app2(core.int_mul, nsq0, nsd2);
                                                                        let s10 = builder.app2(
                                                                            core.int_add,
                                                                            builder.app2(core.int_add, mul_sd2, nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 11: = mul nsq0 nssd2 + nr
                                                                        let s11 = builder.app2(core.int_add, builder.app2(core.int_mul, nsq0, nssd2), nr);
                                                                        let add_qp1 = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(core.int_add, builder.shift(q_plus_1, 0, 1), builder.var("_z"))
                                                                        });
                                                                        let add_nqdr_r = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(core.int_add, builder.var("_z"), builder.shift(nqd_r, 0, 1))
                                                                        });
                                                                        let add_nsq0_l = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(core.int_add, builder.shift(nsq0, 0, 1), builder.var("_z"))
                                                                        });
                                                                        let add_qq = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(
                                                                                core.int_add,
                                                                                builder.shift(builder.app2(core.int_add, nsq0, nsq0), 0, 1),
                                                                                builder.var("_z"),
                                                                            )
                                                                        });
                                                                        let add_nr_r = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(core.int_add, builder.var("_z"), builder.shift(nr, 0, 1))
                                                                        });
                                                                        let add_nsq0_r = builder.lam("_z", int_type, |builder| {
                                                                            builder.app2(core.int_add, builder.var("_z"), builder.shift(nsq0, 0, 1))
                                                                        });
                                                                        let e1 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_qp1,
                                                                            nw,
                                                                            builder.app2(core.int_add, nq0, nqd_r),
                                                                            builder.sym(
                                                                                int_type,
                                                                                builder.app2(core.int_add, nq0, nqd_r),
                                                                                nw,
                                                                                builder.app2(order_laws.int_add_nonneg_add, q0, qd_r),
                                                                            ),
                                                                        );
                                                                        let e2 = builder.sym(
                                                                            int_type,
                                                                            s2,
                                                                            s1,
                                                                            builder.apps(builder.c0(order_laws.int_add_assoc), &[q_plus_1, nq0, nqd_r]),
                                                                        );
                                                                        let e3 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nqdr_r,
                                                                            builder.app2(core.int_add, q_plus_1, nq0),
                                                                            builder.app2(core.int_add, nsq0, builder.app2(core.int_add, one, nq0)),
                                                                            builder.apps(builder.c0(order_laws.int_add_assoc), &[nsq0, one, nq0]),
                                                                        );
                                                                        let one_plus_q0 = builder.app2(
                                                                            order_laws.int_add_nonneg_add,
                                                                            builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                                                                            q0,
                                                                        );
                                                                        let e4 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nqdr_r,
                                                                            builder.app2(core.int_add, nsq0, builder.app2(core.int_add, one, nq0)),
                                                                            builder.app2(core.int_add, nsq0, nsq0),
                                                                            builder.cong(
                                                                                int_type,
                                                                                int_type,
                                                                                add_nsq0_l,
                                                                                builder.app2(core.int_add, one, nq0),
                                                                                nsq0,
                                                                                one_plus_q0,
                                                                            ),
                                                                        );
                                                                        let e5 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_qq,
                                                                            nqd_r,
                                                                            builder.app2(core.int_add, nqd, nr),
                                                                            builder.sym(
                                                                                int_type,
                                                                                builder.app2(core.int_add, nqd, nr),
                                                                                nqd_r,
                                                                                builder.app2(order_laws.int_add_nonneg_add, qd, r_3),
                                                                            ),
                                                                        );
                                                                        let e6 = builder.sym(
                                                                            int_type,
                                                                            s6,
                                                                            s5,
                                                                            builder.apps(
                                                                                builder.c0(order_laws.int_add_assoc),
                                                                                &[builder.app2(core.int_add, nsq0, nsq0), nqd, nr],
                                                                            ),
                                                                        );
                                                                        let e7 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nr_r,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, nsq0, nsq0), nqd),
                                                                            builder.app2(core.int_add, nqd, builder.app2(core.int_add, nsq0, nsq0)),
                                                                            builder.app2(order_laws.int_add_comm, builder.app2(core.int_add, nsq0, nsq0), nqd),
                                                                        );
                                                                        let e8 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nr_r,
                                                                            builder.app2(core.int_add, nqd, builder.app2(core.int_add, nsq0, nsq0)),
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, nqd, nsq0), nsq0),
                                                                            builder.sym(
                                                                                int_type,
                                                                                builder.app2(core.int_add, builder.app2(core.int_add, nqd, nsq0), nsq0),
                                                                                builder.app2(core.int_add, nqd, builder.app2(core.int_add, nsq0, nsq0)),
                                                                                builder.apps(builder.c0(order_laws.int_add_assoc), &[nqd, nsq0, nsq0]),
                                                                            ),
                                                                        );
                                                                        let e9 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nr_r,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, nqd, nsq0), nsq0),
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, mul_d2, nsq0), nsq0),
                                                                            builder.cong(
                                                                                int_type,
                                                                                int_type,
                                                                                add_nsq0_r,
                                                                                builder.app2(core.int_add, nqd, nsq0),
                                                                                builder.app2(core.int_add, mul_d2, nsq0),
                                                                                builder.cong(
                                                                                    int_type,
                                                                                    int_type,
                                                                                    add_nsq0_r,
                                                                                    nqd,
                                                                                    mul_d2,
                                                                                    builder.sym(
                                                                                        int_type,
                                                                                        mul_d2,
                                                                                        nqd,
                                                                                        builder.app2(mul_laws.int_mul_nonneg_nat, sq0, d2_3),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e10 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nr_r,
                                                                            builder.app2(core.int_add, builder.app2(core.int_add, mul_d2, nsq0), nsq0),
                                                                            builder.app2(core.int_add, mul_sd2, nsq0),
                                                                            builder.cong(
                                                                                int_type,
                                                                                int_type,
                                                                                add_nsq0_r,
                                                                                builder.app2(core.int_add, mul_d2, nsq0),
                                                                                mul_sd2,
                                                                                builder.sym(
                                                                                    int_type,
                                                                                    mul_sd2,
                                                                                    builder.app2(core.int_add, mul_d2, nsq0),
                                                                                    builder.app2(mul_laws.int_mul_succ_right, nsq0, nd2),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e11 = builder.cong(
                                                                            int_type,
                                                                            int_type,
                                                                            add_nr_r,
                                                                            builder.app2(core.int_add, mul_sd2, nsq0),
                                                                            builder.app2(core.int_mul, nsq0, nssd2),
                                                                            builder.sym(
                                                                                int_type,
                                                                                builder.app2(core.int_mul, nsq0, nssd2),
                                                                                builder.app2(core.int_add, mul_sd2, nsq0),
                                                                                builder.app2(mul_laws.int_mul_succ_right, nsq0, nsd2),
                                                                            ),
                                                                        );
                                                                        let eq = builder.trans_chain(
                                                                            int_type,
                                                                            lhs,
                                                                            &[
                                                                                (s1, e1),
                                                                                (s2, e2),
                                                                                (s3, e3),
                                                                                (s4, e4),
                                                                                (s5, e5),
                                                                                (s6, e6),
                                                                                (s7, e7),
                                                                                (s8, e8),
                                                                                (s9, e9),
                                                                                (s10, e10),
                                                                                (s11, e11),
                                                                                (nsa0_3, heq),
                                                                            ],
                                                                        );
                                                                        builder.ascribe(builder.app2(core.int_lt, nsq0, nsa0_3), builder.pair(sum_term, eq))
                                                                    })
                                                                })
                                                            });
                                                            let fn_q = builder.apps(nrec, &[q_motive, q_z, q_s, q_val]);
                                                            builder.apps(fn_q, &[eq_base])
                                                        })
                                                    })
                                                });
                                                builder.apps(nrec, &[motive_m1, m1_0, m1_s, m1])
                                            })
                                        });
                                        builder.apps(nrec, &[motive_nb, nb_0, nb_s, nb])
                                    });
                                    let b_negsucc = builder.lam("nb", nat_type, |builder| {
                                        let a01 = builder.shift(a0, 0, 1);
                                        let nb = builder.var("nb");
                                        let nnb = builder.app1(core.int_negsucc, nb);
                                        builder.lam("hb", builder.app2(core.int_lt, builder.c0(core.int_one), nnb), |builder| {
                                            let nb = builder.var("nb");
                                            let hb = builder.var("hb");
                                            let a02 = builder.shift(a01, 0, 1);
                                            let int_zero_term = builder.c0(core.int_zero);
                                            let one = builder.c0(core.int_one);
                                            let nnb = builder.app1(core.int_negsucc, nb);
                                            let le_01 = zero_le_nonneg(
                                                builder,
                                                core,
                                                order_laws,
                                                builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                                            );
                                            let lt_0 = builder.apps(builder.c0(order_laws.int_le_lt_trans), &[int_zero_term, one, nnb, le_01, hb]);
                                            let le_0 = builder.apps(builder.c0(order_laws.int_lt_to_le), &[int_zero_term, nnb, lt_0]);
                                            let absurd = zero_le_negsucc_absurd(builder, core, order_laws, nb, le_0);
                                            let nsa0 = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, a02));
                                            builder.empty_elim(builder.app2(core.int_lt, builder.app2(div_ops.int_quot, nsa0, nnb), nsa0), absurd)
                                        })
                                    });
                                    builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb4])
                                })
                            })
                        });
                        builder.apps(nrec, &[motive_na, na_z, na_s, na])
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let nna = builder.app1(core.int_negsucc, na);
                        builder.lam("ha", builder.app2(core.int_lt, builder.c0(core.int_zero), nna), |builder| {
                            let bb2 = builder.shift(bb1, 0, 1);
                            builder.lam("_hb", builder.app2(core.int_lt, builder.c0(core.int_one), bb2), |builder| {
                                let na = builder.var("na");
                                let ha = builder.var("ha");
                                let bb3 = builder.shift(bb1, 0, 2);
                                let int_zero_term = builder.c0(core.int_zero);
                                let nna = builder.app1(core.int_negsucc, na);
                                let le_0 = builder.apps(builder.c0(order_laws.int_lt_to_le), &[int_zero_term, nna, ha]);
                                let absurd = zero_le_negsucc_absurd(builder, core, order_laws, na, le_0);
                                builder.empty_elim(builder.app2(core.int_lt, builder.app2(div_ops.int_quot, nna, bb3), nna), absurd)
                            })
                        })
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;
    Some(DivCoreRemLaws {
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
    })
}
