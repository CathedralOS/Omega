// Emits remainder `< |b|` bounds, negative-divisor remainder invariance, and
// non-strict quotient interval bounds (`DivBoundLaws`).

use super::core_rem::DivCoreRemLaws;
use super::*;

pub(super) struct DivBoundLaws {
    pub(super) int_div_bound_nonneg: u32,
    pub(super) int_div_bound_nonpos: u32,
    pub(super) nat_rem_lt: u32,          // `0 < d -> nat_rem a d < d`.
    pub(super) int_rem_lt_pos: u32,      // `0 < b -> int_rem a b < b`.
    pub(super) int_rem_gt_neg_pos: u32,  // `0 < b -> -b < int_rem a b`.
    pub(super) int_rem_neg_divisor: u32, // `int_rem a (-b) = int_rem a b`.
    pub(super) int_quot_bound_pos_upper: u32,
    pub(super) int_quot_bound_pos_lower: u32,
    pub(super) int_quot_bound_neg_upper: u32,
    pub(super) int_quot_bound_neg_lower: u32,
}

pub(super) fn emit_bound_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
    cr: &DivCoreRemLaws,
) -> Option<DivBoundLaws> {
    let DivCoreRemLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        ..
    } = *cr;
    // 14. int_div_bound_nonneg : Π(a b : Int). int_le int_zero a -> int_le (int_mul (int_quot a b) b) a
    let int_div_bound_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_le, builder.c0(core.int_zero), dividend),
                        builder.app2(
                            core.int_le,
                            builder.app2(
                                core.int_mul,
                                builder.app2(div_ops.int_quot, dividend, bb),
                                bb,
                            ),
                            dividend,
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.lam(
                        "ha",
                        builder.app2(core.int_le, int_zero_term, dividend),
                        |builder| {
                            let dividend = builder.var("a");
                            let bb = builder.var("b");
                            let ha = builder.var("ha");
                            let int_zero_term = builder.c0(core.int_zero);
                            let remainder = builder.app2(div_ops.int_rem, dividend, bb);
                            let qb = builder.app2(
                                core.int_mul,
                                builder.app2(div_ops.int_quot, dividend, bb),
                                bb,
                            );
                            let h_rem =
                                builder.apps(builder.c0(int_rem_nonneg), &[dividend, bb, ha]);
                            let witness = builder.fst(h_rem);
                            let eq_z_w = builder.snd(h_rem);
                            let nw = builder.app1(core.int_nonneg, witness);
                            let nw_eq_rem = builder.trans(
                                int_type,
                                nw,
                                builder.app2(core.int_add, int_zero_term, nw),
                                remainder,
                                builder.sym(
                                    int_type,
                                    builder.app2(core.int_add, int_zero_term, nw),
                                    nw,
                                    builder.app1(order_laws.int_add_zero_left, nw),
                                ),
                                eq_z_w,
                            );
                            let add_qb = builder.lam("_x", int_type, |builder| {
                                builder.app2(
                                    core.int_add,
                                    builder.shift(qb, 0, 1),
                                    builder.var("_x"),
                                )
                            });
                            let e1 =
                                builder.cong(int_type, int_type, add_qb, nw, remainder, nw_eq_rem);
                            let e2 = builder.app2(int_quot_rem_eq, dividend, bb);
                            let eq = builder.trans(
                                int_type,
                                builder.app2(core.int_add, qb, nw),
                                builder.app2(core.int_add, qb, remainder),
                                dividend,
                                e1,
                                e2,
                            );
                            builder.ascribe(
                                builder.app2(core.int_le, qb, dividend),
                                builder.pair(witness, eq),
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 15. int_div_bound_nonpos : Π(a b : Int). int_le a int_zero -> int_le a (int_mul (int_quot a b) b)
    let int_div_bound_nonpos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_le, dividend, builder.c0(core.int_zero)),
                        builder.app2(
                            core.int_le,
                            dividend,
                            builder.app2(
                                core.int_mul,
                                builder.app2(div_ops.int_quot, dividend, bb),
                                bb,
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.lam(
                        "ha",
                        builder.app2(core.int_le, dividend, int_zero_term),
                        |builder| {
                            let dividend = builder.var("a");
                            let bb = builder.var("b");
                            let ha = builder.var("ha");
                            let int_zero_term = builder.c0(core.int_zero);
                            let remainder = builder.app2(div_ops.int_rem, dividend, bb);
                            let qb = builder.app2(
                                core.int_mul,
                                builder.app2(div_ops.int_quot, dividend, bb),
                                bb,
                            );
                            let h_rem =
                                builder.apps(builder.c0(int_rem_nonpos), &[dividend, bb, ha]);
                            let witness = builder.fst(h_rem);
                            let eq_rem_w = builder.snd(h_rem); // rem + NonNeg w = 0
                            let nw = builder.app1(core.int_nonneg, witness);
                            let lhs = builder.app2(core.int_add, dividend, nw);
                            let s1 = builder.app2(
                                core.int_add,
                                builder.app2(core.int_add, qb, remainder),
                                nw,
                            );
                            let s2 = builder.app2(
                                core.int_add,
                                qb,
                                builder.app2(core.int_add, remainder, nw),
                            );
                            let s3 = builder.app2(core.int_add, qb, int_zero_term);
                            let add_nw_r = builder.lam("_x", int_type, |builder| {
                                builder.app2(
                                    core.int_add,
                                    builder.var("_x"),
                                    builder.shift(nw, 0, 1),
                                )
                            });
                            let add_qb_l = builder.lam("_x", int_type, |builder| {
                                builder.app2(
                                    core.int_add,
                                    builder.shift(qb, 0, 1),
                                    builder.var("_x"),
                                )
                            });
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                add_nw_r,
                                dividend,
                                builder.app2(core.int_add, qb, remainder),
                                builder.sym(
                                    int_type,
                                    builder.app2(core.int_add, qb, remainder),
                                    dividend,
                                    builder.app2(int_quot_rem_eq, dividend, bb),
                                ),
                            );
                            let e2 = builder
                                .apps(builder.c0(order_laws.int_add_assoc), &[qb, remainder, nw]);
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                add_qb_l,
                                builder.app2(core.int_add, remainder, nw),
                                int_zero_term,
                                eq_rem_w,
                            );
                            let e4 = builder.app1(order_laws.int_add_zero_right, qb);
                            let eq = builder.trans_chain(
                                int_type,
                                lhs,
                                &[(s1, e1), (s2, e2), (s3, e3), (qb, e4)],
                            );
                            builder.ascribe(
                                builder.app2(core.int_le, dividend, qb),
                                builder.pair(witness, eq),
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 16. nat_rem_lt : Π(a dd : Nat). int_lt (NonNeg (nat_rem a (S dd))) (NonNeg (S dd))
    #[rustfmt::skip]
    let nat_rem_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("dd", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let sdd = builder.app1(core.nat_succ, builder.var("dd"));
                    builder.app2(
                        core.int_lt,
                        builder.app1(
                            core.int_nonneg,
                            builder.app2(div_ops.nat_rem, dividend, sdd),
                        ),
                        builder.app1(core.int_nonneg, sdd),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let zero_lt_succ = |builder: &Builder<'_>, dd: TermHandle| -> TermHandle {
                let int_zero_term = builder.c0(core.int_zero);
                let one = builder.c0(core.int_one);
                let ndd = builder.app1(core.int_nonneg, dd);
                let nsdd = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, dd));
                let add_ndd_r = builder.lam("_x", int_type, |builder| {
                    builder.app2(core.int_add, builder.var("_x"), builder.shift(ndd, 0, 1))
                });
                let e1 = builder.cong(
                    int_type,
                    int_type,
                    add_ndd_r,
                    builder.app2(core.int_add, int_zero_term, one),
                    one,
                    builder.app1(order_laws.int_add_zero_left, one),
                );
                let e2 = builder.app2(
                    order_laws.int_add_nonneg_add,
                    builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                    dd,
                );
                let eq = builder.trans(
                    int_type,
                    builder.app2(
                        core.int_add,
                        builder.app2(core.int_add, int_zero_term, one),
                        ndd,
                    ),
                    builder.app2(core.int_add, one, ndd),
                    nsdd,
                    e1,
                    e2,
                );
                builder.ascribe(
                    builder.app2(core.int_lt, int_zero_term, nsdd),
                    builder.pair(dd, eq),
                )
            };
            builder.lam("a", nat_type, |builder| {
                builder.lam("dd", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let dd = builder.var("dd");
                    let sdd = builder.app1(core.nat_succ, dd);
                    let motive = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let sdd1 = builder.shift(sdd, 0, 1);
                        builder.app2(
                            core.int_lt,
                            builder.app1(
                                core.int_nonneg,
                                builder.app2(div_ops.nat_rem, step_nat, sdd1),
                            ),
                            builder.app1(core.int_nonneg, sdd1),
                        )
                    });
                    let zero_case = zero_lt_succ(builder, dd);
                    let succ_case = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let sdd1 = builder.shift(sdd, 0, 1);
                        let ih_ty = builder.app2(
                            core.int_lt,
                            builder.app1(
                                core.int_nonneg,
                                builder.app2(div_ops.nat_rem, step_nat, sdd1),
                            ),
                            builder.app1(core.int_nonneg, sdd1),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let step_nat = builder.var("k");
                            let ih = builder.var("ih");
                            let dd2 = builder.shift(dd, 0, 2);
                            let sdd2 = builder.shift(sdd, 0, 2);
                            let remainder_term = builder.app2(div_ops.nat_rem, step_nat, sdd2);
                            let sr = builder.app1(core.nat_succ, remainder_term);
                            let eq_bool = builder.app2(cmp.nat_eq_bool, sr, sdd2);
                            let cm_n = builder.lam("_", two, |_| nat_type);
                            let case_motive = builder.lam("t", two, |builder| {
                                let tag_term = builder.var("t");
                                let eq_b = builder.shift(eq_bool, 0, 1);
                                let sr1 = builder.shift(sr, 0, 1);
                                let sdd3 = builder.shift(sdd2, 0, 1);
                                let cm1 = builder.shift(cm_n, 0, 1);
                                let remainder =
                                    builder.case_two(cm1, sr1, builder.c0(core.nat_zero), tag_term);
                                builder.arrow(
                                    builder.id(two, eq_b, tag_term),
                                    builder.app2(
                                        core.int_lt,
                                        builder.app1(core.int_nonneg, remainder),
                                        builder.app1(core.int_nonneg, sdd3),
                                    ),
                                )
                            });
                            let zero_branch = builder.lam(
                                "h",
                                builder.id(two, eq_bool, builder.two_zero()),
                                |builder| {
                                    // ih gives (w, (NonNeg r + 1) + NonNeg w = NonNeg sdd).
                                    // Case split on w:
                                    // - w = 0: NonNeg (Succ r) = NonNeg sdd -> Succ r = sdd -> nat_eq_bool = 1 != 0!
                                    // - w = Succ w': (NonNeg (Succ r) + 1) + NonNeg w' = NonNeg sdd!
                                    let ih1 = builder.shift(ih, 0, 1);
                                    let hypothesis = builder.var("h");
                                    let r1 = builder.shift(remainder_term, 0, 1);
                                    let sr1 = builder.shift(sr, 0, 1);
                                    let sdd3 = builder.shift(sdd2, 0, 1);
                                    let w_val = builder.fst(ih1);
                                    let w_eq = builder.snd(ih1);
                                    let one = builder.c0(core.int_one);
                                    let w_motive = builder.lam("w", nat_type, |builder| {
                                        let witness = builder.var("w");
                                        let r2 = builder.shift(r1, 0, 1);
                                        let sr2 = builder.shift(sr1, 0, 1);
                                        let sdd4 = builder.shift(sdd3, 0, 1);
                                        let eq_ty = builder.id(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app1(core.int_nonneg, r2),
                                                    one,
                                                ),
                                                builder.app1(core.int_nonneg, witness),
                                            ),
                                            builder.app1(core.int_nonneg, sdd4),
                                        );
                                        builder.arrow(
                                            eq_ty,
                                            builder.app2(
                                                core.int_lt,
                                                builder.app1(core.int_nonneg, sr2),
                                                builder.app1(core.int_nonneg, sdd4),
                                            ),
                                        )
                                    });
                                    let w_z = builder.lam(
                                        "ew",
                                        builder.id(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app1(core.int_nonneg, r1),
                                                    one,
                                                ),
                                                builder.c0(core.int_zero),
                                            ),
                                            builder.app1(core.int_nonneg, sdd3),
                                        ),
                                        |builder| {
                                            let ew = builder.var("ew");
                                            let r2 = builder.shift(r1, 0, 1);
                                            let sr2 = builder.shift(sr1, 0, 1);
                                            let sdd4 = builder.shift(sdd3, 0, 1);
                                            let h1 = builder.shift(hypothesis, 0, 1);
                                            let nr = builder.app1(core.int_nonneg, r2);
                                            let nsr = builder.app1(core.int_nonneg, sr2);
                                            let nsdd = builder.app1(core.int_nonneg, sdd4);
                                            // nsr = nr + 1 = (nr + 1) + 0 = nsdd
                                            let nr1 = builder.app2(core.int_add, nr, one);
                                            // nr + 1 = NonNeg (nat_add r 1) = NonNeg (Succ r)
                                            let nr_plus_1 = builder.trans(
                                                int_type,
                                                nr1,
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app2(
                                                        core.nat_add,
                                                        r2,
                                                        builder.app1(
                                                            core.nat_succ,
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                    ),
                                                ),
                                                nsr,
                                                builder.app2(
                                                    order_laws.int_add_nonneg_add,
                                                    r2,
                                                    builder.app1(
                                                        core.nat_succ,
                                                        builder.c0(core.nat_zero),
                                                    ),
                                                ),
                                                builder.cong(
                                                    nat_type,
                                                    int_type,
                                                    builder.c0(core.int_nonneg),
                                                    builder.app2(
                                                        core.nat_add,
                                                        r2,
                                                        builder.app1(
                                                            core.nat_succ,
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                    ),
                                                    sr2,
                                                    builder.trans(
                                                        nat_type,
                                                        builder.app2(
                                                            core.nat_add,
                                                            r2,
                                                            builder.app1(
                                                                core.nat_succ,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                        ),
                                                        builder.app1(
                                                            core.nat_succ,
                                                            builder.app2(
                                                                core.nat_add,
                                                                r2,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                        ),
                                                        sr2,
                                                        builder.app2(
                                                            nat_add_succ_right,
                                                            r2,
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                        builder.cong(
                                                            nat_type,
                                                            nat_type,
                                                            builder.c0(core.nat_succ),
                                                            builder.app2(
                                                                core.nat_add,
                                                                r2,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                            r2,
                                                            builder.app1(nat_add_zero_right, r2),
                                                        ),
                                                    ),
                                                ),
                                            );
                                            let nsr_eq_nsdd = builder.trans_chain(
                                                int_type,
                                                nsr,
                                                &[
                                                    (
                                                        nr1,
                                                        builder.sym(int_type, nr1, nsr, nr_plus_1),
                                                    ),
                                                    (
                                                        builder.app2(
                                                            core.int_add,
                                                            nr1,
                                                            builder.c0(core.int_zero),
                                                        ),
                                                        builder.sym(
                                                            int_type,
                                                            builder.app2(
                                                                core.int_add,
                                                                nr1,
                                                                builder.c0(core.int_zero),
                                                            ),
                                                            nr1,
                                                            builder.app1(
                                                                order_laws.int_add_zero_right,
                                                                nr1,
                                                            ),
                                                        ),
                                                    ),
                                                    (nsdd, ew),
                                                ],
                                            );
                                            let sr_eq_sdd = builder.cong(
                                                int_type,
                                                nat_type,
                                                builder.c0(div_ops.int_abs_nat),
                                                nsr,
                                                nsdd,
                                                nsr_eq_nsdd,
                                            );
                                            // nat_eq_bool sr sdd = nat_eq_bool sr sr = TwoOne, contradicting h1 : nat_eq_bool sr sdd = TwoZero
                                            let cmp_sr = builder.lam("_z", nat_type, |builder| {
                                                builder.app2(
                                                    cmp.nat_eq_bool,
                                                    builder.shift(sr2, 0, 1),
                                                    builder.var("_z"),
                                                )
                                            });
                                            let one_eq_zero = builder.trans_chain(
                                                two,
                                                builder.two_one(),
                                                &[
                                                    (
                                                        builder.app2(cmp.nat_eq_bool, sr2, sr2),
                                                        builder.sym(
                                                            two,
                                                            builder.app2(cmp.nat_eq_bool, sr2, sr2),
                                                            builder.two_one(),
                                                            builder.app1(cmp.nat_eq_bool_refl, sr2),
                                                        ),
                                                    ),
                                                    (
                                                        builder.app2(cmp.nat_eq_bool, sr2, sdd4),
                                                        builder.cong(
                                                            nat_type, two, cmp_sr, sr2, sdd4,
                                                            sr_eq_sdd,
                                                        ),
                                                    ),
                                                    (builder.two_zero(), h1),
                                                ],
                                            );
                                            let empty = builder.empty();
                                            let box_empty = builder.boxed(empty);
                                            let disc = builder.lam("t", two, |builder| {
                                                let tag_term = builder.var("t");
                                                let m_t = builder
                                                    .lam("_", two, |builder| builder.type_n(0));
                                                builder.case_two(
                                                    m_t,
                                                    box_empty,
                                                    builder.two(),
                                                    tag_term,
                                                )
                                            });
                                            let boxed_absurd = builder.transport(
                                                two,
                                                disc,
                                                builder.two_one(),
                                                builder.two_zero(),
                                                one_eq_zero,
                                                builder.two_zero(),
                                            );
                                            let box_motive =
                                                builder.lam("_bx", box_empty, |_| empty);
                                            let box_body = builder
                                                .lam("_e", empty, |builder| builder.var("_e"));
                                            let absurd = builder.box_elim(
                                                box_motive,
                                                box_body,
                                                boxed_absurd,
                                            );
                                            builder.empty_elim(
                                                builder.app2(core.int_lt, nsr, nsdd),
                                                absurd,
                                            )
                                        },
                                    );
                                    let w_s = builder.lam("w0", nat_type, |builder| {
                                        let w0 = builder.var("w0");
                                        let r2 = builder.shift(r1, 0, 1);
                                        let sr2 = builder.shift(sr1, 0, 1);
                                        let sdd4 = builder.shift(sdd3, 0, 1);
                                        let ih_w_ty = builder.arrow(
                                            builder.id(
                                                int_type,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_nonneg, r2),
                                                        one,
                                                    ),
                                                    builder.app1(core.int_nonneg, w0),
                                                ),
                                                builder.app1(core.int_nonneg, sdd4),
                                            ),
                                            builder.app2(
                                                core.int_lt,
                                                builder.app1(core.int_nonneg, sr2),
                                                builder.app1(core.int_nonneg, sdd4),
                                            ),
                                        );
                                        builder.lam("_ihw", ih_w_ty, |builder| {
                                            let w0 = builder.var("w0");
                                            let r3 = builder.shift(r1, 0, 2);
                                            let sdd5 = builder.shift(sdd3, 0, 2);
                                            let sw0 = builder.app1(core.nat_succ, w0);
                                            let ew_ty = builder.id(
                                                int_type,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_nonneg, r3),
                                                        one,
                                                    ),
                                                    builder.app1(core.int_nonneg, sw0),
                                                ),
                                                builder.app1(core.int_nonneg, sdd5),
                                            );
                                            builder.lam("ew", ew_ty, |builder| {
                                                let w0 = builder.var("w0");
                                                let ew = builder.var("ew");
                                                let r4 = builder.shift(r1, 0, 3);
                                                let sr4 = builder.shift(sr1, 0, 3);
                                                let sdd6 = builder.shift(sdd3, 0, 3);
                                                let nr = builder.app1(core.int_nonneg, r4);
                                                let nsr = builder.app1(core.int_nonneg, sr4);
                                                let nw0 = builder.app1(core.int_nonneg, w0);
                                                let nsw0 = builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(core.nat_succ, w0),
                                                );
                                                let nsdd = builder.app1(core.int_nonneg, sdd6);
                                                let nr1 = builder.app2(core.int_add, nr, one);
                                                let nr_plus_1 = builder.trans(
                                                    int_type,
                                                    nr1,
                                                    builder.app1(
                                                        core.int_nonneg,
                                                        builder.app2(
                                                            core.nat_add,
                                                            r4,
                                                            builder.app1(
                                                                core.nat_succ,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                        ),
                                                    ),
                                                    nsr,
                                                    builder.app2(
                                                        order_laws.int_add_nonneg_add,
                                                        r4,
                                                        builder.app1(
                                                            core.nat_succ,
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                    ),
                                                    builder.cong(
                                                        nat_type,
                                                        int_type,
                                                        builder.c0(core.int_nonneg),
                                                        builder.app2(
                                                            core.nat_add,
                                                            r4,
                                                            builder.app1(
                                                                core.nat_succ,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                        ),
                                                        sr4,
                                                        builder.trans(
                                                            nat_type,
                                                            builder.app2(
                                                                core.nat_add,
                                                                r4,
                                                                builder.app1(
                                                                    core.nat_succ,
                                                                    builder.c0(core.nat_zero),
                                                                ),
                                                            ),
                                                            builder.app1(
                                                                core.nat_succ,
                                                                builder.app2(
                                                                    core.nat_add,
                                                                    r4,
                                                                    builder.c0(core.nat_zero),
                                                                ),
                                                            ),
                                                            sr4,
                                                            builder.app2(
                                                                nat_add_succ_right,
                                                                r4,
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                            builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.c0(core.nat_succ),
                                                                builder.app2(
                                                                    core.nat_add,
                                                                    r4,
                                                                    builder.c0(core.nat_zero),
                                                                ),
                                                                r4,
                                                                builder
                                                                    .app1(nat_add_zero_right, r4),
                                                            ),
                                                        ),
                                                    ),
                                                );
                                                // (nsr + 1) + nw0 = nsr + (1 + nw0) = nsr + nsw0 = nr1 + nsw0 = nsdd
                                                let lhs = builder.app2(
                                                    core.int_add,
                                                    builder.app2(core.int_add, nsr, one),
                                                    nw0,
                                                );
                                                let t1 = builder.app2(
                                                    core.int_add,
                                                    nsr,
                                                    builder.app2(core.int_add, one, nw0),
                                                );
                                                let t2 = builder.app2(core.int_add, nsr, nsw0);
                                                let t3 = builder.app2(core.int_add, nr1, nsw0);
                                                let add_nsr_l =
                                                    builder.lam("_z", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.shift(nsr, 0, 1),
                                                            builder.var("_z"),
                                                        )
                                                    });
                                                let add_nsw0_r =
                                                    builder.lam("_z", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.var("_z"),
                                                            builder.shift(nsw0, 0, 1),
                                                        )
                                                    });
                                                let e1 = builder.apps(
                                                    builder.c0(order_laws.int_add_assoc),
                                                    &[nsr, one, nw0],
                                                );
                                                let e2 = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    add_nsr_l,
                                                    builder.app2(core.int_add, one, nw0),
                                                    nsw0,
                                                    builder.app2(
                                                        order_laws.int_add_nonneg_add,
                                                        builder.app1(
                                                            core.nat_succ,
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                        w0,
                                                    ),
                                                );
                                                let e3 = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    add_nsw0_r,
                                                    nsr,
                                                    nr1,
                                                    builder.sym(int_type, nr1, nsr, nr_plus_1),
                                                );
                                                let eq = builder.trans_chain(
                                                    int_type,
                                                    lhs,
                                                    &[(t1, e1), (t2, e2), (t3, e3), (nsdd, ew)],
                                                );
                                                builder.ascribe(
                                                    builder.app2(core.int_lt, nsr, nsdd),
                                                    builder.pair(w0, eq),
                                                )
                                            })
                                        })
                                    });
                                    let fn_w = builder.apps(nrec, &[w_motive, w_z, w_s, w_val]);
                                    builder.apps(fn_w, &[w_eq])
                                },
                            );
                            let one_branch = builder.lam(
                                "_h",
                                builder.id(two, eq_bool, builder.two_one()),
                                |builder| zero_lt_succ(builder, builder.shift(dd2, 0, 1)),
                            );
                            let branched =
                                builder.case_two(case_motive, zero_branch, one_branch, eq_bool);
                            builder.apps(branched, &[builder.refl(two, eq_bool)])
                        })
                    });
                    builder.apps(nrec, &[motive, zero_case, succ_case, dividend])
                })
            })
        },
    )?;

    // 17. int_rem_lt_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_rem a b) b
    #[rustfmt::skip]
    let int_rem_lt_pos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_lt, builder.c0(core.int_zero), bb),
                        builder.app2(core.int_lt, builder.app2(div_ops.int_rem, dividend, bb), bb),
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
                            builder.app2(core.int_lt, builder.c0(core.int_zero), bb1),
                            builder.app2(
                                core.int_lt,
                                builder.app2(div_ops.int_rem, value_term, bb1),
                                bb1,
                            ),
                        )
                    });
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let motive_b = builder.lam("y", int_type, |builder| {
                            let right_term = builder.var("y");
                            let na1 = builder.shift(na, 0, 1);
                            builder.arrow(
                                builder.app2(core.int_lt, builder.c0(core.int_zero), right_term),
                                builder.app2(
                                    core.int_lt,
                                    builder.app2(
                                        div_ops.int_rem,
                                        builder.app1(core.int_nonneg, na1),
                                        right_term,
                                    ),
                                    right_term,
                                ),
                            )
                        });
                        let b_nonneg = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let motive_nb = builder.lam("k", nat_type, |builder| {
                                let step_nat = builder.var("k");
                                let na2 = builder.shift(na1, 0, 1);
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        builder.c0(core.int_zero),
                                        builder.app1(core.int_nonneg, step_nat),
                                    ),
                                    builder.app2(
                                        core.int_lt,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(div_ops.nat_rem, na2, step_nat),
                                        ),
                                        builder.app1(core.int_nonneg, step_nat),
                                    ),
                                )
                            });
                            let nb_z = builder.lam(
                                "hb",
                                builder.app2(
                                    core.int_lt,
                                    builder.c0(core.int_zero),
                                    builder.c0(core.int_zero),
                                ),
                                |builder| {
                                    let hb = builder.var("hb");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let absurd = builder.app2(
                                        order_laws.int_lt_irrefl,
                                        builder.c0(core.int_zero),
                                        hb,
                                    );
                                    builder.empty_elim(
                                        builder.app2(
                                            core.int_lt,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(
                                                    div_ops.nat_rem,
                                                    na2,
                                                    builder.c0(core.nat_zero),
                                                ),
                                            ),
                                            builder.c0(core.int_zero),
                                        ),
                                        absurd,
                                    )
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
                                        core.int_lt,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(div_ops.nat_rem, na2, dd),
                                        ),
                                        builder.app1(core.int_nonneg, dd),
                                    ),
                                );
                                builder.lam("_ih", ih_ty, |builder| {
                                    let dd = builder.var("dd");
                                    let sdd = builder.app1(core.nat_succ, dd);
                                    builder.lam(
                                        "_hb",
                                        builder.app2(
                                            core.int_lt,
                                            builder.c0(core.int_zero),
                                            builder.app1(core.int_nonneg, sdd),
                                        ),
                                        |builder| {
                                            let dd = builder.var("dd");
                                            let na4 = builder.shift(na1, 0, 3);
                                            builder.app2(nat_rem_lt, na4, dd)
                                        },
                                    )
                                })
                            });
                            builder.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let nnb = builder.app1(core.int_negsucc, nb);
                            builder.lam(
                                "hb",
                                builder.app2(core.int_lt, builder.c0(core.int_zero), nnb),
                                |builder| {
                                    let nb = builder.var("nb");
                                    let hb = builder.var("hb");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let int_zero_term = builder.c0(core.int_zero);
                                    let nnb = builder.app1(core.int_negsucc, nb);
                                    let le_0 = builder.apps(
                                        builder.c0(order_laws.int_lt_to_le),
                                        &[int_zero_term, nnb, hb],
                                    );
                                    let absurd =
                                        zero_le_negsucc_absurd(builder, core, order_laws, nb, le_0);
                                    builder.empty_elim(
                                        builder.app2(
                                            core.int_lt,
                                            builder.app2(
                                                div_ops.int_rem,
                                                builder.app1(core.int_nonneg, na2),
                                                nnb,
                                            ),
                                            nnb,
                                        ),
                                        absurd,
                                    )
                                },
                            )
                        });
                        builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.lam(
                            "hb",
                            builder.app2(core.int_lt, builder.c0(core.int_zero), bb1),
                            |builder| {
                                let na = builder.var("na");
                                let hb = builder.var("hb");
                                let bb2 = builder.shift(bb, 0, 2);
                                let int_zero_term = builder.c0(core.int_zero);
                                let sna = builder.app1(core.nat_succ, na);
                                let remainder_term = builder.app2(
                                    div_ops.nat_rem,
                                    sna,
                                    builder.app1(div_ops.int_abs_nat, bb2),
                                );
                                let remainder = builder.app1(
                                    core.int_neg,
                                    builder.app1(core.int_nonneg, remainder_term),
                                );
                                let rem_le_0 =
                                    neg_nonneg_le_zero(builder, core, order_laws, remainder_term);
                                builder.apps(
                                    builder.c0(order_laws.int_le_lt_trans),
                                    &[remainder, int_zero_term, bb2, rem_le_0, hb],
                                )
                            },
                        )
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // 18. int_rem_gt_neg_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_neg b) (int_rem a b)
    #[rustfmt::skip]
    let int_rem_gt_neg_pos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    builder.arrow(
                        builder.app2(core.int_lt, builder.c0(core.int_zero), bb),
                        builder.app2(
                            core.int_lt,
                            builder.app1(core.int_neg, bb),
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
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let dividend = builder.var("a");
                    let bb = builder.var("b");
                    let motive_a = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.arrow(
                            builder.app2(core.int_lt, builder.c0(core.int_zero), bb1),
                            builder.app2(
                                core.int_lt,
                                builder.app1(core.int_neg, bb1),
                                builder.app2(div_ops.int_rem, value_term, bb1),
                            ),
                        )
                    });
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let bb1 = builder.shift(bb, 0, 1);
                        builder.lam(
                            "hb",
                            builder.app2(core.int_lt, builder.c0(core.int_zero), bb1),
                            |builder| {
                                let na = builder.var("na");
                                let hb = builder.var("hb");
                                let bb2 = builder.shift(bb, 0, 2);
                                let int_zero_term = builder.c0(core.int_zero);
                                let neg_b = builder.app1(core.int_neg, bb2);
                                // -b < -0 = 0 <= NonNeg (nat_rem na |b|)
                                let neg_b_lt_neg_0 = builder.apps(
                                    builder.c0(order_laws.int_negate_order),
                                    &[int_zero_term, bb2, hb],
                                );
                                let remainder_term = builder.app2(
                                    div_ops.nat_rem,
                                    na,
                                    builder.app1(div_ops.int_abs_nat, bb2),
                                );
                                let remainder = builder.app1(core.int_nonneg, remainder_term);
                                let z_le_rem =
                                    zero_le_nonneg(builder, core, order_laws, remainder_term);
                                builder.apps(
                                    builder.c0(order_laws.int_lt_le_trans),
                                    &[neg_b, int_zero_term, remainder, neg_b_lt_neg_0, z_le_rem],
                                )
                            },
                        )
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let bb1 = builder.shift(bb, 0, 1);
                        let motive_b = builder.lam("y", int_type, |builder| {
                            let right_term = builder.var("y");
                            let na1 = builder.shift(na, 0, 1);
                            builder.arrow(
                                builder.app2(core.int_lt, builder.c0(core.int_zero), right_term),
                                builder.app2(
                                    core.int_lt,
                                    builder.app1(core.int_neg, right_term),
                                    builder.app2(
                                        div_ops.int_rem,
                                        builder.app1(core.int_negsucc, na1),
                                        right_term,
                                    ),
                                ),
                            )
                        });
                        let b_nonneg = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let motive_nb = builder.lam("k", nat_type, |builder| {
                                let step_nat = builder.var("k");
                                let na2 = builder.shift(na1, 0, 1);
                                let sna = builder.app1(core.nat_succ, na2);
                                builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        builder.c0(core.int_zero),
                                        builder.app1(core.int_nonneg, step_nat),
                                    ),
                                    builder.app2(
                                        core.int_lt,
                                        builder.app1(
                                            core.int_neg,
                                            builder.app1(core.int_nonneg, step_nat),
                                        ),
                                        builder.app1(
                                            core.int_neg,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(div_ops.nat_rem, sna, step_nat),
                                            ),
                                        ),
                                    ),
                                )
                            });
                            let nb_z = builder.lam(
                                "hb",
                                builder.app2(
                                    core.int_lt,
                                    builder.c0(core.int_zero),
                                    builder.c0(core.int_zero),
                                ),
                                |builder| {
                                    let hb = builder.var("hb");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let absurd = builder.app2(
                                        order_laws.int_lt_irrefl,
                                        builder.c0(core.int_zero),
                                        hb,
                                    );
                                    let sna = builder.app1(core.nat_succ, na2);
                                    builder.empty_elim(
                                        builder.app2(
                                            core.int_lt,
                                            builder.app1(core.int_neg, builder.c0(core.int_zero)),
                                            builder.app1(
                                                core.int_neg,
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app2(
                                                        div_ops.nat_rem,
                                                        sna,
                                                        builder.c0(core.nat_zero),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        absurd,
                                    )
                                },
                            );
                            let nb_s = builder.lam("dd", nat_type, |builder| {
                                let dd = builder.var("dd");
                                let na2 = builder.shift(na1, 0, 1);
                                let sna = builder.app1(core.nat_succ, na2);
                                let ih_ty = builder.arrow(
                                    builder.app2(
                                        core.int_lt,
                                        builder.c0(core.int_zero),
                                        builder.app1(core.int_nonneg, dd),
                                    ),
                                    builder.app2(
                                        core.int_lt,
                                        builder
                                            .app1(core.int_neg, builder.app1(core.int_nonneg, dd)),
                                        builder.app1(
                                            core.int_neg,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(div_ops.nat_rem, sna, dd),
                                            ),
                                        ),
                                    ),
                                );
                                builder.lam("_ih", ih_ty, |builder| {
                                    let dd = builder.var("dd");
                                    let sdd = builder.app1(core.nat_succ, dd);
                                    builder.lam(
                                        "_hb",
                                        builder.app2(
                                            core.int_lt,
                                            builder.c0(core.int_zero),
                                            builder.app1(core.int_nonneg, sdd),
                                        ),
                                        |builder| {
                                            let dd = builder.var("dd");
                                            let na4 = builder.shift(na1, 0, 3);
                                            let sna = builder.app1(core.nat_succ, na4);
                                            let sdd = builder.app1(core.nat_succ, dd);
                                            let nr = builder.app1(
                                                core.int_nonneg,
                                                builder.app2(div_ops.nat_rem, sna, sdd),
                                            );
                                            let nsdd = builder.app1(core.int_nonneg, sdd);
                                            builder.apps(
                                                builder.c0(order_laws.int_negate_order),
                                                &[nr, nsdd, builder.app2(nat_rem_lt, sna, dd)],
                                            )
                                        },
                                    )
                                })
                            });
                            builder.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            let nnb = builder.app1(core.int_negsucc, nb);
                            builder.lam(
                                "hb",
                                builder.app2(core.int_lt, builder.c0(core.int_zero), nnb),
                                |builder| {
                                    let nb = builder.var("nb");
                                    let hb = builder.var("hb");
                                    let na2 = builder.shift(na1, 0, 1);
                                    let int_zero_term = builder.c0(core.int_zero);
                                    let nnb = builder.app1(core.int_negsucc, nb);
                                    let le_0 = builder.apps(
                                        builder.c0(order_laws.int_lt_to_le),
                                        &[int_zero_term, nnb, hb],
                                    );
                                    let absurd =
                                        zero_le_negsucc_absurd(builder, core, order_laws, nb, le_0);
                                    builder.empty_elim(
                                        builder.app2(
                                            core.int_lt,
                                            builder.app1(core.int_neg, nnb),
                                            builder.app2(
                                                div_ops.int_rem,
                                                builder.app1(core.int_negsucc, na2),
                                                nnb,
                                            ),
                                        ),
                                        absurd,
                                    )
                                },
                            )
                        });
                        builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // Helper for the two negative-divisor remainder bounds: int_rem a b = int_rem a (int_neg b)!
    // Proof: int_abs_nat (int_neg b) = int_abs_nat b (by int_rec on b; for NonNeg 0 both are 0,
    // for NonNeg (S k) both are S k, for NegSucc k both are S k).
    #[rustfmt::skip]
    let int_rem_neg_divisor = push_def(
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
                        builder.app2(div_ops.int_rem, dividend, builder.app1(core.int_neg, bb)),
                        builder.app2(div_ops.int_rem, dividend, bb),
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
                    let motive_b = builder.lam("y", int_type, |builder| {
                        let right_term = builder.var("y");
                        let a1 = builder.shift(dividend, 0, 1);
                        builder.id(
                            int_type,
                            builder.app2(
                                div_ops.int_rem,
                                a1,
                                builder.app1(core.int_neg, right_term),
                            ),
                            builder.app2(div_ops.int_rem, a1, right_term),
                        )
                    });
                    let b_nonneg = builder.lam("nb", nat_type, |builder| {
                        let nb = builder.var("nb");
                        let a1 = builder.shift(dividend, 0, 1);
                        let motive_nb = builder.lam("k", nat_type, |builder| {
                            let step_nat = builder.var("k");
                            let a2 = builder.shift(a1, 0, 1);
                            let nk = builder.app1(core.int_nonneg, step_nat);
                            builder.id(
                                int_type,
                                builder.app2(div_ops.int_rem, a2, builder.app1(core.int_neg, nk)),
                                builder.app2(div_ops.int_rem, a2, nk),
                            )
                        });
                        let nb_z = builder.refl(
                            int_type,
                            builder.app2(div_ops.int_rem, a1, builder.c0(core.int_zero)),
                        );
                        let nb_s = builder.lam("k", nat_type, |builder| {
                            let step_nat = builder.var("k");
                            let a2 = builder.shift(a1, 0, 1);
                            let nk = builder.app1(core.int_nonneg, step_nat);
                            let ih_ty = builder.id(
                                int_type,
                                builder.app2(div_ops.int_rem, a2, builder.app1(core.int_neg, nk)),
                                builder.app2(div_ops.int_rem, a2, nk),
                            );
                            builder.lam("_ih", ih_ty, |builder| {
                                let step_nat = builder.var("k");
                                let a3 = builder.shift(a1, 0, 2);
                                // int_abs_nat (int_neg (NonNeg (S k))) = int_abs_nat (NegSucc k) = S k = int_abs_nat (NonNeg (S k))
                                let sk = builder.app1(core.nat_succ, step_nat);
                                let nsk = builder.app1(core.int_nonneg, sk);
                                let motive_a = builder.lam("x", int_type, |builder| {
                                    let value_term = builder.var("x");
                                    let nsk1 = builder.shift(nsk, 0, 1);
                                    builder.id(
                                        int_type,
                                        builder.app2(
                                            div_ops.int_rem,
                                            value_term,
                                            builder.app1(core.int_neg, nsk1),
                                        ),
                                        builder.app2(div_ops.int_rem, value_term, nsk1),
                                    )
                                });
                                let a_nn = builder.lam("na", nat_type, |builder| {
                                    let na = builder.var("na");
                                    let sk1 = builder.shift(sk, 0, 1);
                                    builder.refl(
                                        int_type,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(div_ops.nat_rem, na, sk1),
                                        ),
                                    )
                                });
                                let a_ns = builder.lam("na", nat_type, |builder| {
                                    let na = builder.var("na");
                                    let sk1 = builder.shift(sk, 0, 1);
                                    builder.refl(
                                        int_type,
                                        builder.app1(
                                            core.int_neg,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(
                                                    div_ops.nat_rem,
                                                    builder.app1(core.nat_succ, na),
                                                    sk1,
                                                ),
                                            ),
                                        ),
                                    )
                                });
                                builder.apps(irec, &[motive_a, a_nn, a_ns, a3])
                            })
                        });
                        builder.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                    });
                    let b_negsucc = builder.lam("nb", nat_type, |builder| {
                        let nb = builder.var("nb");
                        let a1 = builder.shift(dividend, 0, 1);
                        let snb = builder.app1(core.nat_succ, nb);
                        let nnb = builder.app1(core.int_negsucc, nb);
                        let motive_a = builder.lam("x", int_type, |builder| {
                            let value_term = builder.var("x");
                            let nnb1 = builder.shift(nnb, 0, 1);
                            builder.id(
                                int_type,
                                builder.app2(
                                    div_ops.int_rem,
                                    value_term,
                                    builder.app1(core.int_neg, nnb1),
                                ),
                                builder.app2(div_ops.int_rem, value_term, nnb1),
                            )
                        });
                        let a_nn = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let snb1 = builder.shift(snb, 0, 1);
                            builder.refl(
                                int_type,
                                builder
                                    .app1(core.int_nonneg, builder.app2(div_ops.nat_rem, na, snb1)),
                            )
                        });
                        let a_ns = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let snb1 = builder.shift(snb, 0, 1);
                            builder.refl(
                                int_type,
                                builder.app1(
                                    core.int_neg,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(
                                            div_ops.nat_rem,
                                            builder.app1(core.nat_succ, na),
                                            snb1,
                                        ),
                                    ),
                                ),
                            )
                        });
                        builder.apps(irec, &[motive_a, a_nn, a_ns, a1])
                    });
                    builder.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb])
                })
            })
        },
    )?;

    let pos_from_one_le = |builder: &Builder<'_>, bb: TermHandle, h_1b: TermHandle| -> TermHandle {
        let int_zero_term = builder.c0(core.int_zero);
        let one = builder.c0(core.int_one);
        let z_plus_1 = builder.app2(core.int_add, int_zero_term, one);
        let eq = builder.app1(order_laws.int_add_zero_left, one);
        let le_01 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[
                one,
                z_plus_1,
                bb,
                builder.sym(builder.c0(core.int), z_plus_1, one, eq),
                h_1b,
            ],
        );
        builder.apps(
            builder.c0(order_laws.int_add_one_le_to_lt),
            &[int_zero_term, bb, le_01],
        )
    };

    // Helper: from `b <= -1` derive `b < 0`.
    let neg_from_le_neg_one =
        |builder: &Builder<'_>, bb: TermHandle, h_bm1: TermHandle| -> TermHandle {
            let int_zero_term = builder.c0(core.int_zero);
            let m1 = builder.c0(core.int_neg_one);
            // -1 < 0: (-1 + 1) + 0 = 0
            let m1_lt_0 = builder.ascribe(
                builder.app2(core.int_lt, m1, int_zero_term),
                builder.pair(
                    builder.c0(core.nat_zero),
                    builder.refl(builder.c0(core.int), int_zero_term),
                ),
            );
            builder.apps(
                builder.c0(order_laws.int_le_lt_trans),
                &[bb, m1, int_zero_term, h_bm1, m1_lt_0],
            )
        };

    // Helper: `int_lt u v` -> `int_lt (y + u) (y + v)`.
    let add_lt_right = |builder: &Builder<'_>,
                        right_term: TermHandle,
                        other_left: TermHandle,
                        other_right: TermHandle,
                        h_uv: TermHandle|
     -> TermHandle {
        let int_type = builder.c0(core.int);
        let one = builder.c0(core.int_one);
        let u1 = builder.app2(core.int_add, other_left, one);
        let yu = builder.app2(core.int_add, right_term, other_left);
        let yv = builder.app2(core.int_add, right_term, other_right);
        let y_u1 = builder.app2(core.int_add, right_term, u1);
        let yu_1 = builder.app2(core.int_add, yu, one);
        let u1_le_v = builder.apps(
            builder.c0(order_laws.int_lt_to_add_one_le),
            &[other_left, other_right, h_uv],
        );
        let le_y_u1 = builder.apps(
            builder.c0(order_laws.int_add_monotone_both),
            &[
                right_term,
                right_term,
                u1,
                other_right,
                builder.app1(order_laws.int_le_refl, right_term),
                u1_le_v,
            ],
        );
        let eq_assoc = builder.sym(
            int_type,
            yu_1,
            y_u1,
            builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[right_term, other_left, one],
            ),
        );
        let le_yu_1 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[y_u1, yu_1, yv, eq_assoc, le_y_u1],
        );
        builder.apps(
            builder.c0(order_laws.int_add_one_le_to_lt),
            &[yu, yv, le_yu_1],
        )
    };

    // Helper: `int_le x y` and `int_lt u v` -> `int_lt (x + u) (y + v)`.
    let add_le_lt = |builder: &Builder<'_>,
                     left_term: TermHandle,
                     right_term: TermHandle,
                     other_left: TermHandle,
                     other_right: TermHandle,
                     h_xy: TermHandle,
                     h_uv: TermHandle|
     -> TermHandle {
        let xu = builder.app2(core.int_add, left_term, other_left);
        let yu = builder.app2(core.int_add, right_term, other_left);
        let yv = builder.app2(core.int_add, right_term, other_right);
        let le_step = builder.apps(
            builder.c0(order_laws.int_add_monotone_both),
            &[
                left_term,
                right_term,
                other_left,
                other_left,
                h_xy,
                builder.app1(order_laws.int_le_refl, other_left),
            ],
        );
        let lt_step = add_lt_right(builder, right_term, other_left, other_right, h_uv);
        builder.apps(
            builder.c0(order_laws.int_le_lt_trans),
            &[xu, yu, yv, le_step, lt_step],
        )
    };

    // Helper: `int_mul (int_add u int_one) v = int_add (int_mul u v) v`.
    let mul_add_one_left =
        |builder: &Builder<'_>, other_left: TermHandle, other_right: TermHandle| -> TermHandle {
            let int_type = builder.c0(core.int);
            let one = builder.c0(core.int_one);
            let lhs = builder.app2(
                core.int_mul,
                builder.app2(core.int_add, other_left, one),
                other_right,
            );
            let uv = builder.app2(core.int_mul, other_left, other_right);
            let one_v = builder.app2(core.int_mul, one, other_right);
            let s1 = builder.app2(core.int_add, uv, one_v);
            let rhs = builder.app2(core.int_add, uv, other_right);
            let add_uv = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.shift(uv, 0, 1), builder.var("_z"))
            });
            let e1 = builder.apps(
                builder.c0(mul_laws.int_mul_distrib_add_right),
                &[other_left, one, other_right],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                add_uv,
                one_v,
                other_right,
                builder.app1(mul_laws.int_mul_one_left, other_right),
            );
            builder.trans(int_type, lhs, s1, rhs, e1, e2)
        };

    // Helper: `(x + y) + (-y) = x`.
    let add_cancel_neg_right =
        |builder: &Builder<'_>, left_term: TermHandle, right_term: TermHandle| -> TermHandle {
            let int_type = builder.c0(core.int);
            let ny = builder.app1(core.int_neg, right_term);
            let lhs = builder.app2(
                core.int_add,
                builder.app2(core.int_add, left_term, right_term),
                ny,
            );
            let s1 = builder.app2(
                core.int_add,
                left_term,
                builder.app2(core.int_add, right_term, ny),
            );
            let s2 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
            let add_x = builder.lam("_z", int_type, |builder| {
                builder.app2(
                    core.int_add,
                    builder.shift(left_term, 0, 1),
                    builder.var("_z"),
                )
            });
            let e1 = builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[left_term, right_term, ny],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                add_x,
                builder.app2(core.int_add, right_term, ny),
                builder.c0(core.int_zero),
                builder.app1(order_laws.int_add_neg_right, right_term),
            );
            let e3 = builder.app1(order_laws.int_add_zero_right, left_term);
            builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (left_term, e3)])
        };

    // 19. int_quot_bound_pos_upper : Π(b a c : Int). int_le int_one b -> int_le a (int_mul c b) -> int_le (int_quot a b) c
    #[rustfmt::skip]
    let int_quot_bound_pos_upper = push_def(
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
                        builder.arrow(
                            builder.app2(core.int_le, builder.c0(core.int_one), bb),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    dividend,
                                    builder.app2(core.int_mul, cc, bb),
                                ),
                                builder.app2(
                                    core.int_le,
                                    builder.app2(div_ops.int_quot, dividend, bb),
                                    cc,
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
                        let bb = builder.var("b");
                        builder.lam(
                            "hb",
                            builder.app2(core.int_le, builder.c0(core.int_one), bb),
                            |builder| {
                                let bb = builder.var("b");
                                let dividend = builder.var("a");
                                let cc = builder.var("c");
                                builder.lam(
                                    "ha",
                                    builder.app2(
                                        core.int_le,
                                        dividend,
                                        builder.app2(core.int_mul, cc, bb),
                                    ),
                                    |builder| {
                                        let bb = builder.var("b");
                                        let dividend = builder.var("a");
                                        let cc = builder.var("c");
                                        let hb = builder.var("hb");
                                        let ha = builder.var("ha");
                                        let quotient = builder.app2(div_ops.int_quot, dividend, bb);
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
                                                let bb2 = builder.shift(bb, 0, 2);
                                                let a2 = builder.shift(dividend, 0, 2);
                                                let cc2 = builder.shift(cc, 0, 2);
                                                let hb2 = builder.shift(hb, 0, 2);
                                                let ha2 = builder.shift(ha, 0, 2);
                                                let q2 = builder.app2(div_ops.int_quot, a2, bb2);
                                                let r2 = builder.app2(div_ops.int_rem, a2, bb2);
                                                let cb = builder.app2(core.int_mul, cc2, bb2);
                                                let qb = builder.app2(core.int_mul, q2, bb2);
                                                let c1 = builder.app2(
                                                    core.int_add,
                                                    cc2,
                                                    builder.c0(core.int_one),
                                                );
                                                let c1b = builder.app2(core.int_mul, c1, bb2);
                                                let cb_plus_b = builder.app2(core.int_add, cb, bb2);
                                                let neg_b = builder.app1(core.int_neg, bb2);
                                                let h_pos = pos_from_one_le(builder, bb2, hb2);
                                                let c1_le_q = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[cc2, q2, h_c_lt_q],
                                                );
                                                let c1b_le_qb = builder.apps(
                                                    builder.c0(mul_laws.int_mul_monotone_pos),
                                                    &[c1, q2, bb2, c1_le_q, hb2],
                                                );
                                                let cbb_le_qb = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_left),
                                                    &[
                                                        c1b,
                                                        cb_plus_b,
                                                        qb,
                                                        mul_add_one_left(builder, cc2, bb2),
                                                        c1b_le_qb,
                                                    ],
                                                );
                                                let nb_lt_r = builder.apps(
                                                    builder.c0(int_rem_gt_neg_pos),
                                                    &[a2, bb2, h_pos],
                                                );
                                                let raw_lt = add_le_lt(
                                                    builder, cb_plus_b, qb, neg_b, r2, cbb_le_qb,
                                                    nb_lt_r,
                                                );
                                                let lhs_lt = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        builder.app2(
                                                            core.int_add,
                                                            cb_plus_b,
                                                            neg_b,
                                                        ),
                                                        cb,
                                                        builder.app2(core.int_add, qb, r2),
                                                        add_cancel_neg_right(builder, cb, bb2),
                                                        raw_lt,
                                                    ],
                                                );
                                                let cb_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        cb,
                                                        builder.app2(core.int_add, qb, r2),
                                                        a2,
                                                        builder.app2(int_quot_rem_eq, a2, bb2),
                                                        lhs_lt,
                                                    ],
                                                );
                                                let a_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_le_lt_trans),
                                                    &[a2, cb, a2, ha2, cb_lt_a],
                                                );
                                                let absurd = builder.app2(
                                                    order_laws.int_lt_irrefl,
                                                    a2,
                                                    a_lt_a,
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, q2, cc2),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    })
                })
            })
        },
    )?;

    // 20. int_quot_bound_pos_lower : Π(b a c : Int). int_le int_one b -> int_le (int_mul c b) a -> int_le c (int_quot a b)
    #[rustfmt::skip]
    let int_quot_bound_pos_lower = push_def(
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
                        builder.arrow(
                            builder.app2(core.int_le, builder.c0(core.int_one), bb),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    builder.app2(core.int_mul, cc, bb),
                                    dividend,
                                ),
                                builder.app2(
                                    core.int_le,
                                    cc,
                                    builder.app2(div_ops.int_quot, dividend, bb),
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
                        let bb = builder.var("b");
                        builder.lam(
                            "hb",
                            builder.app2(core.int_le, builder.c0(core.int_one), bb),
                            |builder| {
                                let bb = builder.var("b");
                                let dividend = builder.var("a");
                                let cc = builder.var("c");
                                builder.lam(
                                    "ha",
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(core.int_mul, cc, bb),
                                        dividend,
                                    ),
                                    |builder| {
                                        let bb = builder.var("b");
                                        let dividend = builder.var("a");
                                        let cc = builder.var("c");
                                        let hb = builder.var("hb");
                                        let ha = builder.var("ha");
                                        let quotient = builder.app2(div_ops.int_quot, dividend, bb);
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
                                                let bb2 = builder.shift(bb, 0, 2);
                                                let a2 = builder.shift(dividend, 0, 2);
                                                let cc2 = builder.shift(cc, 0, 2);
                                                let hb2 = builder.shift(hb, 0, 2);
                                                let ha2 = builder.shift(ha, 0, 2);
                                                let q2 = builder.app2(div_ops.int_quot, a2, bb2);
                                                let r2 = builder.app2(div_ops.int_rem, a2, bb2);
                                                let cb = builder.app2(core.int_mul, cc2, bb2);
                                                let qb = builder.app2(core.int_mul, q2, bb2);
                                                let q1 = builder.app2(
                                                    core.int_add,
                                                    q2,
                                                    builder.c0(core.int_one),
                                                );
                                                let q1b = builder.app2(core.int_mul, q1, bb2);
                                                let qb_plus_b = builder.app2(core.int_add, qb, bb2);
                                                let h_pos = pos_from_one_le(builder, bb2, hb2);
                                                let q1_le_c = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[q2, cc2, h_q_lt_c],
                                                );
                                                let q1b_le_cb = builder.apps(
                                                    builder.c0(mul_laws.int_mul_monotone_pos),
                                                    &[q1, cc2, bb2, q1_le_c, hb2],
                                                );
                                                let qbb_le_cb = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_left),
                                                    &[
                                                        q1b,
                                                        qb_plus_b,
                                                        cb,
                                                        mul_add_one_left(builder, q2, bb2),
                                                        q1b_le_cb,
                                                    ],
                                                );
                                                let r_lt_b = builder.apps(
                                                    builder.c0(int_rem_lt_pos),
                                                    &[a2, bb2, h_pos],
                                                );
                                                let qr_lt_qb =
                                                    add_lt_right(builder, qb, r2, bb2, r_lt_b);
                                                let a_lt_qb = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        builder.app2(core.int_add, qb, r2),
                                                        a2,
                                                        qb_plus_b,
                                                        builder.app2(int_quot_rem_eq, a2, bb2),
                                                        qr_lt_qb,
                                                    ],
                                                );
                                                let a_lt_cb = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[a2, qb_plus_b, cb, a_lt_qb, qbb_le_cb],
                                                );
                                                let a_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[a2, cb, a2, a_lt_cb, ha2],
                                                );
                                                let absurd = builder.app2(
                                                    order_laws.int_lt_irrefl,
                                                    a2,
                                                    a_lt_a,
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, cc2, q2),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    })
                })
            })
        },
    )?;

    // 21. int_quot_bound_neg_upper : Π(b a c : Int). int_le b int_neg_one -> int_le (int_mul c b) a -> int_le (int_quot a b) c
    let int_quot_bound_neg_upper = push_def(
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
                        builder.arrow(
                            builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    builder.app2(core.int_mul, cc, bb),
                                    dividend,
                                ),
                                builder.app2(
                                    core.int_le,
                                    builder.app2(div_ops.int_quot, dividend, bb),
                                    cc,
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
                        let bb = builder.var("b");
                        builder.lam(
                            "hb",
                            builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                            |builder| {
                                let bb = builder.var("b");
                                let dividend = builder.var("a");
                                let cc = builder.var("c");
                                builder.lam(
                                    "ha",
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(core.int_mul, cc, bb),
                                        dividend,
                                    ),
                                    |builder| {
                                        let bb = builder.var("b");
                                        let dividend = builder.var("a");
                                        let cc = builder.var("c");
                                        let hb = builder.var("hb");
                                        let ha = builder.var("ha");
                                        let quotient = builder.app2(div_ops.int_quot, dividend, bb);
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
                                                let bb2 = builder.shift(bb, 0, 2);
                                                let a2 = builder.shift(dividend, 0, 2);
                                                let cc2 = builder.shift(cc, 0, 2);
                                                let hb2 = builder.shift(hb, 0, 2);
                                                let ha2 = builder.shift(ha, 0, 2);
                                                let q2 = builder.app2(div_ops.int_quot, a2, bb2);
                                                let r2 = builder.app2(div_ops.int_rem, a2, bb2);
                                                let cb = builder.app2(core.int_mul, cc2, bb2);
                                                let qb = builder.app2(core.int_mul, q2, bb2);
                                                let c1 = builder.app2(
                                                    core.int_add,
                                                    cc2,
                                                    builder.c0(core.int_one),
                                                );
                                                let c1b = builder.app2(core.int_mul, c1, bb2);
                                                let cb_plus_b = builder.app2(core.int_add, cb, bb2);
                                                let neg_b = builder.app1(core.int_neg, bb2);
                                                let h_neg = neg_from_le_neg_one(builder, bb2, hb2);
                                                let h_neg_pos = builder.apps(
                                                    builder.c0(order_laws.int_negate_order),
                                                    &[bb2, builder.c0(core.int_zero), h_neg],
                                                );
                                                let c1_le_q = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[cc2, q2, h_c_lt_q],
                                                );
                                                let qb_le_c1b = builder.apps(
                                                    builder.c0(mul_laws.int_mul_antitone_neg),
                                                    &[c1, q2, bb2, c1_le_q, hb2],
                                                );
                                                let qb_le_cbb = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_right),
                                                    &[
                                                        qb,
                                                        c1b,
                                                        cb_plus_b,
                                                        mul_add_one_left(builder, cc2, bb2),
                                                        qb_le_c1b,
                                                    ],
                                                );
                                                // r = int_rem a b = int_rem a (-b) < -b
                                                let r_neg_lt = builder.apps(
                                                    builder.c0(int_rem_lt_pos),
                                                    &[a2, neg_b, h_neg_pos],
                                                );
                                                let r_lt_nb = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        builder.app2(div_ops.int_rem, a2, neg_b),
                                                        r2,
                                                        neg_b,
                                                        builder.app2(int_rem_neg_divisor, a2, bb2),
                                                        r_neg_lt,
                                                    ],
                                                );
                                                let raw_lt = add_le_lt(
                                                    builder, qb, cb_plus_b, r2, neg_b, qb_le_cbb,
                                                    r_lt_nb,
                                                );
                                                let a_lt_raw = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        builder.app2(core.int_add, qb, r2),
                                                        a2,
                                                        builder.app2(
                                                            core.int_add,
                                                            cb_plus_b,
                                                            neg_b,
                                                        ),
                                                        builder.app2(int_quot_rem_eq, a2, bb2),
                                                        raw_lt,
                                                    ],
                                                );
                                                let a_lt_cb = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        a2,
                                                        builder.app2(
                                                            core.int_add,
                                                            cb_plus_b,
                                                            neg_b,
                                                        ),
                                                        cb,
                                                        add_cancel_neg_right(builder, cb, bb2),
                                                        a_lt_raw,
                                                    ],
                                                );
                                                let a_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[a2, cb, a2, a_lt_cb, ha2],
                                                );
                                                let absurd = builder.app2(
                                                    order_laws.int_lt_irrefl,
                                                    a2,
                                                    a_lt_a,
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, q2, cc2),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    })
                })
            })
        },
    )?;

    // 22. int_quot_bound_neg_lower : Π(b a c : Int). int_le b int_neg_one -> int_le a (int_mul c b) -> int_le c (int_quot a b)
    let int_quot_bound_neg_lower = push_def(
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
                        builder.arrow(
                            builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    dividend,
                                    builder.app2(core.int_mul, cc, bb),
                                ),
                                builder.app2(
                                    core.int_le,
                                    cc,
                                    builder.app2(div_ops.int_quot, dividend, bb),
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
                        let bb = builder.var("b");
                        builder.lam(
                            "hb",
                            builder.app2(core.int_le, bb, builder.c0(core.int_neg_one)),
                            |builder| {
                                let bb = builder.var("b");
                                let dividend = builder.var("a");
                                let cc = builder.var("c");
                                builder.lam(
                                    "ha",
                                    builder.app2(
                                        core.int_le,
                                        dividend,
                                        builder.app2(core.int_mul, cc, bb),
                                    ),
                                    |builder| {
                                        let bb = builder.var("b");
                                        let dividend = builder.var("a");
                                        let cc = builder.var("c");
                                        let hb = builder.var("hb");
                                        let ha = builder.var("ha");
                                        let quotient = builder.app2(div_ops.int_quot, dividend, bb);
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
                                                let bb2 = builder.shift(bb, 0, 2);
                                                let a2 = builder.shift(dividend, 0, 2);
                                                let cc2 = builder.shift(cc, 0, 2);
                                                let hb2 = builder.shift(hb, 0, 2);
                                                let ha2 = builder.shift(ha, 0, 2);
                                                let q2 = builder.app2(div_ops.int_quot, a2, bb2);
                                                let r2 = builder.app2(div_ops.int_rem, a2, bb2);
                                                let cb = builder.app2(core.int_mul, cc2, bb2);
                                                let qb = builder.app2(core.int_mul, q2, bb2);
                                                let q1 = builder.app2(
                                                    core.int_add,
                                                    q2,
                                                    builder.c0(core.int_one),
                                                );
                                                let q1b = builder.app2(core.int_mul, q1, bb2);
                                                let qb_plus_b = builder.app2(core.int_add, qb, bb2);
                                                let neg_b = builder.app1(core.int_neg, bb2);
                                                let neg_neg_b = builder.app1(core.int_neg, neg_b);
                                                let h_neg = neg_from_le_neg_one(builder, bb2, hb2);
                                                let h_neg_pos = builder.apps(
                                                    builder.c0(order_laws.int_negate_order),
                                                    &[bb2, builder.c0(core.int_zero), h_neg],
                                                );
                                                let q1_le_c = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[q2, cc2, h_q_lt_c],
                                                );
                                                let cb_le_q1b = builder.apps(
                                                    builder.c0(mul_laws.int_mul_antitone_neg),
                                                    &[q1, cc2, bb2, q1_le_c, hb2],
                                                );
                                                let cb_le_qbb = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_right),
                                                    &[
                                                        cb,
                                                        q1b,
                                                        qb_plus_b,
                                                        mul_add_one_left(builder, q2, bb2),
                                                        cb_le_q1b,
                                                    ],
                                                );
                                                // b = -(-b) < int_rem a (-b) = int_rem a b = r
                                                let nnb_lt_rneg = builder.apps(
                                                    builder.c0(int_rem_gt_neg_pos),
                                                    &[a2, neg_b, h_neg_pos],
                                                );
                                                let b_lt_rneg = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        neg_neg_b,
                                                        bb2,
                                                        builder.app2(div_ops.int_rem, a2, neg_b),
                                                        builder.app1(order_laws.int_neg_neg, bb2),
                                                        nnb_lt_rneg,
                                                    ],
                                                );
                                                let b_lt_r = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        bb2,
                                                        builder.app2(div_ops.int_rem, a2, neg_b),
                                                        r2,
                                                        builder.app2(int_rem_neg_divisor, a2, bb2),
                                                        b_lt_rneg,
                                                    ],
                                                );
                                                let qbb_lt_qr =
                                                    add_lt_right(builder, qb, bb2, r2, b_lt_r);
                                                let qbb_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        qb_plus_b,
                                                        builder.app2(core.int_add, qb, r2),
                                                        a2,
                                                        builder.app2(int_quot_rem_eq, a2, bb2),
                                                        qbb_lt_qr,
                                                    ],
                                                );
                                                let cb_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_le_lt_trans),
                                                    &[cb, qb_plus_b, a2, cb_le_qbb, qbb_lt_a],
                                                );
                                                let a_lt_a = builder.apps(
                                                    builder.c0(order_laws.int_le_lt_trans),
                                                    &[a2, cb, a2, ha2, cb_lt_a],
                                                );
                                                let absurd = builder.app2(
                                                    order_laws.int_lt_irrefl,
                                                    a2,
                                                    a_lt_a,
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, cc2, q2),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    })
                })
            })
        },
    )?;
    Some(DivBoundLaws {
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
    })
}
