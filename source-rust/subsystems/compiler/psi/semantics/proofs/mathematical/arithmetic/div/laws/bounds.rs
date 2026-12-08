use super::core_rem::DivCoreRemLaws;
use super::*;

#[allow(dead_code)]
pub(super) struct DivBoundLaws {
    pub(super) int_div_bound_nonneg: u32,
    pub(super) int_div_bound_nonpos: u32,
    pub(super) nat_rem_lt: u32,
    pub(super) int_rem_lt_pos: u32,
    pub(super) int_rem_gt_neg_pos: u32,
    pub(super) int_rem_neg_divisor: u32,
    pub(super) int_quot_bound_pos_upper: u32,
    pub(super) int_quot_bound_pos_lower: u32,
    pub(super) int_quot_bound_neg_upper: u32,
    pub(super) int_quot_bound_neg_lower: u32,
}

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_bound_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
    cr: &DivCoreRemLaws,
) -> Option<DivBoundLaws> {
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
    // 14. int_div_bound_nonneg : Π(a b : Int). int_le int_zero a -> int_le (int_mul (int_quot a b) b) a
    let int_div_bound_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, b.c0(c.int_zero), a),
                        b.app2(
                            c.int_le,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                            a,
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    b.lam("ha", b.app2(c.int_le, z, a), |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let ha = b.var("ha");
                        let z = b.c0(c.int_zero);
                        let rem = b.app2(d.int_rem, a, bb);
                        let qb = b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb);
                        let h_rem = b.apps(b.c0(int_rem_nonneg), &[a, bb, ha]);
                        let w = b.fst(h_rem);
                        let eq_z_w = b.snd(h_rem);
                        let nw = b.app1(c.int_nonneg, w);
                        let nw_eq_rem = b.trans(
                            i,
                            nw,
                            b.app2(c.int_add, z, nw),
                            rem,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nw),
                                nw,
                                b.app1(o.int_add_zero_left, nw),
                            ),
                            eq_z_w,
                        );
                        let add_qb = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.shift(qb, 0, 1), b.var("_x"))
                        });
                        let e1 = b.cong(i, i, add_qb, nw, rem, nw_eq_rem);
                        let e2 = b.app2(int_quot_rem_eq, a, bb);
                        let eq = b.trans(
                            i,
                            b.app2(c.int_add, qb, nw),
                            b.app2(c.int_add, qb, rem),
                            a,
                            e1,
                            e2,
                        );
                        b.ascribe(b.app2(c.int_le, qb, a), b.pair(w, eq))
                    })
                })
            })
        },
    )?;

    // 15. int_div_bound_nonpos : Π(a b : Int). int_le a int_zero -> int_le a (int_mul (int_quot a b) b)
    let int_div_bound_nonpos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, a, b.c0(c.int_zero)),
                        b.app2(
                            c.int_le,
                            a,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    b.lam("ha", b.app2(c.int_le, a, z), |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let ha = b.var("ha");
                        let z = b.c0(c.int_zero);
                        let rem = b.app2(d.int_rem, a, bb);
                        let qb = b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb);
                        let h_rem = b.apps(b.c0(int_rem_nonpos), &[a, bb, ha]);
                        let w = b.fst(h_rem);
                        let eq_rem_w = b.snd(h_rem); // rem + NonNeg w = 0
                        let nw = b.app1(c.int_nonneg, w);
                        let lhs = b.app2(c.int_add, a, nw);
                        let s1 = b.app2(c.int_add, b.app2(c.int_add, qb, rem), nw);
                        let s2 = b.app2(c.int_add, qb, b.app2(c.int_add, rem, nw));
                        let s3 = b.app2(c.int_add, qb, z);
                        let add_nw_r = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.var("_x"), b.shift(nw, 0, 1))
                        });
                        let add_qb_l = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.shift(qb, 0, 1), b.var("_x"))
                        });
                        let e1 = b.cong(
                            i,
                            i,
                            add_nw_r,
                            a,
                            b.app2(c.int_add, qb, rem),
                            b.sym(
                                i,
                                b.app2(c.int_add, qb, rem),
                                a,
                                b.app2(int_quot_rem_eq, a, bb),
                            ),
                        );
                        let e2 = b.apps(b.c0(o.int_add_assoc), &[qb, rem, nw]);
                        let e3 = b.cong(i, i, add_qb_l, b.app2(c.int_add, rem, nw), z, eq_rem_w);
                        let e4 = b.app1(o.int_add_zero_right, qb);
                        let eq = b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (s3, e3), (qb, e4)]);
                        b.ascribe(b.app2(c.int_le, a, qb), b.pair(w, eq))
                    })
                })
            })
        },
    )?;

    // 16. nat_rem_lt : Π(a dd : Nat). int_lt (NonNeg (nat_rem a (S dd))) (NonNeg (S dd))
    let nat_rem_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("dd", n, |b| {
                    let a = b.var("a");
                    let sdd = b.app1(c.nat_succ, b.var("dd"));
                    b.app2(
                        c.int_lt,
                        b.app1(c.int_nonneg, b.app2(d.nat_rem, a, sdd)),
                        b.app1(c.int_nonneg, sdd),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let zero_lt_succ = |b: &Builder<'_>, dd: TermHandle| -> TermHandle {
                let z = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                let ndd = b.app1(c.int_nonneg, dd);
                let nsdd = b.app1(c.int_nonneg, b.app1(c.nat_succ, dd));
                let add_ndd_r = b.lam("_x", i, |b| {
                    b.app2(c.int_add, b.var("_x"), b.shift(ndd, 0, 1))
                });
                let e1 = b.cong(
                    i,
                    i,
                    add_ndd_r,
                    b.app2(c.int_add, z, one),
                    one,
                    b.app1(o.int_add_zero_left, one),
                );
                let e2 = b.app2(
                    o.int_add_nonneg_add,
                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                    dd,
                );
                let eq = b.trans(
                    i,
                    b.app2(c.int_add, b.app2(c.int_add, z, one), ndd),
                    b.app2(c.int_add, one, ndd),
                    nsdd,
                    e1,
                    e2,
                );
                b.ascribe(b.app2(c.int_lt, z, nsdd), b.pair(dd, eq))
            };
            b.lam("a", n, |b| {
                b.lam("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    let sdd = b.app1(c.nat_succ, dd);
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let sdd1 = b.shift(sdd, 0, 1);
                        b.app2(
                            c.int_lt,
                            b.app1(c.int_nonneg, b.app2(d.nat_rem, k, sdd1)),
                            b.app1(c.int_nonneg, sdd1),
                        )
                    });
                    let z = zero_lt_succ(b, dd);
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let sdd1 = b.shift(sdd, 0, 1);
                        let ih_ty = b.app2(
                            c.int_lt,
                            b.app1(c.int_nonneg, b.app2(d.nat_rem, k, sdd1)),
                            b.app1(c.int_nonneg, sdd1),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let dd2 = b.shift(dd, 0, 2);
                            let sdd2 = b.shift(sdd, 0, 2);
                            let r = b.app2(d.nat_rem, k, sdd2);
                            let sr = b.app1(c.nat_succ, r);
                            let eq_bool = b.app2(cmp.nat_eq_bool, sr, sdd2);
                            let cm_n = b.lam("_", two, |_| n);
                            let case_motive = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let eq_b = b.shift(eq_bool, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let sdd3 = b.shift(sdd2, 0, 1);
                                let cm1 = b.shift(cm_n, 0, 1);
                                let rem = b.case_two(cm1, sr1, b.c0(c.nat_zero), t);
                                b.arrow(
                                    b.id(two, eq_b, t),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, rem),
                                        b.app1(c.int_nonneg, sdd3),
                                    ),
                                )
                            });
                            let zero_branch = b.lam("h", b.id(two, eq_bool, b.two_zero()), |b| {
                                // ih gives (w, (NonNeg r + 1) + NonNeg w = NonNeg sdd).
                                // Case split on w:
                                // - w = 0: NonNeg (Succ r) = NonNeg sdd -> Succ r = sdd -> nat_eq_bool = 1 != 0!
                                // - w = Succ w': (NonNeg (Succ r) + 1) + NonNeg w' = NonNeg sdd!
                                let ih1 = b.shift(ih, 0, 1);
                                let h = b.var("h");
                                let r1 = b.shift(r, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let sdd3 = b.shift(sdd2, 0, 1);
                                let w_val = b.fst(ih1);
                                let w_eq = b.snd(ih1);
                                let one = b.c0(c.int_one);
                                let w_motive = b.lam("w", n, |b| {
                                    let w = b.var("w");
                                    let r2 = b.shift(r1, 0, 1);
                                    let sr2 = b.shift(sr1, 0, 1);
                                    let sdd4 = b.shift(sdd3, 0, 1);
                                    let eq_ty = b.id(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app2(c.int_add, b.app1(c.int_nonneg, r2), one),
                                            b.app1(c.int_nonneg, w),
                                        ),
                                        b.app1(c.int_nonneg, sdd4),
                                    );
                                    b.arrow(
                                        eq_ty,
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_nonneg, sr2),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                    )
                                });
                                let w_z = b.lam(
                                    "ew",
                                    b.id(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app2(c.int_add, b.app1(c.int_nonneg, r1), one),
                                            b.c0(c.int_zero),
                                        ),
                                        b.app1(c.int_nonneg, sdd3),
                                    ),
                                    |b| {
                                        let ew = b.var("ew");
                                        let r2 = b.shift(r1, 0, 1);
                                        let sr2 = b.shift(sr1, 0, 1);
                                        let sdd4 = b.shift(sdd3, 0, 1);
                                        let h1 = b.shift(h, 0, 1);
                                        let nr = b.app1(c.int_nonneg, r2);
                                        let nsr = b.app1(c.int_nonneg, sr2);
                                        let nsdd = b.app1(c.int_nonneg, sdd4);
                                        // nsr = nr + 1 = (nr + 1) + 0 = nsdd
                                        let nr1 = b.app2(c.int_add, nr, one);
                                        // nr + 1 = NonNeg (nat_add r 1) = NonNeg (Succ r)
                                        let nr_plus_1 = b.trans(
                                            i,
                                            nr1,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    c.nat_add,
                                                    r2,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                            ),
                                            nsr,
                                            b.app2(
                                                o.int_add_nonneg_add,
                                                r2,
                                                b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                            ),
                                            b.cong(
                                                n,
                                                i,
                                                b.c0(c.int_nonneg),
                                                b.app2(
                                                    c.nat_add,
                                                    r2,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                                sr2,
                                                b.trans(
                                                    n,
                                                    b.app2(
                                                        c.nat_add,
                                                        r2,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                    b.app1(
                                                        c.nat_succ,
                                                        b.app2(c.nat_add, r2, b.c0(c.nat_zero)),
                                                    ),
                                                    sr2,
                                                    b.app2(
                                                        nat_add_succ_right,
                                                        r2,
                                                        b.c0(c.nat_zero),
                                                    ),
                                                    b.cong(
                                                        n,
                                                        n,
                                                        b.c0(c.nat_succ),
                                                        b.app2(c.nat_add, r2, b.c0(c.nat_zero)),
                                                        r2,
                                                        b.app1(nat_add_zero_right, r2),
                                                    ),
                                                ),
                                            ),
                                        );
                                        let nsr_eq_nsdd = b.trans_chain(
                                            i,
                                            nsr,
                                            &[
                                                (nr1, b.sym(i, nr1, nsr, nr_plus_1)),
                                                (
                                                    b.app2(c.int_add, nr1, b.c0(c.int_zero)),
                                                    b.sym(
                                                        i,
                                                        b.app2(c.int_add, nr1, b.c0(c.int_zero)),
                                                        nr1,
                                                        b.app1(o.int_add_zero_right, nr1),
                                                    ),
                                                ),
                                                (nsdd, ew),
                                            ],
                                        );
                                        let sr_eq_sdd = b.cong(
                                            i,
                                            n,
                                            b.c0(d.int_abs_nat),
                                            nsr,
                                            nsdd,
                                            nsr_eq_nsdd,
                                        );
                                        // nat_eq_bool sr sdd = nat_eq_bool sr sr = TwoOne, contradicting h1 : nat_eq_bool sr sdd = TwoZero
                                        let cmp_sr = b.lam("_z", n, |b| {
                                            b.app2(cmp.nat_eq_bool, b.shift(sr2, 0, 1), b.var("_z"))
                                        });
                                        let one_eq_zero = b.trans_chain(
                                            two,
                                            b.two_one(),
                                            &[
                                                (
                                                    b.app2(cmp.nat_eq_bool, sr2, sr2),
                                                    b.sym(
                                                        two,
                                                        b.app2(cmp.nat_eq_bool, sr2, sr2),
                                                        b.two_one(),
                                                        b.app1(cmp.nat_eq_bool_refl, sr2),
                                                    ),
                                                ),
                                                (
                                                    b.app2(cmp.nat_eq_bool, sr2, sdd4),
                                                    b.cong(n, two, cmp_sr, sr2, sdd4, sr_eq_sdd),
                                                ),
                                                (b.two_zero(), h1),
                                            ],
                                        );
                                        let empty = b.empty();
                                        let box_empty = b.boxed(empty);
                                        let disc = b.lam("t", two, |b| {
                                            let t = b.var("t");
                                            let m_t = b.lam("_", two, |b| b.type_n(0));
                                            b.case_two(m_t, box_empty, b.two(), t)
                                        });
                                        let boxed_absurd = b.transport(
                                            two,
                                            disc,
                                            b.two_one(),
                                            b.two_zero(),
                                            one_eq_zero,
                                            b.two_zero(),
                                        );
                                        let box_motive = b.lam("_bx", box_empty, |_| empty);
                                        let box_body = b.lam("_e", empty, |b| b.var("_e"));
                                        let absurd = b.box_elim(box_motive, box_body, boxed_absurd);
                                        b.empty_elim(b.app2(c.int_lt, nsr, nsdd), absurd)
                                    },
                                );
                                let w_s = b.lam("w0", n, |b| {
                                    let w0 = b.var("w0");
                                    let r2 = b.shift(r1, 0, 1);
                                    let sr2 = b.shift(sr1, 0, 1);
                                    let sdd4 = b.shift(sdd3, 0, 1);
                                    let ih_w_ty = b.arrow(
                                        b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_add, b.app1(c.int_nonneg, r2), one),
                                                b.app1(c.int_nonneg, w0),
                                            ),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_nonneg, sr2),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                    );
                                    b.lam("_ihw", ih_w_ty, |b| {
                                        let w0 = b.var("w0");
                                        let r3 = b.shift(r1, 0, 2);
                                        let sdd5 = b.shift(sdd3, 0, 2);
                                        let sw0 = b.app1(c.nat_succ, w0);
                                        let ew_ty = b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_add, b.app1(c.int_nonneg, r3), one),
                                                b.app1(c.int_nonneg, sw0),
                                            ),
                                            b.app1(c.int_nonneg, sdd5),
                                        );
                                        b.lam("ew", ew_ty, |b| {
                                            let w0 = b.var("w0");
                                            let ew = b.var("ew");
                                            let r4 = b.shift(r1, 0, 3);
                                            let sr4 = b.shift(sr1, 0, 3);
                                            let sdd6 = b.shift(sdd3, 0, 3);
                                            let nr = b.app1(c.int_nonneg, r4);
                                            let nsr = b.app1(c.int_nonneg, sr4);
                                            let nw0 = b.app1(c.int_nonneg, w0);
                                            let nsw0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, w0));
                                            let nsdd = b.app1(c.int_nonneg, sdd6);
                                            let nr1 = b.app2(c.int_add, nr, one);
                                            let nr_plus_1 = b.trans(
                                                i,
                                                nr1,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(
                                                        c.nat_add,
                                                        r4,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                ),
                                                nsr,
                                                b.app2(
                                                    o.int_add_nonneg_add,
                                                    r4,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                                b.cong(
                                                    n,
                                                    i,
                                                    b.c0(c.int_nonneg),
                                                    b.app2(
                                                        c.nat_add,
                                                        r4,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                    sr4,
                                                    b.trans(
                                                        n,
                                                        b.app2(
                                                            c.nat_add,
                                                            r4,
                                                            b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                        ),
                                                        b.app1(
                                                            c.nat_succ,
                                                            b.app2(c.nat_add, r4, b.c0(c.nat_zero)),
                                                        ),
                                                        sr4,
                                                        b.app2(
                                                            nat_add_succ_right,
                                                            r4,
                                                            b.c0(c.nat_zero),
                                                        ),
                                                        b.cong(
                                                            n,
                                                            n,
                                                            b.c0(c.nat_succ),
                                                            b.app2(c.nat_add, r4, b.c0(c.nat_zero)),
                                                            r4,
                                                            b.app1(nat_add_zero_right, r4),
                                                        ),
                                                    ),
                                                ),
                                            );
                                            // (nsr + 1) + nw0 = nsr + (1 + nw0) = nsr + nsw0 = nr1 + nsw0 = nsdd
                                            let lhs =
                                                b.app2(c.int_add, b.app2(c.int_add, nsr, one), nw0);
                                            let t1 =
                                                b.app2(c.int_add, nsr, b.app2(c.int_add, one, nw0));
                                            let t2 = b.app2(c.int_add, nsr, nsw0);
                                            let t3 = b.app2(c.int_add, nr1, nsw0);
                                            let add_nsr_l = b.lam("_z", i, |b| {
                                                b.app2(c.int_add, b.shift(nsr, 0, 1), b.var("_z"))
                                            });
                                            let add_nsw0_r = b.lam("_z", i, |b| {
                                                b.app2(c.int_add, b.var("_z"), b.shift(nsw0, 0, 1))
                                            });
                                            let e1 =
                                                b.apps(b.c0(o.int_add_assoc), &[nsr, one, nw0]);
                                            let e2 = b.cong(
                                                i,
                                                i,
                                                add_nsr_l,
                                                b.app2(c.int_add, one, nw0),
                                                nsw0,
                                                b.app2(
                                                    o.int_add_nonneg_add,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    w0,
                                                ),
                                            );
                                            let e3 = b.cong(
                                                i,
                                                i,
                                                add_nsw0_r,
                                                nsr,
                                                nr1,
                                                b.sym(i, nr1, nsr, nr_plus_1),
                                            );
                                            let eq = b.trans_chain(
                                                i,
                                                lhs,
                                                &[(t1, e1), (t2, e2), (t3, e3), (nsdd, ew)],
                                            );
                                            b.ascribe(b.app2(c.int_lt, nsr, nsdd), b.pair(w0, eq))
                                        })
                                    })
                                });
                                let fn_w = b.apps(nrec, &[w_motive, w_z, w_s, w_val]);
                                b.apps(fn_w, &[w_eq])
                            });
                            let one_branch = b.lam("_h", b.id(two, eq_bool, b.two_one()), |b| {
                                zero_lt_succ(b, b.shift(dd2, 0, 1))
                            });
                            let branched =
                                b.case_two(case_motive, zero_branch, one_branch, eq_bool);
                            b.apps(branched, &[b.refl(two, eq_bool)])
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 17. int_rem_lt_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_rem a b) b
    let int_rem_lt_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), bb),
                        b.app2(c.int_lt, b.app2(d.int_rem, a, bb), bb),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_zero), bb1),
                            b.app2(c.int_lt, b.app2(d.int_rem, x, bb1), bb1),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), y),
                                b.app2(
                                    c.int_lt,
                                    b.app2(d.int_rem, b.app1(c.int_nonneg, na1), y),
                                    y,
                                ),
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let motive_nb = b.lam("k", n, |b| {
                                let k = b.var("k");
                                let na2 = b.shift(na1, 0, 1);
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, k)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, b.app2(d.nat_rem, na2, k)),
                                        b.app1(c.int_nonneg, k),
                                    ),
                                )
                            });
                            let nb_z = b.lam(
                                "hb",
                                b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                |b| {
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                    b.empty_elim(
                                        b.app2(
                                            c.int_lt,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_rem, na2, b.c0(c.nat_zero)),
                                            ),
                                            b.c0(c.int_zero),
                                        ),
                                        absurd,
                                    )
                                },
                            );
                            let nb_s = b.lam("dd", n, |b| {
                                let dd = b.var("dd");
                                let na2 = b.shift(na1, 0, 1);
                                let ih_ty = b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, dd)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, b.app2(d.nat_rem, na2, dd)),
                                        b.app1(c.int_nonneg, dd),
                                    ),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    let dd = b.var("dd");
                                    let sdd = b.app1(c.nat_succ, dd);
                                    b.lam(
                                        "_hb",
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, sdd),
                                        ),
                                        |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            b.app2(nat_rem_lt, na4, dd)
                                        },
                                    )
                                })
                            });
                            b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let nnb = b.app1(c.int_negsucc, nb);
                            b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), nnb), |b| {
                                let nb = b.var("nb");
                                let hb = b.var("hb");
                                let na2 = b.shift(na1, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nnb = b.app1(c.int_negsucc, nb);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                b.empty_elim(
                                    b.app2(
                                        c.int_lt,
                                        b.app2(d.int_rem, b.app1(c.int_nonneg, na2), nnb),
                                        nnb,
                                    ),
                                    absurd,
                                )
                            })
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let bb1 = b.shift(bb, 0, 1);
                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), bb1), |b| {
                            let na = b.var("na");
                            let hb = b.var("hb");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let sna = b.app1(c.nat_succ, na);
                            let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb2));
                            let rem = b.app1(c.int_neg, b.app1(c.int_nonneg, r));
                            let rem_le_0 = neg_nonneg_le_zero(b, c, o, r);
                            b.apps(b.c0(o.int_le_lt_trans), &[rem, z, bb2, rem_le_0, hb])
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 18. int_rem_gt_neg_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_neg b) (int_rem a b)
    let int_rem_gt_neg_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), bb),
                        b.app2(c.int_lt, b.app1(c.int_neg, bb), b.app2(d.int_rem, a, bb)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_zero), bb1),
                            b.app2(c.int_lt, b.app1(c.int_neg, bb1), b.app2(d.int_rem, x, bb1)),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let bb1 = b.shift(bb, 0, 1);
                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), bb1), |b| {
                            let na = b.var("na");
                            let hb = b.var("hb");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let neg_b = b.app1(c.int_neg, bb2);
                            // -b < -0 = 0 <= NonNeg (nat_rem na |b|)
                            let neg_b_lt_neg_0 = b.apps(b.c0(o.int_negate_order), &[z, bb2, hb]);
                            let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb2));
                            let rem = b.app1(c.int_nonneg, r);
                            let z_le_rem = zero_le_nonneg(b, c, o, r);
                            b.apps(
                                b.c0(o.int_lt_le_trans),
                                &[neg_b, z, rem, neg_b_lt_neg_0, z_le_rem],
                            )
                        })
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), y),
                                b.app2(
                                    c.int_lt,
                                    b.app1(c.int_neg, y),
                                    b.app2(d.int_rem, b.app1(c.int_negsucc, na1), y),
                                ),
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let motive_nb = b.lam("k", n, |b| {
                                let k = b.var("k");
                                let na2 = b.shift(na1, 0, 1);
                                let sna = b.app1(c.nat_succ, na2);
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, k)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, b.app1(c.int_nonneg, k)),
                                        b.app1(
                                            c.int_neg,
                                            b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, k)),
                                        ),
                                    ),
                                )
                            });
                            let nb_z = b.lam(
                                "hb",
                                b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                |b| {
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                    let sna = b.app1(c.nat_succ, na2);
                                    b.empty_elim(
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_neg, b.c0(c.int_zero)),
                                            b.app1(
                                                c.int_neg,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(d.nat_rem, sna, b.c0(c.nat_zero)),
                                                ),
                                            ),
                                        ),
                                        absurd,
                                    )
                                },
                            );
                            let nb_s = b.lam("dd", n, |b| {
                                let dd = b.var("dd");
                                let na2 = b.shift(na1, 0, 1);
                                let sna = b.app1(c.nat_succ, na2);
                                let ih_ty = b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, dd)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, b.app1(c.int_nonneg, dd)),
                                        b.app1(
                                            c.int_neg,
                                            b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, dd)),
                                        ),
                                    ),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    let dd = b.var("dd");
                                    let sdd = b.app1(c.nat_succ, dd);
                                    b.lam(
                                        "_hb",
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, sdd),
                                        ),
                                        |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            let sna = b.app1(c.nat_succ, na4);
                                            let sdd = b.app1(c.nat_succ, dd);
                                            let nr =
                                                b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, sdd));
                                            let nsdd = b.app1(c.int_nonneg, sdd);
                                            b.apps(
                                                b.c0(o.int_negate_order),
                                                &[nr, nsdd, b.app2(nat_rem_lt, sna, dd)],
                                            )
                                        },
                                    )
                                })
                            });
                            b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let nnb = b.app1(c.int_negsucc, nb);
                            b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), nnb), |b| {
                                let nb = b.var("nb");
                                let hb = b.var("hb");
                                let na2 = b.shift(na1, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nnb = b.app1(c.int_negsucc, nb);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                b.empty_elim(
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, nnb),
                                        b.app2(d.int_rem, b.app1(c.int_negsucc, na2), nnb),
                                    ),
                                    absurd,
                                )
                            })
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // Helper for the two negative-divisor remainder bounds: int_rem a b = int_rem a (int_neg b)!
    // Proof: int_abs_nat (int_neg b) = int_abs_nat b (by int_rec on b; for NonNeg 0 both are 0,
    // for NonNeg (S k) both are S k, for NegSucc k both are S k).
    let int_rem_neg_divisor = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(
                        i,
                        b.app2(d.int_rem, a, b.app1(c.int_neg, bb)),
                        b.app2(d.int_rem, a, bb),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_b = b.lam("y", i, |b| {
                        let y = b.var("y");
                        let a1 = b.shift(a, 0, 1);
                        b.id(
                            i,
                            b.app2(d.int_rem, a1, b.app1(c.int_neg, y)),
                            b.app2(d.int_rem, a1, y),
                        )
                    });
                    let b_nonneg = b.lam("nb", n, |b| {
                        let nb = b.var("nb");
                        let a1 = b.shift(a, 0, 1);
                        let motive_nb = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let a2 = b.shift(a1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            b.id(
                                i,
                                b.app2(d.int_rem, a2, b.app1(c.int_neg, nk)),
                                b.app2(d.int_rem, a2, nk),
                            )
                        });
                        let nb_z = b.refl(i, b.app2(d.int_rem, a1, b.c0(c.int_zero)));
                        let nb_s = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let a2 = b.shift(a1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            let ih_ty = b.id(
                                i,
                                b.app2(d.int_rem, a2, b.app1(c.int_neg, nk)),
                                b.app2(d.int_rem, a2, nk),
                            );
                            b.lam("_ih", ih_ty, |b| {
                                let k = b.var("k");
                                let a3 = b.shift(a1, 0, 2);
                                // int_abs_nat (int_neg (NonNeg (S k))) = int_abs_nat (NegSucc k) = S k = int_abs_nat (NonNeg (S k))
                                let sk = b.app1(c.nat_succ, k);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let motive_a = b.lam("x", i, |b| {
                                    let x = b.var("x");
                                    let nsk1 = b.shift(nsk, 0, 1);
                                    b.id(
                                        i,
                                        b.app2(d.int_rem, x, b.app1(c.int_neg, nsk1)),
                                        b.app2(d.int_rem, x, nsk1),
                                    )
                                });
                                let a_nn = b.lam("na", n, |b| {
                                    let na = b.var("na");
                                    let sk1 = b.shift(sk, 0, 1);
                                    b.refl(i, b.app1(c.int_nonneg, b.app2(d.nat_rem, na, sk1)))
                                });
                                let a_ns = b.lam("na", n, |b| {
                                    let na = b.var("na");
                                    let sk1 = b.shift(sk, 0, 1);
                                    b.refl(
                                        i,
                                        b.app1(
                                            c.int_neg,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_rem, b.app1(c.nat_succ, na), sk1),
                                            ),
                                        ),
                                    )
                                });
                                b.apps(irec, &[motive_a, a_nn, a_ns, a3])
                            })
                        });
                        b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                    });
                    let b_negsucc = b.lam("nb", n, |b| {
                        let nb = b.var("nb");
                        let a1 = b.shift(a, 0, 1);
                        let snb = b.app1(c.nat_succ, nb);
                        let nnb = b.app1(c.int_negsucc, nb);
                        let motive_a = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let nnb1 = b.shift(nnb, 0, 1);
                            b.id(
                                i,
                                b.app2(d.int_rem, x, b.app1(c.int_neg, nnb1)),
                                b.app2(d.int_rem, x, nnb1),
                            )
                        });
                        let a_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let snb1 = b.shift(snb, 0, 1);
                            b.refl(i, b.app1(c.int_nonneg, b.app2(d.nat_rem, na, snb1)))
                        });
                        let a_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let snb1 = b.shift(snb, 0, 1);
                            b.refl(
                                i,
                                b.app1(
                                    c.int_neg,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(d.nat_rem, b.app1(c.nat_succ, na), snb1),
                                    ),
                                ),
                            )
                        });
                        b.apps(irec, &[motive_a, a_nn, a_ns, a1])
                    });
                    b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb])
                })
            })
        },
    )?;

    let pos_from_one_le = |b: &Builder<'_>, bb: TermHandle, h_1b: TermHandle| -> TermHandle {
        let z = b.c0(c.int_zero);
        let one = b.c0(c.int_one);
        let z_plus_1 = b.app2(c.int_add, z, one);
        let eq = b.app1(o.int_add_zero_left, one);
        let le_01 = b.apps(
            b.c0(o.int_le_subst_left),
            &[
                one,
                z_plus_1,
                bb,
                b.sym(b.c0(c.int), z_plus_1, one, eq),
                h_1b,
            ],
        );
        b.apps(b.c0(o.int_add_one_le_to_lt), &[z, bb, le_01])
    };

    // Helper: from `b <= -1` derive `b < 0`.
    let neg_from_le_neg_one = |b: &Builder<'_>, bb: TermHandle, h_bm1: TermHandle| -> TermHandle {
        let z = b.c0(c.int_zero);
        let m1 = b.c0(c.int_neg_one);
        // -1 < 0: (-1 + 1) + 0 = 0
        let m1_lt_0 = b.ascribe(
            b.app2(c.int_lt, m1, z),
            b.pair(b.c0(c.nat_zero), b.refl(b.c0(c.int), z)),
        );
        b.apps(b.c0(o.int_le_lt_trans), &[bb, m1, z, h_bm1, m1_lt_0])
    };

    // Helper: `int_lt u v` -> `int_lt (y + u) (y + v)`.
    let add_lt_right = |b: &Builder<'_>,
                        y: TermHandle,
                        u: TermHandle,
                        v: TermHandle,
                        h_uv: TermHandle|
     -> TermHandle {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let u1 = b.app2(c.int_add, u, one);
        let yu = b.app2(c.int_add, y, u);
        let yv = b.app2(c.int_add, y, v);
        let y_u1 = b.app2(c.int_add, y, u1);
        let yu_1 = b.app2(c.int_add, yu, one);
        let u1_le_v = b.apps(b.c0(o.int_lt_to_add_one_le), &[u, v, h_uv]);
        let le_y_u1 = b.apps(
            b.c0(o.int_add_monotone_both),
            &[y, y, u1, v, b.app1(o.int_le_refl, y), u1_le_v],
        );
        let eq_assoc = b.sym(i, yu_1, y_u1, b.apps(b.c0(o.int_add_assoc), &[y, u, one]));
        let le_yu_1 = b.apps(
            b.c0(o.int_le_subst_left),
            &[y_u1, yu_1, yv, eq_assoc, le_y_u1],
        );
        b.apps(b.c0(o.int_add_one_le_to_lt), &[yu, yv, le_yu_1])
    };

    // Helper: `int_le x y` and `int_lt u v` -> `int_lt (x + u) (y + v)`.
    let add_le_lt = |b: &Builder<'_>,
                     x: TermHandle,
                     y: TermHandle,
                     u: TermHandle,
                     v: TermHandle,
                     h_xy: TermHandle,
                     h_uv: TermHandle|
     -> TermHandle {
        let xu = b.app2(c.int_add, x, u);
        let yu = b.app2(c.int_add, y, u);
        let yv = b.app2(c.int_add, y, v);
        let le_step = b.apps(
            b.c0(o.int_add_monotone_both),
            &[x, y, u, u, h_xy, b.app1(o.int_le_refl, u)],
        );
        let lt_step = add_lt_right(b, y, u, v, h_uv);
        b.apps(b.c0(o.int_le_lt_trans), &[xu, yu, yv, le_step, lt_step])
    };

    // Helper: `int_mul (int_add u int_one) v = int_add (int_mul u v) v`.
    let mul_add_one_left = |b: &Builder<'_>, u: TermHandle, v: TermHandle| -> TermHandle {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let lhs = b.app2(c.int_mul, b.app2(c.int_add, u, one), v);
        let uv = b.app2(c.int_mul, u, v);
        let one_v = b.app2(c.int_mul, one, v);
        let s1 = b.app2(c.int_add, uv, one_v);
        let rhs = b.app2(c.int_add, uv, v);
        let add_uv = b.lam("_z", i, |b| {
            b.app2(c.int_add, b.shift(uv, 0, 1), b.var("_z"))
        });
        let e1 = b.apps(b.c0(m.int_mul_distrib_add_right), &[u, one, v]);
        let e2 = b.cong(i, i, add_uv, one_v, v, b.app1(m.int_mul_one_left, v));
        b.trans(i, lhs, s1, rhs, e1, e2)
    };

    // Helper: `(x + y) + (-y) = x`.
    let add_cancel_neg_right = |b: &Builder<'_>, x: TermHandle, y: TermHandle| -> TermHandle {
        let i = b.c0(c.int);
        let ny = b.app1(c.int_neg, y);
        let lhs = b.app2(c.int_add, b.app2(c.int_add, x, y), ny);
        let s1 = b.app2(c.int_add, x, b.app2(c.int_add, y, ny));
        let s2 = b.app2(c.int_add, x, b.c0(c.int_zero));
        let add_x = b.lam("_z", i, |b| {
            b.app2(c.int_add, b.shift(x, 0, 1), b.var("_z"))
        });
        let e1 = b.apps(b.c0(o.int_add_assoc), &[x, y, ny]);
        let e2 = b.cong(
            i,
            i,
            add_x,
            b.app2(c.int_add, y, ny),
            b.c0(c.int_zero),
            b.app1(o.int_add_neg_right, y),
        );
        let e3 = b.app1(o.int_add_zero_right, x);
        b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (x, e3)])
    };

    // 19. int_quot_bound_pos_upper : Π(b a c : Int). int_le int_one b -> int_le a (int_mul c b) -> int_le (int_quot a b) c
    let int_quot_bound_pos_upper = push_def(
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
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_one), bb),
                            b.arrow(
                                b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)),
                                b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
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
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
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
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let c1 = b.app2(c.int_add, cc2, b.c0(c.int_one));
                                        let c1b = b.app2(c.int_mul, c1, bb2);
                                        let cb_plus_b = b.app2(c.int_add, cb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let h_pos = pos_from_one_le(b, bb2, hb2);
                                        let c1_le_q = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[cc2, q2, h_c_lt_q],
                                        );
                                        let c1b_le_qb = b.apps(
                                            b.c0(m.int_mul_monotone_pos),
                                            &[c1, q2, bb2, c1_le_q, hb2],
                                        );
                                        let cbb_le_qb = b.apps(
                                            b.c0(o.int_le_subst_left),
                                            &[
                                                c1b,
                                                cb_plus_b,
                                                qb,
                                                mul_add_one_left(b, cc2, bb2),
                                                c1b_le_qb,
                                            ],
                                        );
                                        let nb_lt_r =
                                            b.apps(b.c0(int_rem_gt_neg_pos), &[a2, bb2, h_pos]);
                                        let raw_lt = add_le_lt(
                                            b, cb_plus_b, qb, neg_b, r2, cbb_le_qb, nb_lt_r,
                                        );
                                        let lhs_lt = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                cb,
                                                b.app2(c.int_add, qb, r2),
                                                add_cancel_neg_right(b, cb, bb2),
                                                raw_lt,
                                            ],
                                        );
                                        let cb_lt_a = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                cb,
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                lhs_lt,
                                            ],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[a2, cb, a2, ha2, cb_lt_a],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, q2, cc2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 20. int_quot_bound_pos_lower : Π(b a c : Int). int_le int_one b -> int_le (int_mul c b) a -> int_le c (int_quot a b)
    let int_quot_bound_pos_lower = push_def(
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
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_one), bb),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a),
                                b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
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
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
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
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let q1 = b.app2(c.int_add, q2, b.c0(c.int_one));
                                        let q1b = b.app2(c.int_mul, q1, bb2);
                                        let qb_plus_b = b.app2(c.int_add, qb, bb2);
                                        let h_pos = pos_from_one_le(b, bb2, hb2);
                                        let q1_le_c = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[q2, cc2, h_q_lt_c],
                                        );
                                        let q1b_le_cb = b.apps(
                                            b.c0(m.int_mul_monotone_pos),
                                            &[q1, cc2, bb2, q1_le_c, hb2],
                                        );
                                        let qbb_le_cb = b.apps(
                                            b.c0(o.int_le_subst_left),
                                            &[
                                                q1b,
                                                qb_plus_b,
                                                cb,
                                                mul_add_one_left(b, q2, bb2),
                                                q1b_le_cb,
                                            ],
                                        );
                                        let r_lt_b =
                                            b.apps(b.c0(int_rem_lt_pos), &[a2, bb2, h_pos]);
                                        let qr_lt_qb = add_lt_right(b, qb, r2, bb2, r_lt_b);
                                        let a_lt_qb = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                qb_plus_b,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                qr_lt_qb,
                                            ],
                                        );
                                        let a_lt_cb = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, qb_plus_b, cb, a_lt_qb, qbb_le_cb],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, cb, a2, a_lt_cb, ha2],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, cc2, q2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 21. int_quot_bound_neg_upper : Π(b a c : Int). int_le b int_neg_one -> int_le (int_mul c b) a -> int_le (int_quot a b) c
    let int_quot_bound_neg_upper = push_def(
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
                        b.arrow(
                            b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a),
                                b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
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
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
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
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let c1 = b.app2(c.int_add, cc2, b.c0(c.int_one));
                                        let c1b = b.app2(c.int_mul, c1, bb2);
                                        let cb_plus_b = b.app2(c.int_add, cb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let h_neg = neg_from_le_neg_one(b, bb2, hb2);
                                        let h_neg_pos = b.apps(
                                            b.c0(o.int_negate_order),
                                            &[bb2, b.c0(c.int_zero), h_neg],
                                        );
                                        let c1_le_q = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[cc2, q2, h_c_lt_q],
                                        );
                                        let qb_le_c1b = b.apps(
                                            b.c0(m.int_mul_antitone_neg),
                                            &[c1, q2, bb2, c1_le_q, hb2],
                                        );
                                        let qb_le_cbb = b.apps(
                                            b.c0(o.int_le_subst_right),
                                            &[
                                                qb,
                                                c1b,
                                                cb_plus_b,
                                                mul_add_one_left(b, cc2, bb2),
                                                qb_le_c1b,
                                            ],
                                        );
                                        // r = int_rem a b = int_rem a (-b) < -b
                                        let r_neg_lt =
                                            b.apps(b.c0(int_rem_lt_pos), &[a2, neg_b, h_neg_pos]);
                                        let r_lt_nb = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(d.int_rem, a2, neg_b),
                                                r2,
                                                neg_b,
                                                b.app2(int_rem_neg_divisor, a2, bb2),
                                                r_neg_lt,
                                            ],
                                        );
                                        let raw_lt = add_le_lt(
                                            b, qb, cb_plus_b, r2, neg_b, qb_le_cbb, r_lt_nb,
                                        );
                                        let a_lt_raw = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                raw_lt,
                                            ],
                                        );
                                        let a_lt_cb = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                a2,
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                cb,
                                                add_cancel_neg_right(b, cb, bb2),
                                                a_lt_raw,
                                            ],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, cb, a2, a_lt_cb, ha2],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, q2, cc2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 22. int_quot_bound_neg_lower : Π(b a c : Int). int_le b int_neg_one -> int_le a (int_mul c b) -> int_le c (int_quot a b)
    let int_quot_bound_neg_lower = push_def(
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
                        b.arrow(
                            b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                            b.arrow(
                                b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)),
                                b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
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
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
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
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let q1 = b.app2(c.int_add, q2, b.c0(c.int_one));
                                        let q1b = b.app2(c.int_mul, q1, bb2);
                                        let qb_plus_b = b.app2(c.int_add, qb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let neg_neg_b = b.app1(c.int_neg, neg_b);
                                        let h_neg = neg_from_le_neg_one(b, bb2, hb2);
                                        let h_neg_pos = b.apps(
                                            b.c0(o.int_negate_order),
                                            &[bb2, b.c0(c.int_zero), h_neg],
                                        );
                                        let q1_le_c = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[q2, cc2, h_q_lt_c],
                                        );
                                        let cb_le_q1b = b.apps(
                                            b.c0(m.int_mul_antitone_neg),
                                            &[q1, cc2, bb2, q1_le_c, hb2],
                                        );
                                        let cb_le_qbb = b.apps(
                                            b.c0(o.int_le_subst_right),
                                            &[
                                                cb,
                                                q1b,
                                                qb_plus_b,
                                                mul_add_one_left(b, q2, bb2),
                                                cb_le_q1b,
                                            ],
                                        );
                                        // b = -(-b) < int_rem a (-b) = int_rem a b = r
                                        let nnb_lt_rneg = b.apps(
                                            b.c0(int_rem_gt_neg_pos),
                                            &[a2, neg_b, h_neg_pos],
                                        );
                                        let b_lt_rneg = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                neg_neg_b,
                                                bb2,
                                                b.app2(d.int_rem, a2, neg_b),
                                                b.app1(o.int_neg_neg, bb2),
                                                nnb_lt_rneg,
                                            ],
                                        );
                                        let b_lt_r = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                bb2,
                                                b.app2(d.int_rem, a2, neg_b),
                                                r2,
                                                b.app2(int_rem_neg_divisor, a2, bb2),
                                                b_lt_rneg,
                                            ],
                                        );
                                        let qbb_lt_qr = add_lt_right(b, qb, bb2, r2, b_lt_r);
                                        let qbb_lt_a = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                qb_plus_b,
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                qbb_lt_qr,
                                            ],
                                        );
                                        let cb_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[cb, qb_plus_b, a2, cb_le_qbb, qbb_lt_a],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[a2, cb, a2, ha2, cb_lt_a],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, cc2, q2), absurd)
                                    },
                                )
                            })
                        })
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
