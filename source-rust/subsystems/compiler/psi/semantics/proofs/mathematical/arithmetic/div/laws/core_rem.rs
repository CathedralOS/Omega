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
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
) -> Option<DivCoreRemLaws> {
    // 1. nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_add_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_add, a, b.c0(c.nat_zero)), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_add, a, b.c0(c.nat_zero)), a)
            });
            let z = b.refl(n, b.c0(c.nat_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.id(n, b.app2(c.nat_add, k, b.c0(c.nat_zero)), k);
                b.lam("ih", ih_ty, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    b.cong(
                        n,
                        n,
                        b.c0(c.nat_succ),
                        b.app2(c.nat_add, k, b.c0(c.nat_zero)),
                        k,
                        ih,
                    )
                })
            });
            b.lam("a", n, |b| b.apps(nrec, &[motive, z, s, b.var("a")]))
        },
    )?;

    // 2. nat_add_succ_right : Π(a b : Nat). Id Nat (nat_add a (S b)) (S (nat_add a b))
    let nat_add_succ_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(
                        n,
                        b.app2(c.nat_add, a, b.app1(c.nat_succ, bb)),
                        b.app1(c.nat_succ, b.app2(c.nat_add, a, bb)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(
                            n,
                            b.app2(c.nat_add, k, b.app1(c.nat_succ, bb1)),
                            b.app1(c.nat_succ, b.app2(c.nat_add, k, bb1)),
                        )
                    });
                    let z = b.refl(n, b.app1(c.nat_succ, bb));
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let ih_ty = b.id(
                            n,
                            b.app2(c.nat_add, k, b.app1(c.nat_succ, bb1)),
                            b.app1(c.nat_succ, b.app2(c.nat_add, k, bb1)),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let bb2 = b.shift(bb, 0, 2);
                            b.cong(
                                n,
                                n,
                                b.c0(c.nat_succ),
                                b.app2(c.nat_add, k, b.app1(c.nat_succ, bb2)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, k, bb2)),
                                ih,
                            )
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 3. nat_add_comm : Π(a b : Nat). Id Nat (nat_add a b) (nat_add b a)
    let nat_add_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(n, b.app2(c.nat_add, a, bb), b.app2(c.nat_add, bb, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(n, b.app2(c.nat_add, k, bb1), b.app2(c.nat_add, bb1, k))
                    });
                    let z = b.sym(
                        n,
                        b.app2(c.nat_add, bb, b.c0(c.nat_zero)),
                        bb,
                        b.app1(nat_add_zero_right, bb),
                    );
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let ih_ty = b.id(n, b.app2(c.nat_add, k, bb1), b.app2(c.nat_add, bb1, k));
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let bb2 = b.shift(bb, 0, 2);
                            let e1 = b.cong(
                                n,
                                n,
                                b.c0(c.nat_succ),
                                b.app2(c.nat_add, k, bb2),
                                b.app2(c.nat_add, bb2, k),
                                ih,
                            );
                            let e2 = b.sym(
                                n,
                                b.app2(c.nat_add, bb2, b.app1(c.nat_succ, k)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, bb2, k)),
                                b.app2(nat_add_succ_right, bb2, k),
                            );
                            b.trans(
                                n,
                                b.app1(c.nat_succ, b.app2(c.nat_add, k, bb2)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, bb2, k)),
                                b.app2(c.nat_add, bb2, b.app1(c.nat_succ, k)),
                                e1,
                                e2,
                            )
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 4. nat_div_rem_spec : Π(a b : Nat). Id Nat (nat_add (nat_mul (nat_div a b) b) (nat_rem a b)) a
    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let q = b.app2(d.nat_div, a, bb);
                    let r = b.app2(d.nat_rem, a, bb);
                    b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb), r), a)
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let q = b.app2(d.nat_div, k, bb1);
                        let r = b.app2(d.nat_rem, k, bb1);
                        b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb1), r), k)
                    });
                    let z = b.refl(n, b.c0(c.nat_zero));
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let q = b.app2(d.nat_div, k, bb1);
                        let r = b.app2(d.nat_rem, k, bb1);
                        let ih_ty = b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb1), r), k);
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let bb2 = b.shift(bb, 0, 2);
                            let q = b.app2(d.nat_div, k, bb2);
                            let r = b.app2(d.nat_rem, k, bb2);
                            let sr = b.app1(c.nat_succ, r);
                            let sq = b.app1(c.nat_succ, q);
                            let eq_bool = b.app2(cmp.nat_eq_bool, sr, bb2);
                            let cm_n = b.lam("_", two, |_| n);
                            let case_motive = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let eq_b = b.shift(eq_bool, 0, 1);
                                let q1 = b.shift(q, 0, 1);
                                let sq1 = b.shift(sq, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let bb3 = b.shift(bb2, 0, 1);
                                let k1 = b.shift(k, 0, 1);
                                let cm1 = b.shift(cm_n, 0, 1);
                                let q_res = b.case_two(cm1, q1, sq1, t);
                                let r_res = b.case_two(cm1, sr1, b.c0(c.nat_zero), t);
                                let goal = b.id(
                                    n,
                                    b.app2(c.nat_add, b.app2(c.nat_mul, q_res, bb3), r_res),
                                    b.app1(c.nat_succ, k1),
                                );
                                b.arrow(b.id(two, eq_b, t), goal)
                            });
                            let zero_branch = b.lam("_h", b.id(two, eq_bool, b.two_zero()), |b| {
                                let k = b.var("k");
                                let ih = b.var("ih");
                                let bb3 = b.shift(bb2, 0, 1);
                                let q = b.app2(d.nat_div, k, bb3);
                                let r = b.app2(d.nat_rem, k, bb3);
                                let qb = b.app2(c.nat_mul, q, bb3);
                                let e1 = b.app2(nat_add_succ_right, qb, r);
                                let e2 =
                                    b.cong(n, n, b.c0(c.nat_succ), b.app2(c.nat_add, qb, r), k, ih);
                                b.trans(
                                    n,
                                    b.app2(c.nat_add, qb, b.app1(c.nat_succ, r)),
                                    b.app1(c.nat_succ, b.app2(c.nat_add, qb, r)),
                                    b.app1(c.nat_succ, k),
                                    e1,
                                    e2,
                                )
                            });
                            let one_branch = b.lam("h", b.id(two, eq_bool, b.two_one()), |b| {
                                let k = b.var("k");
                                let ih = b.var("ih");
                                let h = b.var("h");
                                let bb3 = b.shift(bb2, 0, 1);
                                let q = b.app2(d.nat_div, k, bb3);
                                let r = b.app2(d.nat_rem, k, bb3);
                                let sr = b.app1(c.nat_succ, r);
                                let qb = b.app2(c.nat_mul, q, bb3);
                                let b_plus_qb = b.app2(c.nat_add, bb3, qb);
                                let lhs = b.app2(c.nat_add, b_plus_qb, b.c0(c.nat_zero));
                                let s2 = b.app2(c.nat_add, qb, bb3);
                                let s3 = b.app2(c.nat_add, qb, sr);
                                let s4 = b.app1(c.nat_succ, b.app2(c.nat_add, qb, r));
                                let rhs = b.app1(c.nat_succ, k);
                                let e1 = b.app1(nat_add_zero_right, b_plus_qb);
                                let e2 = b.app2(nat_add_comm, bb3, qb);
                                let sr_eq_b =
                                    b.apps(b.c0(cmp.nat_eq_bool_true_to_eq), &[sr, bb3, h]);
                                let b_eq_sr = b.sym(n, sr, bb3, sr_eq_b);
                                let add_qb = b.lam("_z", n, |b| {
                                    b.app2(c.nat_add, b.shift(qb, 0, 1), b.var("_z"))
                                });
                                let e3 = b.cong(n, n, add_qb, bb3, sr, b_eq_sr);
                                let e4 = b.app2(nat_add_succ_right, qb, r);
                                let e5 =
                                    b.cong(n, n, b.c0(c.nat_succ), b.app2(c.nat_add, qb, r), k, ih);
                                b.trans_chain(
                                    n,
                                    lhs,
                                    &[(b_plus_qb, e1), (s2, e2), (s3, e3), (s4, e4), (rhs, e5)],
                                )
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

    // 5. int_quot_rem_eq : Π(a b : Int). Id Int (int_add (int_mul (int_quot a b) b) (int_rem a b)) a
    let int_quot_rem_eq = push_def(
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
                        b.app2(
                            c.int_add,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                            b.app2(d.int_rem, a, bb),
                        ),
                        a,
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(
                            i,
                            b.app2(
                                c.int_add,
                                b.app2(c.int_mul, b.app2(d.int_quot, x, bb1), bb1),
                                b.app2(d.int_rem, x, bb1),
                            ),
                            x,
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            let nna = b.app1(c.int_nonneg, na1);
                            b.id(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app2(c.int_mul, b.app2(d.int_quot, nna, y), y),
                                    b.app2(d.int_rem, nna, y),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, na1, nb)
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let snb = b.app1(c.nat_succ, nb);
                            let q = b.app2(d.nat_div, na1, snb);
                            let r = b.app2(d.nat_rem, na1, snb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nr = b.app1(c.int_nonneg, r);
                            let nsnb = b.app1(c.int_nonneg, snb);
                            let neg_q = b.app1(c.int_neg, nq);
                            let neg_nsnb = b.app1(c.int_neg, nsnb); // = NegSucc nb
                            // mul (-nq) (-nsnb) = - (mul (-nq) nsnb) = - (- (mul nq nsnb)) = mul nq nsnb
                            let m0 = b.app2(c.int_mul, neg_q, neg_nsnb);
                            let m1 = b.app1(c.int_neg, b.app2(c.int_mul, neg_q, nsnb));
                            let m2 =
                                b.app1(c.int_neg, b.app1(c.int_neg, b.app2(c.int_mul, nq, nsnb)));
                            let m3 = b.app2(c.int_mul, nq, nsnb);
                            let em1 = b.app2(m.int_mul_neg_right, neg_q, nsnb);
                            let em2 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_mul, neg_q, nsnb),
                                b.app1(c.int_neg, m3),
                                int_mul_neg_left(b, c, m, nq, nsnb),
                            );
                            let em3 = b.app1(o.int_neg_neg, m3);
                            let mul_eq = b.trans_chain(i, m0, &[(m1, em1), (m2, em2), (m3, em3)]);
                            let add_nr = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                            });
                            let e1 = b.cong(i, i, add_nr, m0, m3, mul_eq);
                            let e2 = nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, na1, snb);
                            b.trans(
                                i,
                                b.app2(c.int_add, m0, nr),
                                b.app2(c.int_add, m3, nr),
                                b.app1(c.int_nonneg, na1),
                                e1,
                                e2,
                            )
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            let nna = b.app1(c.int_negsucc, na1);
                            b.id(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app2(c.int_mul, b.app2(d.int_quot, nna, y), y),
                                    b.app2(d.int_rem, nna, y),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let sna = b.app1(c.nat_succ, na1);
                            let q = b.app2(d.nat_div, sna, nb);
                            let r = b.app2(d.nat_rem, sna, nb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nnb = b.app1(c.int_nonneg, nb);
                            let nr = b.app1(c.int_nonneg, r);
                            let mul_pos = b.app2(c.int_mul, nq, nnb);
                            let neg_q = b.app1(c.int_neg, nq);
                            let neg_r = b.app1(c.int_neg, nr);
                            let lhs = b.app2(c.int_add, b.app2(c.int_mul, neg_q, nnb), neg_r);
                            let s1 = b.app2(c.int_add, b.app1(c.int_neg, mul_pos), neg_r);
                            let s2 = b.app1(c.int_neg, b.app2(c.int_add, mul_pos, nr));
                            let rhs = b.app1(c.int_neg, b.app1(c.int_nonneg, sna)); // = NegSucc na1
                            let add_neg_r = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(neg_r, 0, 1))
                            });
                            let e1 = b.cong(
                                i,
                                i,
                                add_neg_r,
                                b.app2(c.int_mul, neg_q, nnb),
                                b.app1(c.int_neg, mul_pos),
                                int_mul_neg_left(b, c, m, nq, nnb),
                            );
                            let e2 = b.sym(i, s2, s1, b.app2(o.int_neg_add, mul_pos, nr));
                            let e3 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_add, mul_pos, nr),
                                b.app1(c.int_nonneg, sna),
                                nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, sna, nb),
                            );
                            b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let sna = b.app1(c.nat_succ, na1);
                            let snb = b.app1(c.nat_succ, nb);
                            let q = b.app2(d.nat_div, sna, snb);
                            let r = b.app2(d.nat_rem, sna, snb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nsnb = b.app1(c.int_nonneg, snb);
                            let nr = b.app1(c.int_nonneg, r);
                            let mul_pos = b.app2(c.int_mul, nq, nsnb);
                            let neg_nsnb = b.app1(c.int_neg, nsnb); // = NegSucc nb
                            let neg_r = b.app1(c.int_neg, nr);
                            let lhs = b.app2(c.int_add, b.app2(c.int_mul, nq, neg_nsnb), neg_r);
                            let s1 = b.app2(c.int_add, b.app1(c.int_neg, mul_pos), neg_r);
                            let s2 = b.app1(c.int_neg, b.app2(c.int_add, mul_pos, nr));
                            let rhs = b.app1(c.int_neg, b.app1(c.int_nonneg, sna));
                            let add_neg_r = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(neg_r, 0, 1))
                            });
                            let e1 = b.cong(
                                i,
                                i,
                                add_neg_r,
                                b.app2(c.int_mul, nq, neg_nsnb),
                                b.app1(c.int_neg, mul_pos),
                                b.app2(m.int_mul_neg_right, nq, nsnb),
                            );
                            let e2 = b.sym(i, s2, s1, b.app2(o.int_neg_add, mul_pos, nr));
                            let e3 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_add, mul_pos, nr),
                                b.app1(c.int_nonneg, sna),
                                nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, sna, snb),
                            );
                            b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 6. int_rem_nonneg : Π(a b : Int). int_le int_zero a -> int_le int_zero (int_rem a b)
    let int_rem_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.app2(c.int_le, z, b.app2(d.int_rem, a, bb)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, z, x),
                            b.app2(c.int_le, z, b.app2(d.int_rem, x, bb1)),
                        )
                    });
                    let nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, z, b.app1(c.int_nonneg, na));
                        b.lam("_h", h_ty, |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb, 0, 2);
                            let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb2));
                            zero_le_nonneg(b, c, o, r)
                        })
                    });
                    let negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, z, b.app1(c.int_negsucc, na));
                        b.lam("h", h_ty, |b| {
                            let na = b.var("na");
                            let h = b.var("h");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let absurd = zero_le_negsucc_absurd(b, c, o, na, h);
                            let target = b.app2(
                                c.int_le,
                                z,
                                b.app2(d.int_rem, b.app1(c.int_negsucc, na), bb2),
                            );
                            b.empty_elim(target, absurd)
                        })
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 7. int_rem_nonpos : Π(a b : Int). int_le a int_zero -> int_le (int_rem a b) int_zero
    let int_rem_nonpos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, a, z),
                        b.app2(c.int_le, b.app2(d.int_rem, a, bb), z),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, x, z),
                            b.app2(c.int_le, b.app2(d.int_rem, x, bb1), z),
                        )
                    });
                    let nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, b.app1(c.int_nonneg, na), z);
                        b.lam("h", h_ty, |b| {
                            let na = b.var("na");
                            let h = b.var("h");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let nna = b.app1(c.int_nonneg, na);
                            let ge_z = zero_le_nonneg(b, c, o, na);
                            let eq_z = b.apps(b.c0(o.int_le_antisym), &[nna, z, h, ge_z]);
                            let pred = b.lam("_x", i, |b| {
                                let x = b.var("_x");
                                let bb3 = b.shift(bb2, 0, 1);
                                b.app2(c.int_le, b.app2(d.int_rem, x, bb3), b.c0(c.int_zero))
                            });
                            b.transport(
                                i,
                                pred,
                                z,
                                nna,
                                b.sym(i, nna, z, eq_z),
                                b.app1(o.int_le_refl, z),
                            )
                        })
                    });
                    let negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, b.app1(c.int_negsucc, na), z);
                        b.lam("_h", h_ty, |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb, 0, 2);
                            let sna = b.app1(c.nat_succ, na);
                            let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb2));
                            neg_nonneg_le_zero(b, c, o, r)
                        })
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 8. nat_rem_le_dividend : Π(a b : Nat). int_le (NonNeg (nat_rem a b)) (NonNeg a)
    let nat_rem_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app2(d.nat_rem, a, bb)),
                        b.app1(c.int_nonneg, a),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let q = b.app2(d.nat_div, a, bb);
                    let r = b.app2(d.nat_rem, a, bb);
                    let qb = b.app2(c.nat_mul, q, bb);
                    let nr = b.app1(c.int_nonneg, r);
                    let nqb = b.app1(c.int_nonneg, qb);
                    let na = b.app1(c.int_nonneg, a);
                    let e1 = b.app2(o.int_add_comm, nr, nqb);
                    let e2 = b.app2(o.int_add_nonneg_add, qb, r);
                    let e3 = b.cong(
                        n,
                        i,
                        b.c0(c.int_nonneg),
                        b.app2(c.nat_add, qb, r),
                        a,
                        b.app2(nat_div_rem_spec, a, bb),
                    );
                    let eq = b.trans_chain(
                        i,
                        b.app2(c.int_add, nr, nqb),
                        &[
                            (b.app2(c.int_add, nqb, nr), e1),
                            (b.app1(c.int_nonneg, b.app2(c.nat_add, qb, r)), e2),
                            (na, e3),
                        ],
                    );
                    b.ascribe(b.app2(c.int_le, nr, na), b.pair(qb, eq))
                })
            })
        },
    )?;

    // 9. int_rem_le_upper : Π(a b u : Int). int_le a u -> int_le int_zero u -> int_le (int_rem a b) u
    let int_rem_le_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("u", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let u = b.var("u");
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, a, u),
                            b.arrow(
                                b.app2(c.int_le, z, u),
                                b.app2(c.int_le, b.app2(d.int_rem, a, bb), u),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("u", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let u = b.var("u");
                        let motive = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let bb1 = b.shift(bb, 0, 1);
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.arrow(
                                b.app2(c.int_le, x, u1),
                                b.arrow(
                                    b.app2(c.int_le, z, u1),
                                    b.app2(c.int_le, b.app2(d.int_rem, x, bb1), u1),
                                ),
                            )
                        });
                        let nonneg = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "h_au",
                                b.app2(c.int_le, b.app1(c.int_nonneg, na), u1),
                                |b| {
                                    let u2 = b.shift(u, 0, 2);
                                    b.lam("_h_0u", b.app2(c.int_le, z, u2), |b| {
                                        let na = b.var("na");
                                        let h_au = b.var("h_au");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let u3 = b.shift(u, 0, 3);
                                        let ad = b.app1(d.int_abs_nat, bb3);
                                        let rem = b.app1(c.int_nonneg, b.app2(d.nat_rem, na, ad));
                                        let nna = b.app1(c.int_nonneg, na);
                                        b.apps(
                                            b.c0(o.int_le_trans),
                                            &[
                                                rem,
                                                nna,
                                                u3,
                                                b.app2(nat_rem_le_dividend, na, ad),
                                                h_au,
                                            ],
                                        )
                                    })
                                },
                            )
                        });
                        let negsucc = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "_h_au",
                                b.app2(c.int_le, b.app1(c.int_negsucc, na), u1),
                                |b| {
                                    let u2 = b.shift(u, 0, 2);
                                    b.lam("h_0u", b.app2(c.int_le, z, u2), |b| {
                                        let na = b.var("na");
                                        let h_0u = b.var("h_0u");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let u3 = b.shift(u, 0, 3);
                                        let z = b.c0(c.int_zero);
                                        let sna = b.app1(c.nat_succ, na);
                                        let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb3));
                                        let rem = b.app1(c.int_neg, b.app1(c.int_nonneg, r));
                                        let rem_le_0 = neg_nonneg_le_zero(b, c, o, r);
                                        b.apps(b.c0(o.int_le_trans), &[rem, z, u3, rem_le_0, h_0u])
                                    })
                                },
                            )
                        });
                        b.apps(irec, &[motive, nonneg, negsucc, a])
                    })
                })
            })
        },
    )?;

    // 10. int_rem_ge_lower : Π(a b l : Int). int_le l a -> int_le l int_zero -> int_le l (int_rem a b)
    let int_rem_ge_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("l", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let l = b.var("l");
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, l, a),
                            b.arrow(
                                b.app2(c.int_le, l, z),
                                b.app2(c.int_le, l, b.app2(d.int_rem, a, bb)),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("l", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let l = b.var("l");
                        let motive = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let bb1 = b.shift(bb, 0, 1);
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.arrow(
                                b.app2(c.int_le, l1, x),
                                b.arrow(
                                    b.app2(c.int_le, l1, z),
                                    b.app2(c.int_le, l1, b.app2(d.int_rem, x, bb1)),
                                ),
                            )
                        });
                        let nonneg = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "_h_la",
                                b.app2(c.int_le, l1, b.app1(c.int_nonneg, na)),
                                |b| {
                                    let l2 = b.shift(l, 0, 2);
                                    b.lam("h_l0", b.app2(c.int_le, l2, z), |b| {
                                        let na = b.var("na");
                                        let h_l0 = b.var("h_l0");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let l3 = b.shift(l, 0, 3);
                                        let z = b.c0(c.int_zero);
                                        let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb3));
                                        let rem = b.app1(c.int_nonneg, r);
                                        let z_le_rem = zero_le_nonneg(b, c, o, r);
                                        b.apps(b.c0(o.int_le_trans), &[l3, z, rem, h_l0, z_le_rem])
                                    })
                                },
                            )
                        });
                        let negsucc = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "h_la",
                                b.app2(c.int_le, l1, b.app1(c.int_negsucc, na)),
                                |b| {
                                    let l2 = b.shift(l, 0, 2);
                                    b.lam("_h_l0", b.app2(c.int_le, l2, z), |b| {
                                        let na = b.var("na");
                                        let h_la = b.var("h_la");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let l3 = b.shift(l, 0, 3);
                                        let sna = b.app1(c.nat_succ, na);
                                        let ad = b.app1(d.int_abs_nat, bb3);
                                        let r = b.app2(d.nat_rem, sna, ad);
                                        let nr = b.app1(c.int_nonneg, r);
                                        let nsna = b.app1(c.int_nonneg, sna);
                                        let r_le_sna = b.app2(nat_rem_le_dividend, sna, ad);
                                        // int_neg nsna is definitionally NegSucc na
                                        let neg_le =
                                            int_neg_le_antitone(b, c, o, nr, nsna, r_le_sna);
                                        let rem = b.app1(c.int_neg, nr);
                                        b.apps(
                                            b.c0(o.int_le_trans),
                                            &[l3, b.app1(c.int_negsucc, na), rem, h_la, neg_le],
                                        )
                                    })
                                },
                            )
                        });
                        b.apps(irec, &[motive, nonneg, negsucc, a])
                    })
                })
            })
        },
    )?;

    // 11. nat_div_le_dividend : Π(a d : Nat). int_le (NonNeg (nat_div a (S d))) (NonNeg a)
    let nat_div_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app2(d.nat_div, a, b.app1(c.nat_succ, dd))),
                        b.app1(c.int_nonneg, a),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    let sdd = b.app1(c.nat_succ, dd);
                    let q = b.app2(d.nat_div, a, sdd);
                    let r = b.app2(d.nat_rem, a, sdd);
                    let qd = b.app2(c.nat_mul, q, dd);
                    let w = b.app2(c.nat_add, qd, r);
                    let nq = b.app1(c.int_nonneg, q);
                    let ndd = b.app1(c.int_nonneg, dd);
                    let nsdd = b.app1(c.int_nonneg, sdd);
                    let nqd = b.app1(c.int_nonneg, qd);
                    let nr = b.app1(c.int_nonneg, r);
                    let nw = b.app1(c.int_nonneg, w);
                    let na = b.app1(c.int_nonneg, a);
                    // nq + NonNeg (qd + r) = nq + (nqd + nr) = (nq + nqd) + nr = (nqd + nq) + nr
                    // = (int_mul nq ndd + nq) + nr = int_mul nq nsdd + nr = na
                    let lhs = b.app2(c.int_add, nq, nw);
                    let s1 = b.app2(c.int_add, nq, b.app2(c.int_add, nqd, nr));
                    let s2 = b.app2(c.int_add, b.app2(c.int_add, nq, nqd), nr);
                    let s3 = b.app2(c.int_add, b.app2(c.int_add, nqd, nq), nr);
                    let mul_q_dd = b.app2(c.int_mul, nq, ndd);
                    let s4 = b.app2(c.int_add, b.app2(c.int_add, mul_q_dd, nq), nr);
                    let s5 = b.app2(c.int_add, b.app2(c.int_mul, nq, nsdd), nr);
                    let add_nq = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.shift(nq, 0, 1), b.var("_z"))
                    });
                    let add_nr_r = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                    });
                    let add_nq_r = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.var("_z"), b.shift(nq, 0, 1))
                    });
                    let e1 = b.cong(
                        i,
                        i,
                        add_nq,
                        nw,
                        b.app2(c.int_add, nqd, nr),
                        b.sym(
                            i,
                            b.app2(c.int_add, nqd, nr),
                            nw,
                            b.app2(o.int_add_nonneg_add, qd, r),
                        ),
                    );
                    let e2 = b.sym(i, s2, s1, b.apps(b.c0(o.int_add_assoc), &[nq, nqd, nr]));
                    let e3 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, nq, nqd),
                        b.app2(c.int_add, nqd, nq),
                        b.app2(o.int_add_comm, nq, nqd),
                    );
                    let e4 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, nqd, nq),
                        b.app2(c.int_add, mul_q_dd, nq),
                        b.cong(
                            i,
                            i,
                            add_nq_r,
                            nqd,
                            mul_q_dd,
                            b.sym(i, mul_q_dd, nqd, b.app2(m.int_mul_nonneg_nat, q, dd)),
                        ),
                    );
                    // int_succ (NonNeg dd) is definitionally NonNeg (Succ dd)
                    let e5 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, mul_q_dd, nq),
                        b.app2(c.int_mul, nq, nsdd),
                        b.sym(
                            i,
                            b.app2(c.int_mul, nq, nsdd),
                            b.app2(c.int_add, mul_q_dd, nq),
                            b.app2(m.int_mul_succ_right, nq, ndd),
                        ),
                    );
                    let e6 = nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, a, sdd);
                    let eq = b.trans_chain(
                        i,
                        lhs,
                        &[(s1, e1), (s2, e2), (s3, e3), (s4, e4), (s5, e5), (na, e6)],
                    );
                    b.ascribe(b.app2(c.int_le, nq, na), b.pair(w, eq))
                })
            })
        },
    )?;

    // 12. int_quot_le_dividend : Π(a b : Int). int_le int_zero a -> int_lt int_zero b -> int_le (int_quot a b) a
    let int_quot_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_lt, z, bb),
                            b.app2(c.int_le, b.app2(d.int_quot, a, bb), a),
                        ),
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
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, z, x),
                            b.arrow(
                                b.app2(c.int_lt, z, bb1),
                                b.app2(c.int_le, b.app2(d.int_quot, x, bb1), x),
                            ),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.lam("_ha", b.app2(c.int_le, z, b.app1(c.int_nonneg, na)), |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb1, 0, 1);
                            let motive_b = b.lam("y", i, |b| {
                                let y = b.var("y");
                                let na1 = b.shift(na, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nna = b.app1(c.int_nonneg, na1);
                                b.arrow(
                                    b.app2(c.int_lt, z, y),
                                    b.app2(c.int_le, b.app2(d.int_quot, nna, y), nna),
                                )
                            });
                            let b_nonneg = b.lam("nb", n, |b| {
                                let na1 = b.shift(na, 0, 1);
                                let nb = b.var("nb");
                                let motive_nb = b.lam("k", n, |b| {
                                    let k = b.var("k");
                                    let na2 = b.shift(na1, 0, 1);
                                    let z = b.c0(c.int_zero);
                                    let nna = b.app1(c.int_nonneg, na2);
                                    let nk = b.app1(c.int_nonneg, k);
                                    b.arrow(
                                        b.app2(c.int_lt, z, nk),
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(d.nat_div, na2, k)),
                                            nna,
                                        ),
                                    )
                                });
                                let nb_z = b.lam(
                                    "hb",
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                    |b| {
                                        let na2 = b.shift(na1, 0, 1);
                                        let hb = b.var("hb");
                                        let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                        let target = b.app2(
                                            c.int_le,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_div, na2, b.c0(c.nat_zero)),
                                            ),
                                            b.app1(c.int_nonneg, na2),
                                        );
                                        b.empty_elim(target, absurd)
                                    },
                                );
                                let nb_s = b.lam("dd", n, |b| {
                                    let dd = b.var("dd");
                                    let na2 = b.shift(na1, 0, 1);
                                    let ih_ty = b.arrow(
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, dd),
                                        ),
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(d.nat_div, na2, dd)),
                                            b.app1(c.int_nonneg, na2),
                                        ),
                                    );
                                    b.lam("_ih", ih_ty, |b| {
                                        let dd = b.var("dd");
                                        let hb_ty = b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, dd)),
                                        );
                                        b.lam("_hb", hb_ty, |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            b.app2(nat_div_le_dividend, na4, dd)
                                        })
                                    })
                                });
                                b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                            });
                            let b_negsucc = b.lam("nb", n, |b| {
                                let na1 = b.shift(na, 0, 1);
                                let nb = b.var("nb");
                                let z = b.c0(c.int_zero);
                                let h_ty = b.app2(c.int_lt, z, b.app1(c.int_negsucc, nb));
                                b.lam("hb", h_ty, |b| {
                                    let nb = b.var("nb");
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let z = b.c0(c.int_zero);
                                    let nnb = b.app1(c.int_negsucc, nb);
                                    let le_z = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                    let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_z);
                                    let nna = b.app1(c.int_nonneg, na2);
                                    let target =
                                        b.app2(c.int_le, b.app2(d.int_quot, nna, nnb), nna);
                                    b.empty_elim(target, absurd)
                                })
                            });
                            b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb2])
                        })
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.lam("ha", b.app2(c.int_le, z, b.app1(c.int_negsucc, na)), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, z, bb2), |b| {
                                let na = b.var("na");
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let absurd = zero_le_negsucc_absurd(b, c, o, na, ha);
                                let nna = b.app1(c.int_negsucc, na);
                                let target = b.app2(c.int_le, b.app2(d.int_quot, nna, bb3), nna);
                                b.empty_elim(target, absurd)
                            })
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 13. int_quot_lt_dividend : Π(a b : Int). int_lt int_zero a -> int_lt int_one b -> int_lt (int_quot a b) a
    let int_quot_lt_dividend = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), a),
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_one), bb),
                            b.app2(c.int_lt, b.app2(d.int_quot, a, bb), a),
                        ),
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
                            b.app2(c.int_lt, b.c0(c.int_zero), x),
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_one), bb1),
                                b.app2(c.int_lt, b.app2(d.int_quot, x, bb1), x),
                            ),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_na = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let bb2 = b.shift(bb1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), nk),
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_one), bb2),
                                    b.app2(c.int_lt, b.app2(d.int_quot, nk, bb2), nk),
                                ),
                            )
                        });
                        let na_z = b.lam("ha", b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, b.c0(c.int_one), bb2), |b| {
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let z = b.c0(c.int_zero);
                                let absurd = b.app2(o.int_lt_irrefl, z, ha);
                                b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, z, bb3), z), absurd)
                            })
                        });
                        let na_s = b.lam("a0", n, |b| {
                            let a0 = b.var("a0");
                            let bb2 = b.shift(bb1, 0, 1);
                            let ih_ty = b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, a0)),
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_one), bb2),
                                    b.app2(
                                        c.int_lt,
                                        b.app2(d.int_quot, b.app1(c.int_nonneg, a0), bb2),
                                        b.app1(c.int_nonneg, a0),
                                    ),
                                ),
                            );
                            b.lam("_ih", ih_ty, |b| {
                                let a0 = b.var("a0");
                                let bb3 = b.shift(bb1, 0, 2);
                                let sa0 = b.app1(c.nat_succ, a0);
                                let nsa0 = b.app1(c.int_nonneg, sa0);
                                b.lam("_ha", b.app2(c.int_lt, b.c0(c.int_zero), nsa0), |b| {
                                    let a0 = b.var("a0");
                                    let bb4 = b.shift(bb3, 0, 1);
                                    let motive_b = b.lam("y", i, |b| {
                                        let y = b.var("y");
                                        let a01 = b.shift(a0, 0, 1);
                                        let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a01));
                                        b.arrow(
                                            b.app2(c.int_lt, b.c0(c.int_one), y),
                                            b.app2(c.int_lt, b.app2(d.int_quot, nsa0, y), nsa0),
                                        )
                                    });
                                    let b_nonneg = b.lam("nb", n, |b| {
                                        let a01 = b.shift(a0, 0, 1);
                                        let nb = b.var("nb");
                                        let motive_nb = b.lam("m", n, |b| {
                                            let m = b.var("m");
                                            let a02 = b.shift(a01, 0, 1);
                                            let sa0 = b.app1(c.nat_succ, a02);
                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                            b.arrow(
                                                b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, m)),
                                                b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, m)),
                                                    nsa0,
                                                ),
                                            )
                                        });
                                        let nb_0 = b.lam(
                                            "hb",
                                            b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_zero)),
                                            |b| {
                                                let hb = b.var("hb");
                                                let a02 = b.shift(a01, 0, 1);
                                                let z = b.c0(c.int_zero);
                                                let one = b.c0(c.int_one);
                                                // 0 <= 1 and 1 < 0 -> 0 < 0
                                                let le_01 = zero_le_nonneg(
                                                    b,
                                                    c,
                                                    o,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                );
                                                let lt_00 = b.apps(b.c0(o.int_le_lt_trans), &[z, one, z, le_01, hb]);
                                                let absurd = b.app2(o.int_lt_irrefl, z, lt_00);
                                                let sa0 = b.app1(c.nat_succ, a02);
                                                let target = b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, b.c0(c.nat_zero))),
                                                    b.app1(c.int_nonneg, sa0),
                                                );
                                                b.empty_elim(target, absurd)
                                            },
                                        );
                                        let nb_s = b.lam("m1", n, |b| {
                                            let m1 = b.var("m1");
                                            let a02 = b.shift(a01, 0, 1);
                                            let sa0 = b.app1(c.nat_succ, a02);
                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                            let ih1_ty = b.arrow(
                                                b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, m1)),
                                                b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, m1)),
                                                    nsa0,
                                                ),
                                            );
                                            b.lam("_ih1", ih1_ty, |b| {
                                                let m1 = b.var("m1");
                                                let a03 = b.shift(a01, 0, 2);
                                                let motive_m1 = b.lam("dd", n, |b| {
                                                    let dd = b.var("dd");
                                                    let a04 = b.shift(a03, 0, 1);
                                                    let sa0 = b.app1(c.nat_succ, a04);
                                                    let nsa0 = b.app1(c.int_nonneg, sa0);
                                                    let sdd = b.app1(c.nat_succ, dd);
                                                    b.arrow(
                                                        b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, sdd)),
                                                        b.app2(
                                                            c.int_lt,
                                                            b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, sdd)),
                                                            nsa0,
                                                        ),
                                                    )
                                                });
                                                let m1_0 = b.lam(
                                                    "hb",
                                                    b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                                    |b| {
                                                        let hb = b.var("hb");
                                                        let a04 = b.shift(a03, 0, 1);
                                                        let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_one), hb);
                                                        let sa0 = b.app1(c.nat_succ, a04);
                                                        let target = b.app2(
                                                            c.int_lt,
                                                            b.app1(
                                                                c.int_nonneg,
                                                                b.app2(d.nat_div, sa0, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                                                            ),
                                                            b.app1(c.int_nonneg, sa0),
                                                        );
                                                        b.empty_elim(target, absurd)
                                                    },
                                                );
                                                let m1_s = b.lam("d2", n, |b| {
                                                    let d2 = b.var("d2");
                                                    let a04 = b.shift(a03, 0, 1);
                                                    let sa0 = b.app1(c.nat_succ, a04);
                                                    let nsa0 = b.app1(c.int_nonneg, sa0);
                                                    let sd2 = b.app1(c.nat_succ, d2);
                                                    let ih2_ty = b.arrow(
                                                        b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, sd2)),
                                                        b.app2(
                                                            c.int_lt,
                                                            b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, sd2)),
                                                            nsa0,
                                                        ),
                                                    );
                                                    b.lam("_ih2", ih2_ty, |b| {
                                                        let d2 = b.var("d2");
                                                        let ssd2 = b.app1(c.nat_succ, b.app1(c.nat_succ, d2));
                                                        let hb_ty = b.app2(
                                                            c.int_lt,
                                                            b.c0(c.int_one),
                                                            b.app1(c.int_nonneg, ssd2),
                                                        );
                                                        b.lam("_hb", hb_ty, |b| {
                                                            // Main case: a = Succ a0, b = Succ (Succ d2).
                                                            // Let q = nat_div (Succ a0) (Succ (Succ d2)), r = nat_rem ...
                                                            // Case split on q:
                                                            // - q = 0: 0 < Succ a0 via witness a0!
                                                            // - q = Succ q0: q*(2 + d2) + r = (q + 1) + (q0 + q*d2 + r) = Succ a0!
                                                            let d2 = b.var("d2");
                                                            let a06 = b.shift(a03, 0, 3);
                                                            let sa0 = b.app1(c.nat_succ, a06);
                                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                                            let sd2 = b.app1(c.nat_succ, d2);
                                                            let ssd2 = b.app1(c.nat_succ, sd2);
                                                            let q_val = b.app2(d.nat_div, sa0, ssd2);
                                                            let r_val = b.app2(d.nat_rem, sa0, ssd2);
                                                            let eq_base = nonneg_div_rem_int(
                                                                b,
                                                                c,
                                                                o,
                                                                m,
                                                                d,
                                                                nat_div_rem_spec,
                                                                sa0,
                                                                ssd2,
                                                            );
                                                            let q_motive = b.lam("qv", n, |b| {
                                                                let qv = b.var("qv");
                                                                let nsa0_1 = b.shift(nsa0, 0, 1);
                                                                let ssd2_1 = b.shift(ssd2, 0, 1);
                                                                let r_1 = b.shift(r_val, 0, 1);
                                                                let eq_ty = b.id(
                                                                    i,
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.app2(
                                                                            c.int_mul,
                                                                            b.app1(c.int_nonneg, qv),
                                                                            b.app1(c.int_nonneg, ssd2_1),
                                                                        ),
                                                                        b.app1(c.int_nonneg, r_1),
                                                                    ),
                                                                    nsa0_1,
                                                                );
                                                                b.arrow(
                                                                    eq_ty,
                                                                    b.app2(c.int_lt, b.app1(c.int_nonneg, qv), nsa0_1),
                                                                )
                                                            });
                                    let q_z = b.lam(
                                        "_eq",
                                                                b.id(
                                                                    i,
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.app2(
                                                                            c.int_mul,
                                                                            b.c0(c.int_zero),
                                                                            b.app1(c.int_nonneg, ssd2),
                                                                        ),
                                                                        b.app1(c.int_nonneg, r_val),
                                                                    ),
                                                                    nsa0,
                                                                ),
                                                                |b| {
                                                                    let a07 = b.shift(a06, 0, 1);
                                                                    let z = b.c0(c.int_zero);
                                                                    let one = b.c0(c.int_one);
                                                                    let na0 = b.app1(c.int_nonneg, a07);
                                                                    let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a07));
                                                                    let lhs = b.app2(c.int_add, b.app2(c.int_add, z, one), na0);
                                                                    let s1 = b.app2(c.int_add, one, na0);
                                                                    let add_na0_r = b.lam("_x", i, |b| {
                                                                        b.app2(c.int_add, b.var("_x"), b.shift(na0, 0, 1))
                                                                    });
                                                                    let e1 = b.cong(
                                                                        i,
                                                                        i,
                                                                        add_na0_r,
                                                                        b.app2(c.int_add, z, one),
                                                                        one,
                                                                        b.app1(o.int_add_zero_left, one),
                                                                    );
                                                                    let e2 = b.app2(
                                                                        o.int_add_nonneg_add,
                                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                                        a07,
                                                                    );
                                                                    let eq = b.trans(i, lhs, s1, nsa0, e1, e2);
                                                                    b.ascribe(b.app2(c.int_lt, z, nsa0), b.pair(a07, eq))
                                                                },
                                                            );
                                                            let q_s = b.lam("q0", n, |b| {
                                                                let q0 = b.var("q0");
                                                                let nsa0_1 = b.shift(nsa0, 0, 1);
                                                                let ssd2_1 = b.shift(ssd2, 0, 1);
                                                                let r_1 = b.shift(r_val, 0, 1);
                                                                let ih_ty = b.arrow(
                                                                    b.id(
                                                                        i,
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.app2(
                                                                                c.int_mul,
                                                                                b.app1(c.int_nonneg, q0),
                                                                                b.app1(c.int_nonneg, ssd2_1),
                                                                            ),
                                                                            b.app1(c.int_nonneg, r_1),
                                                                        ),
                                                                        nsa0_1,
                                                                    ),
                                                                    b.app2(c.int_lt, b.app1(c.int_nonneg, q0), nsa0_1),
                                                                );
                                                                b.lam("_ihq", ih_ty, |b| {
                                                                    let q0 = b.var("q0");
                                                                    let sq0 = b.app1(c.nat_succ, q0);
                                                                    let nsq0 = b.app1(c.int_nonneg, sq0);
                                                                    let nsa0_2 = b.shift(nsa0, 0, 2);
                                                                    let ssd2_2 = b.shift(ssd2, 0, 2);
                                                                    let r_2 = b.shift(r_val, 0, 2);
                                                                    let heq_ty = b.id(
                                                                        i,
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.app2(
                                                                                c.int_mul,
                                                                                nsq0,
                                                                                b.app1(c.int_nonneg, ssd2_2),
                                                                            ),
                                                                            b.app1(c.int_nonneg, r_2),
                                                                        ),
                                                                        nsa0_2,
                                                                    );
                                                                    b.lam("heq", heq_ty, |b| {
                                                                        // Goal: int_lt (NonNeg (Succ q0)) (NonNeg (Succ a0))
                                                                        // i.e. Σ w. (nsq0 + 1) + NonNeg w = nsa0
                                                                        // Choose w = q0 + (sq0 * d2 + r)
                                                                        let q0 = b.var("q0");
                                                                        let heq = b.var("heq");
                                                                        let d2_3 = b.shift(d2, 0, 3);
                                                                        let r_3 = b.shift(r_val, 0, 3);
                                                                        let nsa0_3 = b.shift(nsa0, 0, 3);
                                                                        let sq0 = b.app1(c.nat_succ, q0);
                                                                        let nq0 = b.app1(c.int_nonneg, q0);
                                                                        let nsq0 = b.app1(c.int_nonneg, sq0);
                                                                        let nd2 = b.app1(c.int_nonneg, d2_3);
                                                                        let nsd2 = b.app1(c.int_nonneg, b.app1(c.nat_succ, d2_3));
                                                                        let nssd2 = b.app1(
                                                                            c.int_nonneg,
                                                                            b.app1(c.nat_succ, b.app1(c.nat_succ, d2_3)),
                                                                        );
                                                                        let nr = b.app1(c.int_nonneg, r_3);
                                                                        let one = b.c0(c.int_one);
                                                                        let qd = b.app2(c.nat_mul, sq0, d2_3);
                                                                        let nqd = b.app1(c.int_nonneg, qd);
                                                                        let qd_r = b.app2(c.nat_add, qd, r_3);
                                                                        let nqd_r = b.app1(c.int_nonneg, qd_r);
                                                                        let w = b.app2(c.nat_add, q0, qd_r);
                                                                        let nw = b.app1(c.int_nonneg, w);
                                                                        let q_plus_1 = b.app2(c.int_add, nsq0, one);
                                                                        let lhs = b.app2(c.int_add, q_plus_1, nw);
                                                                        // Step 1: (nsq0 + 1) + NonNeg (q0 + (qd + r))
                                                                        //       = (nsq0 + 1) + (nq0 + nqd_r)
                                                                        let s1 = b.app2(c.int_add, q_plus_1, b.app2(c.int_add, nq0, nqd_r));
                                                                        // Step 2: = ((nsq0 + 1) + nq0) + nqd_r
                                                                        let s2 = b.app2(c.int_add, b.app2(c.int_add, q_plus_1, nq0), nqd_r);
                                                                        // Step 3: = (nsq0 + (1 + nq0)) + nqd_r
                                                                        let s3 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            nqd_r,
                                                                        );
                                                                        // Step 4: = (nsq0 + nsq0) + nqd_r
                                                                        let s4 = b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd_r);
                                                                        // Step 5: = (nsq0 + nsq0) + (nqd + nr)
                                                                        let s5 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nsq0, nsq0),
                                                                            b.app2(c.int_add, nqd, nr),
                                                                        );
                                                                        // Step 6: = ((nsq0 + nsq0) + nqd) + nr
                                                                        let s6 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                            nr,
                                                                        );
                                                                        // Step 7: = (nqd + (nsq0 + nsq0)) + nr
                                                                        let s7 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            nr,
                                                                        );
                                                                        // Step 8: = ((nqd + nsq0) + nsq0) + nr
                                                                        let s8 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 9: = ((mul nsq0 nd2 + nsq0) + nsq0) + nr
                                                                        let mul_d2 = b.app2(c.int_mul, nsq0, nd2);
                                                                        let s9 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 10: = (mul nsq0 nsd2 + nsq0) + nr
                                                                        let mul_sd2 = b.app2(c.int_mul, nsq0, nsd2);
                                                                        let s10 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 11: = mul nsq0 nssd2 + nr
                                                                        let s11 = b.app2(c.int_add, b.app2(c.int_mul, nsq0, nssd2), nr);
                                                                        let add_qp1 = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.shift(q_plus_1, 0, 1), b.var("_z"))
                                                                        });
                                                                        let add_nqdr_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nqd_r, 0, 1))
                                                                        });
                                                                        let add_nsq0_l = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.shift(nsq0, 0, 1), b.var("_z"))
                                                                        });
                                                                        let add_qq = b.lam("_z", i, |b| {
                                                                            b.app2(
                                                                                c.int_add,
                                                                                b.shift(b.app2(c.int_add, nsq0, nsq0), 0, 1),
                                                                                b.var("_z"),
                                                                            )
                                                                        });
                                                                        let add_nr_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                                                                        });
                                                                        let add_nsq0_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nsq0, 0, 1))
                                                                        });
                                                                        let e1 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_qp1,
                                                                            nw,
                                                                            b.app2(c.int_add, nq0, nqd_r),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, nq0, nqd_r),
                                                                                nw,
                                                                                b.app2(o.int_add_nonneg_add, q0, qd_r),
                                                                            ),
                                                                        );
                                                                        let e2 = b.sym(
                                                                            i,
                                                                            s2,
                                                                            s1,
                                                                            b.apps(b.c0(o.int_add_assoc), &[q_plus_1, nq0, nqd_r]),
                                                                        );
                                                                        let e3 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nqdr_r,
                                                                            b.app2(c.int_add, q_plus_1, nq0),
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            b.apps(b.c0(o.int_add_assoc), &[nsq0, one, nq0]),
                                                                        );
                                                                        let one_plus_q0 = b.app2(
                                                                            o.int_add_nonneg_add,
                                                                            b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                                            q0,
                                                                        );
                                                                        let e4 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nqdr_r,
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            b.app2(c.int_add, nsq0, nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_l,
                                                                                b.app2(c.int_add, one, nq0),
                                                                                nsq0,
                                                                                one_plus_q0,
                                                                            ),
                                                                        );
                                                                        let e5 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_qq,
                                                                            nqd_r,
                                                                            b.app2(c.int_add, nqd, nr),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, nqd, nr),
                                                                                nqd_r,
                                                                                b.app2(o.int_add_nonneg_add, qd, r_3),
                                                                            ),
                                                                        );
                                                                        let e6 = b.sym(
                                                                            i,
                                                                            s6,
                                                                            s5,
                                                                            b.apps(
                                                                                b.c0(o.int_add_assoc),
                                                                                &[b.app2(c.int_add, nsq0, nsq0), nqd, nr],
                                                                            ),
                                                                        );
                                                                        let e7 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            b.app2(o.int_add_comm, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                        );
                                                                        let e8 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                                b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                                b.apps(b.c0(o.int_add_assoc), &[nqd, nsq0, nsq0]),
                                                                            ),
                                                                        );
                                                                        let e9 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_r,
                                                                                b.app2(c.int_add, nqd, nsq0),
                                                                                b.app2(c.int_add, mul_d2, nsq0),
                                                                                b.cong(
                                                                                    i,
                                                                                    i,
                                                                                    add_nsq0_r,
                                                                                    nqd,
                                                                                    mul_d2,
                                                                                    b.sym(
                                                                                        i,
                                                                                        mul_d2,
                                                                                        nqd,
                                                                                        b.app2(m.int_mul_nonneg_nat, sq0, d2_3),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e10 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_r,
                                                                                b.app2(c.int_add, mul_d2, nsq0),
                                                                                mul_sd2,
                                                                                b.sym(
                                                                                    i,
                                                                                    mul_sd2,
                                                                                    b.app2(c.int_add, mul_d2, nsq0),
                                                                                    b.app2(m.int_mul_succ_right, nsq0, nd2),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e11 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            b.app2(c.int_mul, nsq0, nssd2),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_mul, nsq0, nssd2),
                                                                                b.app2(c.int_add, mul_sd2, nsq0),
                                                                                b.app2(m.int_mul_succ_right, nsq0, nsd2),
                                                                            ),
                                                                        );
                                                                        let eq = b.trans_chain(
                                                                            i,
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
                                                                        b.ascribe(b.app2(c.int_lt, nsq0, nsa0_3), b.pair(w, eq))
                                                                    })
                                                                })
                                                            });
                                                            let fn_q = b.apps(nrec, &[q_motive, q_z, q_s, q_val]);
                                                            b.apps(fn_q, &[eq_base])
                                                        })
                                                    })
                                                });
                                                b.apps(nrec, &[motive_m1, m1_0, m1_s, m1])
                                            })
                                        });
                                        b.apps(nrec, &[motive_nb, nb_0, nb_s, nb])
                                    });
                                    let b_negsucc = b.lam("nb", n, |b| {
                                        let a01 = b.shift(a0, 0, 1);
                                        let nb = b.var("nb");
                                        let nnb = b.app1(c.int_negsucc, nb);
                                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_one), nnb), |b| {
                                            let nb = b.var("nb");
                                            let hb = b.var("hb");
                                            let a02 = b.shift(a01, 0, 1);
                                            let z = b.c0(c.int_zero);
                                            let one = b.c0(c.int_one);
                                            let nnb = b.app1(c.int_negsucc, nb);
                                            let le_01 = zero_le_nonneg(
                                                b,
                                                c,
                                                o,
                                                b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                            );
                                            let lt_0 = b.apps(b.c0(o.int_le_lt_trans), &[z, one, nnb, le_01, hb]);
                                            let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, lt_0]);
                                            let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                            let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a02));
                                            b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, nsa0, nnb), nsa0), absurd)
                                        })
                                    });
                                    b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb4])
                                })
                            })
                        });
                        b.apps(nrec, &[motive_na, na_z, na_s, na])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let nna = b.app1(c.int_negsucc, na);
                        b.lam("ha", b.app2(c.int_lt, b.c0(c.int_zero), nna), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, b.c0(c.int_one), bb2), |b| {
                                let na = b.var("na");
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let z = b.c0(c.int_zero);
                                let nna = b.app1(c.int_negsucc, na);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nna, ha]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, na, le_0);
                                b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, nna, bb3), nna), absurd)
                            })
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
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
