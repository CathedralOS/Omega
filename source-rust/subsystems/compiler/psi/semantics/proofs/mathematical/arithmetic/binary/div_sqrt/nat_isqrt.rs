// Emits unary `Nat` integer square root (`nat_isqrt_rem`) via a rollover counter at `2*s`,
// together with its specification and uniqueness theorems (`NatIsqrtOps`).

use super::nat_div::NatDivOps;
use super::*;

pub(super) struct NatIsqrtOps {
    pub(super) nat_isqrt_rem: u32, // Counter on `a`: rolls over `(s, r)` to `(S s, 0)` when `r == 2*s`.
    pub(super) nat_isqrt_rem_unique: u32,
}

pub(super) fn emit_nat_isqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    nd: &NatDivOps,
) -> Option<NatIsqrtOps> {
    let NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        int_nonneg_inj,
        int_add_cancel_left,
        nat_nonneg,
        nat_le_neq_to_lt,
        nat_eq_from_not_lt,
        ..
    } = *nd;
    // 12. nat_isqrt_rem : Nat -> NatPair  (counter with rollover at 2*s!)
    let nat_isqrt_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.c0(nat_pair_ty)),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                let mn = b.lam("_", n, |_| np);
                let cz = b.app2(np_mk, b.c0(c.nat_zero), b.c0(c.nat_zero));
                let cs = b.lam("_a'", n, |b| {
                    b.lam("ih", np, |b| {
                        let mnp = b.lam("_", np, |_| np);
                        let br = b.lam("s", n, |b| {
                            b.lam("r", n, |b| {
                                let cm = b.lam("_", two, |_| np);
                                b.case_two(
                                    cm,
                                    b.app2(np_mk, b.var("s"), b.app1(c.nat_succ, b.var("r"))),
                                    b.app2(np_mk, b.app1(c.nat_succ, b.var("s")), b.c0(c.nat_zero)),
                                    b.app2(
                                        cmp.nat_eq_bool,
                                        b.var("r"),
                                        b.app1(c.nat_double, b.var("s")),
                                    ),
                                )
                            })
                        });
                        b.apps(nprec, &[mnp, br, b.var("ih")])
                    })
                });
                b.apps(nrec, &[mn, cz, cs, b.var("a")])
            })
        },
    )?;

    // 13. Helper: int_succ_sq : Π(s : Int). Id Int ((s + 1) * (s + 1)) (int_succ (s * s + int_double s))
    let int_succ_sq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("s", i, |b| {
                let s = b.var("s");
                let ss = b.app1(c.int_succ, s);
                b.id(
                    i,
                    b.app2(c.int_mul, ss, ss),
                    b.app1(
                        c.int_succ,
                        b.app2(c.int_add, b.app2(c.int_mul, s, s), b.app1(c.int_double, s)),
                    ),
                )
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("s", i, |b| {
                let s = b.var("s");
                let ss = b.app1(c.int_succ, s);
                let s2 = b.app2(c.int_mul, s, s);
                let ds = b.app1(c.int_double, s);
                // (succ s) * (succ s) = s * (succ s) + succ s = (s*s + s) + succ s = succ ((s*s + s) + s) = succ (s*s + (s + s)) = succ (s*s + double s)
                let e1 = b.app2(m.int_mul_succ_left, s, ss);
                let e2 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        b.app2(c.int_add, b.var("_w"), b.app1(c.int_succ, b.var("s")))
                    }),
                    b.app2(c.int_mul, s, ss),
                    b.app2(c.int_add, s2, s),
                    b.app2(m.int_mul_succ_right, s, s),
                );
                let e3 = b.app2(o.int_add_succ_right, b.app2(c.int_add, s2, s), s);
                let e4 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                    b.app2(c.int_add, b.app2(c.int_add, s2, s), s),
                    b.app2(c.int_add, s2, b.app2(c.int_add, s, s)),
                    b.apps(b.c0(o.int_add_assoc), &[s2, s, s]),
                );
                let e5 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        let s = b.var("s");
                        b.app1(
                            c.int_succ,
                            b.app2(c.int_add, b.app2(c.int_mul, s, s), b.var("_w")),
                        )
                    }),
                    b.app2(c.int_add, s, s),
                    ds,
                    b.sym(
                        i,
                        ds,
                        b.app2(c.int_add, s, s),
                        b.app1(o.int_double_eq_add, s),
                    ),
                );
                b.trans_chain(
                    i,
                    b.app2(c.int_mul, ss, ss),
                    &[
                        (b.app2(c.int_add, b.app2(c.int_mul, s, ss), ss), e1),
                        (b.app2(c.int_add, b.app2(c.int_add, s2, s), ss), e2),
                        (
                            b.app1(c.int_succ, b.app2(c.int_add, b.app2(c.int_add, s2, s), s)),
                            e3,
                        ),
                        (
                            b.app1(c.int_succ, b.app2(c.int_add, s2, b.app2(c.int_add, s, s))),
                            e4,
                        ),
                        (b.app1(c.int_succ, b.app2(c.int_add, s2, ds)), e5),
                    ],
                )
            })
        },
    )?;

    // 14. nat_isqrt_rem_spec :
    //     Π(a : Nat). let MkNP s r = nat_isqrt_rem a in (s*s + r = a) × (r <= 2*s)
    let isqrt_spec_ty = |b: &Builder<'_>, a: TermHandle, pair: TermHandle| {
        let n = b.c0(c.nat);
        let i = b.c0(c.int);
        let np = b.c0(nat_pair_ty);
        let nprec1 = b.c_level(np_rec, 1);
        b.apps(
            nprec1,
            &[
                b.lam("_", np, |b| b.type_n(0)),
                b.lam("s", n, |b| {
                    b.lam("r", n, |b| {
                        let a2 = b.shift(a, 0, 2);
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        let na = b.app1(c.int_nonneg, a2);
                        b.sigma(
                            "_1",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            |b| {
                                b.app2(
                                    c.int_le,
                                    b.shift(nr, 0, 1),
                                    b.app1(c.int_double, b.shift(ns, 0, 1)),
                                )
                            },
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_isqrt_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                isqrt_spec_ty(b, a, b.app1(nat_isqrt_rem, a))
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                let mn = b.lam("a_", n, |b| {
                    isqrt_spec_ty(b, b.var("a_"), b.app1(nat_isqrt_rem, b.var("a_")))
                });
                let cz = b.pair(
                    b.refl(i, b.c0(c.int_zero)),
                    b.app1(o.int_le_refl, b.c0(c.int_zero)),
                );
                let cs = b.lam("a'", n, |b| {
                    let ih_ty = isqrt_spec_ty(b, b.var("a'"), b.app1(nat_isqrt_rem, b.var("a'")));
                    b.lam("ih", ih_ty, |b| {
                        let mnp = b.lam("p_", np, |b| {
                            let p_ = b.var("p_");
                            let ap = b.var("a'");
                            let step_p = b.apps(
                                nprec,
                                &[
                                    b.lam("_", np, |_| np),
                                    b.lam("s", n, |b| {
                                        b.lam("r", n, |b| {
                                            let cm = b.lam("_", two, |_| np);
                                            b.case_two(
                                                cm,
                                                b.app2(
                                                    np_mk,
                                                    b.var("s"),
                                                    b.app1(c.nat_succ, b.var("r")),
                                                ),
                                                b.app2(
                                                    np_mk,
                                                    b.app1(c.nat_succ, b.var("s")),
                                                    b.c0(c.nat_zero),
                                                ),
                                                b.app2(
                                                    cmp.nat_eq_bool,
                                                    b.var("r"),
                                                    b.app1(c.nat_double, b.var("s")),
                                                ),
                                            )
                                        })
                                    }),
                                    p_,
                                ],
                            );
                            b.arrow(
                                isqrt_spec_ty(b, ap, p_),
                                isqrt_spec_ty(b, b.app1(c.nat_succ, ap), step_p),
                            )
                        });
                        let br = b.lam("s", n, |b| {
                            b.lam("r", n, |b| {
                                let p_sr = b.app2(np_mk, b.var("s"), b.var("r"));
                                b.lam("hsr", isqrt_spec_ty(b, b.var("a'"), p_sr), |b| {
                                    let eq_b = b.app2(
                                        cmp.nat_eq_bool,
                                        b.var("r"),
                                        b.app1(c.nat_double, b.var("s")),
                                    );
                                    let mt = b.lam("fl", two, |b| {
                                        let cm = b.lam("_", two, |_| np);
                                        let res = b.case_two(
                                            cm,
                                            b.app2(
                                                np_mk,
                                                b.var("s"),
                                                b.app1(c.nat_succ, b.var("r")),
                                            ),
                                            b.app2(
                                                np_mk,
                                                b.app1(c.nat_succ, b.var("s")),
                                                b.c0(c.nat_zero),
                                            ),
                                            b.var("fl"),
                                        );
                                        b.arrow(
                                            b.id(two, b.shift(eq_b, 0, 1), b.var("fl")),
                                            isqrt_spec_ty(b, b.app1(c.nat_succ, b.var("a'")), res),
                                        )
                                    });
                                    // Branch Zero: r != 2*s
                                    let br0 = b.lam("hf", b.id(two, eq_b, b.two_zero()), |b| {
                                        let ns = b.app1(c.int_nonneg, b.var("s"));
                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                        let nsr =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("r")));
                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                        let nsap =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a'")));
                                        let s2 = b.app2(c.int_mul, ns, ns);
                                        let e1 = b.app2(o.int_add_succ_right, s2, nr);
                                        let e2 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                            b.app2(c.int_add, s2, nr),
                                            nap,
                                            b.fst(b.var("hsr")),
                                        );
                                        let eq_new = b.trans(
                                            i,
                                            b.app2(c.int_add, s2, nsr),
                                            b.app1(c.int_succ, b.app2(c.int_add, s2, nr)),
                                            nsap,
                                            e1,
                                            e2,
                                        );
                                        // r <= 2*s & r != 2*s => r < 2*s => Succ r <= 2*s!
                                        // Notice int_double (NonNeg s) == NonNeg (nat_double s) BY REFL!
                                        let lt_2s = b.apps(
                                            b.c0(nat_le_neq_to_lt),
                                            &[
                                                b.var("r"),
                                                b.app1(c.nat_double, b.var("s")),
                                                b.snd(b.var("hsr")),
                                                b.var("hf"),
                                            ],
                                        );
                                        b.pair(eq_new, lt_2s)
                                    });
                                    // Branch One: r == 2*s
                                    let br1 = b.lam("ht", b.id(two, eq_b, b.two_one()), |b| {
                                        let ns = b.app1(c.int_nonneg, b.var("s"));
                                        let nss =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("s")));
                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                        let ds = b.app1(c.int_double, ns);
                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                        let nsap =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a'")));
                                        let z = b.c0(c.int_zero);
                                        let s2 = b.app2(c.int_mul, ns, ns);
                                        let r_eq_2s = b.apps(
                                            b.c0(cmp.nat_eq_bool_true_to_eq),
                                            &[
                                                b.var("r"),
                                                b.app1(c.nat_double, b.var("s")),
                                                b.var("ht"),
                                            ],
                                        );
                                        let nr_eq_ds = b.cong(
                                            n,
                                            i,
                                            b.lam("_w", n, |b| b.app1(c.int_nonneg, b.var("_w"))),
                                            b.var("r"),
                                            b.app1(c.nat_double, b.var("s")),
                                            r_eq_2s,
                                        );
                                        let e1 = b.app1(
                                            o.int_add_zero_right,
                                            b.app2(c.int_mul, nss, nss),
                                        );
                                        let e2 = b.app1(int_succ_sq, ns);
                                        let e3 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| {
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.shift(s2, 0, 1),
                                                        b.var("_w"),
                                                    ),
                                                )
                                            }),
                                            ds,
                                            nr,
                                            b.sym(i, nr, ds, nr_eq_ds),
                                        );
                                        let e4 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                            b.app2(c.int_add, s2, nr),
                                            nap,
                                            b.fst(b.var("hsr")),
                                        );
                                        let eq_new = b.trans_chain(
                                            i,
                                            b.app2(c.int_add, b.app2(c.int_mul, nss, nss), z),
                                            &[
                                                (b.app2(c.int_mul, nss, nss), e1),
                                                (b.app1(c.int_succ, b.app2(c.int_add, s2, ds)), e2),
                                                (b.app1(c.int_succ, b.app2(c.int_add, s2, nr)), e3),
                                                (nsap, e4),
                                            ],
                                        );
                                        let le_new = b.app1(
                                            nat_nonneg,
                                            b.app1(c.nat_double, b.app1(c.nat_succ, b.var("s"))),
                                        );
                                        b.pair(eq_new, le_new)
                                    });
                                    b.apps(b.case_two(mt, br0, br1, eq_b), &[b.refl(two, eq_b)])
                                })
                            })
                        });
                        b.apps(
                            nprec,
                            &[mnp, br, b.app1(nat_isqrt_rem, b.var("a'")), b.var("ih")],
                        )
                    })
                });
                b.apps(nrec, &[mn, cz, cs, b.var("a")])
            })
        },
    )?;

    // 15. isqrt_no_lt :
    //     Π(s1 r1 s2 r2 : Nat). s1*s1 + r1 = s2*s2 + r2 -> r1 <= 2*s1 -> s1 < s2 -> Empty
    let isqrt_no_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            b.pi("s1", n, |b| {
                b.pi("r1", n, |b| {
                    b.pi("s2", n, |b| {
                        b.pi("r2", n, |b| {
                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                            let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                            let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                            b.arrow(
                                b.id(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, ns1, ns1), nr1),
                                    b.app2(c.int_add, b.app2(c.int_mul, ns2, ns2), nr2),
                                ),
                                b.arrow(
                                    b.app2(c.int_le, nr1, b.app1(c.int_double, ns1)),
                                    b.arrow(b.app2(c.int_lt, ns1, ns2), empty),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("s1", n, |b| {
                b.lam("r1", n, |b| {
                    b.lam("s2", n, |b| {
                        b.lam("r2", n, |b| {
                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                            let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                            let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                            b.lam(
                                "heq",
                                b.id(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, ns1, ns1), nr1),
                                    b.app2(c.int_add, b.app2(c.int_mul, ns2, ns2), nr2),
                                ),
                                |b| {
                                    let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                    let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                    b.lam(
                                        "hr1",
                                        b.app2(c.int_le, nr1, b.app1(c.int_double, ns1)),
                                        |b| {
                                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                                            b.lam("hss", b.app2(c.int_lt, ns1, ns2), |b| {
                                                let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                                let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                                let one = b.c0(c.int_one);
                                                let s1p1 = b.app2(c.int_add, ns1, one);
                                                let s1_sq = b.app2(c.int_mul, ns1, ns1);
                                                let s2_sq = b.app2(c.int_mul, ns2, ns2);
                                                let ds1 = b.app1(c.int_double, ns1);
                                                let lhs = b.app2(c.int_add, s1_sq, nr1);
                                                let mid = b.app2(c.int_add, s1_sq, ds1);
                                                let rhs = b.app2(c.int_add, s2_sq, nr2);
                                                // 1. s1*s1 + r1 <= s1*s1 + 2*s1
                                                let p1 = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        s1_sq,
                                                        s1_sq,
                                                        nr1,
                                                        ds1,
                                                        b.app1(o.int_le_refl, s1_sq),
                                                        b.var("hr1"),
                                                    ],
                                                );
                                                // 2. s1*s1 + 2*s1 < (s1+1)*(s1+1)  (since mid + 1 = succ mid = (s1+1)*(s1+1)!)
                                                let eq_sq = b.sym(
                                                    i,
                                                    b.app2(c.int_mul, s1p1, s1p1),
                                                    b.app1(c.int_succ, mid),
                                                    b.app1(int_succ_sq, ns1),
                                                );
                                                let p2 = b.apps(
                                                    b.c0(o.int_eq_to_le),
                                                    &[
                                                        b.app2(c.int_add, mid, one),
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        eq_sq,
                                                    ],
                                                );
                                                let p12 = b.apps(
                                                    b.c0(o.int_le_lt_trans),
                                                    &[
                                                        lhs,
                                                        mid,
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        p1,
                                                        p2,
                                                    ],
                                                );
                                                // 3. (s1+1)*(s1+1) <= (s1+1)*s2 <= s2*s2
                                                let s1p1_nn = b.app1(
                                                    nat_nonneg,
                                                    b.app1(c.nat_succ, b.var("s1")),
                                                );
                                                let p3a = b.apps(
                                                    b.c0(m.int_mul_le_mono_left),
                                                    &[s1p1, s1p1, ns2, s1p1_nn, b.var("hss")],
                                                );
                                                let p3b = b.apps(
                                                    b.c0(m.int_mul_le_mono_right),
                                                    &[
                                                        s1p1,
                                                        ns2,
                                                        ns2,
                                                        b.app1(nat_nonneg, b.var("s2")),
                                                        b.var("hss"),
                                                    ],
                                                );
                                                let p3 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        b.app2(c.int_mul, s1p1, ns2),
                                                        s2_sq,
                                                        p3a,
                                                        p3b,
                                                    ],
                                                );
                                                // 4. s2*s2 <= s2*s2 + r2
                                                let p4_raw = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        s2_sq,
                                                        s2_sq,
                                                        b.c0(c.int_zero),
                                                        nr2,
                                                        b.app1(o.int_le_refl, s2_sq),
                                                        b.app1(nat_nonneg, b.var("r2")),
                                                    ],
                                                );
                                                let p4 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(c.int_add, s2_sq, b.c0(c.int_zero)),
                                                        s2_sq,
                                                        rhs,
                                                        b.app1(o.int_add_zero_right, s2_sq),
                                                        p4_raw,
                                                    ],
                                                );
                                                let p34 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        s2_sq,
                                                        rhs,
                                                        p3,
                                                        p4,
                                                    ],
                                                );
                                                let lt_rhs = b.apps(
                                                    b.c0(o.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        rhs,
                                                        p12,
                                                        p34,
                                                    ],
                                                );
                                                let lt_self = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        rhs,
                                                        lhs,
                                                        b.sym(i, lhs, rhs, b.var("heq")),
                                                        lt_rhs,
                                                    ],
                                                );
                                                b.apps(b.c0(o.int_lt_irrefl), &[lhs, lt_self])
                                            })
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 16. nat_isqrt_rem_unique :
    //     Π(a s r : Nat). s*s + r = a -> r <= 2*s -> Id NatPair (nat_isqrt_rem a) (MkNP s r)
    let nat_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            b.pi("a", n, |b| {
                b.pi("s", n, |b| {
                    b.pi("r", n, |b| {
                        let na = b.app1(c.int_nonneg, b.var("a"));
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        b.arrow(
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            b.arrow(
                                b.app2(c.int_le, nr, b.app1(c.int_double, ns)),
                                b.id(
                                    np,
                                    b.app1(nat_isqrt_rem, b.var("a")),
                                    b.app2(np_mk, b.var("s"), b.var("r")),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("s", n, |b| {
                    b.lam("r", n, |b| {
                        let na = b.app1(c.int_nonneg, b.var("a"));
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        b.lam(
                            "heq",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            |b| {
                                let ns = b.app1(c.int_nonneg, b.var("s"));
                                let nr = b.app1(c.int_nonneg, b.var("r"));
                                b.lam("hr", b.app2(c.int_le, nr, b.app1(c.int_double, ns)), |b| {
                                    let spec = b.app1(nat_isqrt_rem_spec, b.var("a"));
                                    let mnp = b.lam("p_", np, |b| {
                                        b.arrow(
                                            isqrt_spec_ty(b, b.var("a"), b.var("p_")),
                                            b.id(
                                                np,
                                                b.var("p_"),
                                                b.app2(np_mk, b.var("s"), b.var("r")),
                                            ),
                                        )
                                    });
                                    let br = b.lam("s0", n, |b| {
                                        b.lam("r0", n, |b| {
                                            let p0 = b.app2(np_mk, b.var("s0"), b.var("r0"));
                                            b.lam("h0", isqrt_spec_ty(b, b.var("a"), p0), |b| {
                                                let s0 = b.var("s0");
                                                let r0 = b.var("r0");
                                                let s = b.var("s");
                                                let r = b.var("r");
                                                let na = b.app1(c.int_nonneg, b.var("a"));
                                                let ns0 = b.app1(c.int_nonneg, s0);
                                                let nr0 = b.app1(c.int_nonneg, r0);
                                                let ns = b.app1(c.int_nonneg, s);
                                                let nr = b.app1(c.int_nonneg, r);
                                                let sum0 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns0, ns0),
                                                    nr0,
                                                );
                                                let sum1 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns, ns),
                                                    nr,
                                                );
                                                let eq_01 = b.trans(
                                                    i,
                                                    sum0,
                                                    na,
                                                    sum1,
                                                    b.fst(b.var("h0")),
                                                    b.sym(i, sum1, na, b.var("heq")),
                                                );
                                                let eq_10 = b.sym(i, sum0, sum1, eq_01);
                                                let eq_s = b.apps(
                                                    b.c0(nat_eq_from_not_lt),
                                                    &[
                                                        s0,
                                                        s,
                                                        b.apps(
                                                            b.c0(isqrt_no_lt),
                                                            &[
                                                                s0,
                                                                r0,
                                                                s,
                                                                r,
                                                                eq_01,
                                                                b.snd(b.var("h0")),
                                                            ],
                                                        ),
                                                        b.apps(
                                                            b.c0(isqrt_no_lt),
                                                            &[s, r, s0, r0, eq_10, b.var("hr")],
                                                        ),
                                                    ],
                                                );
                                                let sq_eq = b.cong(
                                                    n,
                                                    i,
                                                    b.lam("_w", n, |b| {
                                                        let nw = b.app1(c.int_nonneg, b.var("_w"));
                                                        b.app2(c.int_mul, nw, nw)
                                                    }),
                                                    s0,
                                                    s,
                                                    eq_s,
                                                );
                                                let sum_s_r0 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns, ns),
                                                    nr0,
                                                );
                                                let eq_add = b.trans(
                                                    i,
                                                    sum_s_r0,
                                                    sum0,
                                                    sum1,
                                                    b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("_w"),
                                                                b.shift(nr0, 0, 1),
                                                            )
                                                        }),
                                                        b.app2(c.int_mul, ns, ns),
                                                        b.app2(c.int_mul, ns0, ns0),
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_mul, ns0, ns0),
                                                            b.app2(c.int_mul, ns, ns),
                                                            sq_eq,
                                                        ),
                                                    ),
                                                    eq_01,
                                                );
                                                let eq_r = b.apps(
                                                    b.c0(int_nonneg_inj),
                                                    &[
                                                        r0,
                                                        r,
                                                        b.apps(
                                                            b.c0(int_add_cancel_left),
                                                            &[
                                                                b.app2(c.int_mul, ns, ns),
                                                                nr0,
                                                                nr,
                                                                eq_add,
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                let p1 = b.cong(
                                                    n,
                                                    np,
                                                    b.lam("_w", n, |b| {
                                                        b.app2(np_mk, b.var("_w"), b.var("r0"))
                                                    }),
                                                    s0,
                                                    s,
                                                    eq_s,
                                                );
                                                let p2 = b.cong(
                                                    n,
                                                    np,
                                                    b.lam("_w", n, |b| {
                                                        b.app2(np_mk, b.var("s"), b.var("_w"))
                                                    }),
                                                    r0,
                                                    r,
                                                    eq_r,
                                                );
                                                b.trans(
                                                    np,
                                                    b.app2(np_mk, s0, r0),
                                                    b.app2(np_mk, s, r0),
                                                    b.app2(np_mk, s, r),
                                                    p1,
                                                    p2,
                                                )
                                            })
                                        })
                                    });
                                    b.apps(
                                        nprec,
                                        &[mnp, br, b.app1(nat_isqrt_rem, b.var("a")), spec],
                                    )
                                })
                            },
                        )
                    })
                })
            })
        },
    )?;

    Some(NatIsqrtOps {
        nat_isqrt_rem,
        nat_isqrt_rem_unique,
    })
}
