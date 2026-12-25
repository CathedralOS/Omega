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
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    nat_div_ops: &NatDivOps,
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
    } = *nat_div_ops;
    // 12. nat_isqrt_rem : Nat -> NatPair  (counter with rollover at 2*s!)
    #[rustfmt::skip]
    let nat_isqrt_rem = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.nat), builder.c0(nat_pair_ty)),
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("a", nat_type, |builder| {
                let mn = builder.lam("_", nat_type, |_| nat_pair_type);
                let cz = builder.app2(np_mk, builder.c0(core.nat_zero), builder.c0(core.nat_zero));
                let cs = builder.lam("_a'", nat_type, |builder| {
                    builder.lam("ih", nat_pair_type, |builder| {
                        let mnp = builder.lam("_", nat_pair_type, |_| nat_pair_type);
                        let br = builder.lam("s", nat_type, |builder| {
                            builder.lam("r", nat_type, |builder| {
                                let cm = builder.lam("_", two, |_| nat_pair_type);
                                builder.case_two(
                                    cm,
                                    builder.app2(np_mk, builder.var("s"), builder.app1(core.nat_succ, builder.var("r"))),
                                    builder.app2(np_mk, builder.app1(core.nat_succ, builder.var("s")), builder.c0(core.nat_zero)),
                                    builder.app2(
                                        cmp.nat_eq_bool,
                                        builder.var("r"),
                                        builder.app1(core.nat_double, builder.var("s")),
                                    ),
                                )
                            })
                        });
                        builder.apps(nprec, &[mnp, br, builder.var("ih")])
                    })
                });
                builder.apps(nrec, &[mn, cz, cs, builder.var("a")])
            })
        },
    )?;

    // 13. Helper: int_succ_sq : Π(s : Int). Id Int ((s + 1) * (s + 1)) (int_succ (s * s + int_double s))
    let int_succ_sq = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("s", int_type, |builder| {
                let sqrt_term = builder.var("s");
                let ss = builder.app1(core.int_succ, sqrt_term);
                builder.id(
                    int_type,
                    builder.app2(core.int_mul, ss, ss),
                    builder.app1(
                        core.int_succ,
                        builder.app2(
                            core.int_add,
                            builder.app2(core.int_mul, sqrt_term, sqrt_term),
                            builder.app1(core.int_double, sqrt_term),
                        ),
                    ),
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("s", int_type, |builder| {
                let sqrt_term = builder.var("s");
                let ss = builder.app1(core.int_succ, sqrt_term);
                let s2 = builder.app2(core.int_mul, sqrt_term, sqrt_term);
                let ds = builder.app1(core.int_double, sqrt_term);
                // (succ s) * (succ s) = s * (succ s) + succ s = (s*s + s) + succ s = succ ((s*s + s) + s) = succ (s*s + (s + s)) = succ (s*s + double s)
                let e1 = builder.app2(mul_laws.int_mul_succ_left, sqrt_term, ss);
                let e2 = builder.cong(
                    int_type,
                    int_type,
                    builder.lam("_w", int_type, |builder| {
                        builder.app2(
                            core.int_add,
                            builder.var("_w"),
                            builder.app1(core.int_succ, builder.var("s")),
                        )
                    }),
                    builder.app2(core.int_mul, sqrt_term, ss),
                    builder.app2(core.int_add, s2, sqrt_term),
                    builder.app2(mul_laws.int_mul_succ_right, sqrt_term, sqrt_term),
                );
                let e3 = builder.app2(
                    order_laws.int_add_succ_right,
                    builder.app2(core.int_add, s2, sqrt_term),
                    sqrt_term,
                );
                let e4 = builder.cong(
                    int_type,
                    int_type,
                    builder.lam("_w", int_type, |builder| {
                        builder.app1(core.int_succ, builder.var("_w"))
                    }),
                    builder.app2(
                        core.int_add,
                        builder.app2(core.int_add, s2, sqrt_term),
                        sqrt_term,
                    ),
                    builder.app2(
                        core.int_add,
                        s2,
                        builder.app2(core.int_add, sqrt_term, sqrt_term),
                    ),
                    builder.apps(
                        builder.c0(order_laws.int_add_assoc),
                        &[s2, sqrt_term, sqrt_term],
                    ),
                );
                let e5 = builder.cong(
                    int_type,
                    int_type,
                    builder.lam("_w", int_type, |builder| {
                        let sqrt_term = builder.var("s");
                        builder.app1(
                            core.int_succ,
                            builder.app2(
                                core.int_add,
                                builder.app2(core.int_mul, sqrt_term, sqrt_term),
                                builder.var("_w"),
                            ),
                        )
                    }),
                    builder.app2(core.int_add, sqrt_term, sqrt_term),
                    ds,
                    builder.sym(
                        int_type,
                        ds,
                        builder.app2(core.int_add, sqrt_term, sqrt_term),
                        builder.app1(order_laws.int_double_eq_add, sqrt_term),
                    ),
                );
                builder.trans_chain(
                    int_type,
                    builder.app2(core.int_mul, ss, ss),
                    &[
                        (
                            builder.app2(
                                core.int_add,
                                builder.app2(core.int_mul, sqrt_term, ss),
                                ss,
                            ),
                            e1,
                        ),
                        (
                            builder.app2(
                                core.int_add,
                                builder.app2(core.int_add, s2, sqrt_term),
                                ss,
                            ),
                            e2,
                        ),
                        (
                            builder.app1(
                                core.int_succ,
                                builder.app2(
                                    core.int_add,
                                    builder.app2(core.int_add, s2, sqrt_term),
                                    sqrt_term,
                                ),
                            ),
                            e3,
                        ),
                        (
                            builder.app1(
                                core.int_succ,
                                builder.app2(
                                    core.int_add,
                                    s2,
                                    builder.app2(core.int_add, sqrt_term, sqrt_term),
                                ),
                            ),
                            e4,
                        ),
                        (
                            builder.app1(core.int_succ, builder.app2(core.int_add, s2, ds)),
                            e5,
                        ),
                    ],
                )
            })
        },
    )?;

    // 14. nat_isqrt_rem_spec :
    //     Π(a : Nat). let MkNP s r = nat_isqrt_rem a in (s*s + r = a) × (r <= 2*s)
    let isqrt_spec_ty = |builder: &Builder<'_>, left_term: TermHandle, pair: TermHandle| {
        let nat_type = builder.c0(core.nat);
        let int_type = builder.c0(core.int);
        let nat_pair_type = builder.c0(nat_pair_ty);
        let nprec1 = builder.c_level(np_rec, 1);
        builder.apps(
            nprec1,
            &[
                builder.lam("_", nat_pair_type, |builder| builder.type_n(0)),
                builder.lam("s", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        let a2 = builder.shift(left_term, 0, 2);
                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        let na = builder.app1(core.int_nonneg, a2);
                        builder.sigma(
                            "_1",
                            builder.id(
                                int_type,
                                builder.app2(core.int_add, builder.app2(core.int_mul, ns, ns), nr),
                                na,
                            ),
                            |builder| {
                                builder.app2(
                                    core.int_le,
                                    builder.shift(nr, 0, 1),
                                    builder.app1(core.int_double, builder.shift(ns, 0, 1)),
                                )
                            },
                        )
                    })
                }),
                pair,
            ],
        )
    };

    #[rustfmt::skip]
    let nat_isqrt_rem_spec = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                isqrt_spec_ty(builder, left_term, builder.app1(nat_isqrt_rem, left_term))
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("a", nat_type, |builder| {
                let mn = builder.lam("a_", nat_type, |builder| {
                    isqrt_spec_ty(builder, builder.var("a_"), builder.app1(nat_isqrt_rem, builder.var("a_")))
                });
                let cz = builder.pair(
                    builder.refl(int_type, builder.c0(core.int_zero)),
                    builder.app1(order_laws.int_le_refl, builder.c0(core.int_zero)),
                );
                let cs = builder.lam("a'", nat_type, |builder| {
                    let ih_ty = isqrt_spec_ty(builder, builder.var("a'"), builder.app1(nat_isqrt_rem, builder.var("a'")));
                    builder.lam("ih", ih_ty, |builder| {
                        let mnp = builder.lam("p_", nat_pair_type, |builder| {
                            let p_ = builder.var("p_");
                            let ap = builder.var("a'");
                            let step_p = builder.apps(
                                nprec,
                                &[
                                    builder.lam("_", nat_pair_type, |_| nat_pair_type),
                                    builder.lam("s", nat_type, |builder| {
                                        builder.lam("r", nat_type, |builder| {
                                            let cm = builder.lam("_", two, |_| nat_pair_type);
                                            builder.case_two(
                                                cm,
                                                builder.app2(
                                                    np_mk,
                                                    builder.var("s"),
                                                    builder.app1(core.nat_succ, builder.var("r")),
                                                ),
                                                builder.app2(
                                                    np_mk,
                                                    builder.app1(core.nat_succ, builder.var("s")),
                                                    builder.c0(core.nat_zero),
                                                ),
                                                builder.app2(
                                                    cmp.nat_eq_bool,
                                                    builder.var("r"),
                                                    builder.app1(core.nat_double, builder.var("s")),
                                                ),
                                            )
                                        })
                                    }),
                                    p_,
                                ],
                            );
                            builder.arrow(
                                isqrt_spec_ty(builder, ap, p_),
                                isqrt_spec_ty(builder, builder.app1(core.nat_succ, ap), step_p),
                            )
                        });
                        let br = builder.lam("s", nat_type, |builder| {
                            builder.lam("r", nat_type, |builder| {
                                let p_sr = builder.app2(np_mk, builder.var("s"), builder.var("r"));
                                builder.lam("hsr", isqrt_spec_ty(builder, builder.var("a'"), p_sr), |builder| {
                                    let eq_b = builder.app2(
                                        cmp.nat_eq_bool,
                                        builder.var("r"),
                                        builder.app1(core.nat_double, builder.var("s")),
                                    );
                                    let mt = builder.lam("fl", two, |builder| {
                                        let cm = builder.lam("_", two, |_| nat_pair_type);
                                        let next_pair = builder.case_two(
                                            cm,
                                            builder.app2(
                                                np_mk,
                                                builder.var("s"),
                                                builder.app1(core.nat_succ, builder.var("r")),
                                            ),
                                            builder.app2(
                                                np_mk,
                                                builder.app1(core.nat_succ, builder.var("s")),
                                                builder.c0(core.nat_zero),
                                            ),
                                            builder.var("fl"),
                                        );
                                        builder.arrow(
                                            builder.id(two, builder.shift(eq_b, 0, 1), builder.var("fl")),
                                            isqrt_spec_ty(builder, builder.app1(core.nat_succ, builder.var("a'")), next_pair),
                                        )
                                    });
                                    // Branch Zero: r != 2*s
                                    let br0 = builder.lam("hf", builder.id(two, eq_b, builder.two_zero()), |builder| {
                                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                        let nsr =
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("r")));
                                        let nap = builder.app1(core.int_nonneg, builder.var("a'"));
                                        let nsap =
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("a'")));
                                        let s2 = builder.app2(core.int_mul, ns, ns);
                                        let e1 = builder.app2(order_laws.int_add_succ_right, s2, nr);
                                        let e2 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                            builder.app2(core.int_add, s2, nr),
                                            nap,
                                            builder.fst(builder.var("hsr")),
                                        );
                                        let eq_new = builder.trans(
                                            int_type,
                                            builder.app2(core.int_add, s2, nsr),
                                            builder.app1(core.int_succ, builder.app2(core.int_add, s2, nr)),
                                            nsap,
                                            e1,
                                            e2,
                                        );
                                        // r <= 2*s & r != 2*s => r < 2*s => Succ r <= 2*s!
                                        // Notice int_double (NonNeg s) == NonNeg (nat_double s) BY REFL!
                                        let lt_2s = builder.apps(
                                            builder.c0(nat_le_neq_to_lt),
                                            &[
                                                builder.var("r"),
                                                builder.app1(core.nat_double, builder.var("s")),
                                                builder.snd(builder.var("hsr")),
                                                builder.var("hf"),
                                            ],
                                        );
                                        builder.pair(eq_new, lt_2s)
                                    });
                                    // Branch One: r == 2*s
                                    let br1 = builder.lam("ht", builder.id(two, eq_b, builder.two_one()), |builder| {
                                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                                        let nss =
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("s")));
                                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                        let ds = builder.app1(core.int_double, ns);
                                        let nap = builder.app1(core.int_nonneg, builder.var("a'"));
                                        let nsap =
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("a'")));
                                        let zero_int = builder.c0(core.int_zero);
                                        let s2 = builder.app2(core.int_mul, ns, ns);
                                        let r_eq_2s = builder.apps(
                                            builder.c0(cmp.nat_eq_bool_true_to_eq),
                                            &[
                                                builder.var("r"),
                                                builder.app1(core.nat_double, builder.var("s")),
                                                builder.var("ht"),
                                            ],
                                        );
                                        let nr_eq_ds = builder.cong(
                                            nat_type,
                                            int_type,
                                            builder.lam("_w", nat_type, |builder| builder.app1(core.int_nonneg, builder.var("_w"))),
                                            builder.var("r"),
                                            builder.app1(core.nat_double, builder.var("s")),
                                            r_eq_2s,
                                        );
                                        let e1 = builder.app1(
                                            order_laws.int_add_zero_right,
                                            builder.app2(core.int_mul, nss, nss),
                                        );
                                        let e2 = builder.app1(int_succ_sq, ns);
                                        let e3 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_w", int_type, |builder| {
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.shift(s2, 0, 1),
                                                        builder.var("_w"),
                                                    ),
                                                )
                                            }),
                                            ds,
                                            nr,
                                            builder.sym(int_type, nr, ds, nr_eq_ds),
                                        );
                                        let e4 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                            builder.app2(core.int_add, s2, nr),
                                            nap,
                                            builder.fst(builder.var("hsr")),
                                        );
                                        let eq_new = builder.trans_chain(
                                            int_type,
                                            builder.app2(core.int_add, builder.app2(core.int_mul, nss, nss), zero_int),
                                            &[
                                                (builder.app2(core.int_mul, nss, nss), e1),
                                                (builder.app1(core.int_succ, builder.app2(core.int_add, s2, ds)), e2),
                                                (builder.app1(core.int_succ, builder.app2(core.int_add, s2, nr)), e3),
                                                (nsap, e4),
                                            ],
                                        );
                                        let le_new = builder.app1(
                                            nat_nonneg,
                                            builder.app1(core.nat_double, builder.app1(core.nat_succ, builder.var("s"))),
                                        );
                                        builder.pair(eq_new, le_new)
                                    });
                                    builder.apps(builder.case_two(mt, br0, br1, eq_b), &[builder.refl(two, eq_b)])
                                })
                            })
                        });
                        builder.apps(
                            nprec,
                            &[mnp, br, builder.app1(nat_isqrt_rem, builder.var("a'")), builder.var("ih")],
                        )
                    })
                });
                builder.apps(nrec, &[mn, cz, cs, builder.var("a")])
            })
        },
    )?;

    // 15. isqrt_no_lt :
    //     Π(s1 r1 s2 r2 : Nat). s1*s1 + r1 = s2*s2 + r2 -> r1 <= 2*s1 -> s1 < s2 -> Empty
    #[rustfmt::skip]
    let isqrt_no_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let empty = builder.empty();
            builder.pi("s1", nat_type, |builder| {
                builder.pi("r1", nat_type, |builder| {
                    builder.pi("s2", nat_type, |builder| {
                        builder.pi("r2", nat_type, |builder| {
                            let ns1 = builder.app1(core.int_nonneg, builder.var("s1"));
                            let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                            let ns2 = builder.app1(core.int_nonneg, builder.var("s2"));
                            let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                            builder.arrow(
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_add, builder.app2(core.int_mul, ns1, ns1), nr1),
                                    builder.app2(core.int_add, builder.app2(core.int_mul, ns2, ns2), nr2),
                                ),
                                builder.arrow(
                                    builder.app2(core.int_le, nr1, builder.app1(core.int_double, ns1)),
                                    builder.arrow(builder.app2(core.int_lt, ns1, ns2), empty),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("s1", nat_type, |builder| {
                builder.lam("r1", nat_type, |builder| {
                    builder.lam("s2", nat_type, |builder| {
                        builder.lam("r2", nat_type, |builder| {
                            let ns1 = builder.app1(core.int_nonneg, builder.var("s1"));
                            let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                            let ns2 = builder.app1(core.int_nonneg, builder.var("s2"));
                            let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                            builder.lam(
                                "heq",
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_add, builder.app2(core.int_mul, ns1, ns1), nr1),
                                    builder.app2(core.int_add, builder.app2(core.int_mul, ns2, ns2), nr2),
                                ),
                                |builder| {
                                    let ns1 = builder.app1(core.int_nonneg, builder.var("s1"));
                                    let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                    builder.lam(
                                        "hr1",
                                        builder.app2(core.int_le, nr1, builder.app1(core.int_double, ns1)),
                                        |builder| {
                                            let ns1 = builder.app1(core.int_nonneg, builder.var("s1"));
                                            let ns2 = builder.app1(core.int_nonneg, builder.var("s2"));
                                            builder.lam("hss", builder.app2(core.int_lt, ns1, ns2), |builder| {
                                                let ns1 = builder.app1(core.int_nonneg, builder.var("s1"));
                                                let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                                let ns2 = builder.app1(core.int_nonneg, builder.var("s2"));
                                                let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                                                let one = builder.c0(core.int_one);
                                                let s1p1 = builder.app2(core.int_add, ns1, one);
                                                let s1_sq = builder.app2(core.int_mul, ns1, ns1);
                                                let s2_sq = builder.app2(core.int_mul, ns2, ns2);
                                                let ds1 = builder.app1(core.int_double, ns1);
                                                let lhs = builder.app2(core.int_add, s1_sq, nr1);
                                                let mid = builder.app2(core.int_add, s1_sq, ds1);
                                                let rhs = builder.app2(core.int_add, s2_sq, nr2);
                                                // 1. s1*s1 + r1 <= s1*s1 + 2*s1
                                                let p1 = builder.apps(
                                                    builder.c0(order_laws.int_add_monotone_both),
                                                    &[
                                                        s1_sq,
                                                        s1_sq,
                                                        nr1,
                                                        ds1,
                                                        builder.app1(order_laws.int_le_refl, s1_sq),
                                                        builder.var("hr1"),
                                                    ],
                                                );
                                                // 2. s1*s1 + 2*s1 < (s1+1)*(s1+1)  (since mid + 1 = succ mid = (s1+1)*(s1+1)!)
                                                let eq_sq = builder.sym(
                                                    int_type,
                                                    builder.app2(core.int_mul, s1p1, s1p1),
                                                    builder.app1(core.int_succ, mid),
                                                    builder.app1(int_succ_sq, ns1),
                                                );
                                                let p2 = builder.apps(
                                                    builder.c0(order_laws.int_eq_to_le),
                                                    &[
                                                        builder.app2(core.int_add, mid, one),
                                                        builder.app2(core.int_mul, s1p1, s1p1),
                                                        eq_sq,
                                                    ],
                                                );
                                                let p12 = builder.apps(
                                                    builder.c0(order_laws.int_le_lt_trans),
                                                    &[
                                                        lhs,
                                                        mid,
                                                        builder.app2(core.int_mul, s1p1, s1p1),
                                                        p1,
                                                        p2,
                                                    ],
                                                );
                                                // 3. (s1+1)*(s1+1) <= (s1+1)*s2 <= s2*s2
                                                let s1p1_nn = builder.app1(
                                                    nat_nonneg,
                                                    builder.app1(core.nat_succ, builder.var("s1")),
                                                );
                                                let p3a = builder.apps(
                                                    builder.c0(mul_laws.int_mul_le_mono_left),
                                                    &[s1p1, s1p1, ns2, s1p1_nn, builder.var("hss")],
                                                );
                                                let p3b = builder.apps(
                                                    builder.c0(mul_laws.int_mul_le_mono_right),
                                                    &[
                                                        s1p1,
                                                        ns2,
                                                        ns2,
                                                        builder.app1(nat_nonneg, builder.var("s2")),
                                                        builder.var("hss"),
                                                    ],
                                                );
                                                let p3 = builder.apps(
                                                    builder.c0(order_laws.int_le_trans),
                                                    &[
                                                        builder.app2(core.int_mul, s1p1, s1p1),
                                                        builder.app2(core.int_mul, s1p1, ns2),
                                                        s2_sq,
                                                        p3a,
                                                        p3b,
                                                    ],
                                                );
                                                // 4. s2*s2 <= s2*s2 + r2
                                                let p4_raw = builder.apps(
                                                    builder.c0(order_laws.int_add_monotone_both),
                                                    &[
                                                        s2_sq,
                                                        s2_sq,
                                                        builder.c0(core.int_zero),
                                                        nr2,
                                                        builder.app1(order_laws.int_le_refl, s2_sq),
                                                        builder.app1(nat_nonneg, builder.var("r2")),
                                                    ],
                                                );
                                                let p4 = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_left),
                                                    &[
                                                        builder.app2(core.int_add, s2_sq, builder.c0(core.int_zero)),
                                                        s2_sq,
                                                        rhs,
                                                        builder.app1(order_laws.int_add_zero_right, s2_sq),
                                                        p4_raw,
                                                    ],
                                                );
                                                let p34 = builder.apps(
                                                    builder.c0(order_laws.int_le_trans),
                                                    &[
                                                        builder.app2(core.int_mul, s1p1, s1p1),
                                                        s2_sq,
                                                        rhs,
                                                        p3,
                                                        p4,
                                                    ],
                                                );
                                                let lt_rhs = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        builder.app2(core.int_mul, s1p1, s1p1),
                                                        rhs,
                                                        p12,
                                                        p34,
                                                    ],
                                                );
                                                let lt_self = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        rhs,
                                                        lhs,
                                                        builder.sym(int_type, lhs, rhs, builder.var("heq")),
                                                        lt_rhs,
                                                    ],
                                                );
                                                builder.apps(builder.c0(order_laws.int_lt_irrefl), &[lhs, lt_self])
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
    #[rustfmt::skip]
    let nat_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            builder.pi("a", nat_type, |builder| {
                builder.pi("s", nat_type, |builder| {
                    builder.pi("r", nat_type, |builder| {
                        let na = builder.app1(core.int_nonneg, builder.var("a"));
                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        builder.arrow(
                            builder.id(int_type, builder.app2(core.int_add, builder.app2(core.int_mul, ns, ns), nr), na),
                            builder.arrow(
                                builder.app2(core.int_le, nr, builder.app1(core.int_double, ns)),
                                builder.id(
                                    nat_pair_type,
                                    builder.app1(nat_isqrt_rem, builder.var("a")),
                                    builder.app2(np_mk, builder.var("s"), builder.var("r")),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("s", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        let na = builder.app1(core.int_nonneg, builder.var("a"));
                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        builder.lam(
                            "heq",
                            builder.id(int_type, builder.app2(core.int_add, builder.app2(core.int_mul, ns, ns), nr), na),
                            |builder| {
                                let ns = builder.app1(core.int_nonneg, builder.var("s"));
                                let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                builder.lam("hr", builder.app2(core.int_le, nr, builder.app1(core.int_double, ns)), |builder| {
                                    let spec = builder.app1(nat_isqrt_rem_spec, builder.var("a"));
                                    let mnp = builder.lam("p_", nat_pair_type, |builder| {
                                        builder.arrow(
                                            isqrt_spec_ty(builder, builder.var("a"), builder.var("p_")),
                                            builder.id(
                                                nat_pair_type,
                                                builder.var("p_"),
                                                builder.app2(np_mk, builder.var("s"), builder.var("r")),
                                            ),
                                        )
                                    });
                                    let br = builder.lam("s0", nat_type, |builder| {
                                        builder.lam("r0", nat_type, |builder| {
                                            let p0 = builder.app2(np_mk, builder.var("s0"), builder.var("r0"));
                                            builder.lam("h0", isqrt_spec_ty(builder, builder.var("a"), p0), |builder| {
                                                let s0 = builder.var("s0");
                                                let r0 = builder.var("r0");
                                                let sqrt_term = builder.var("s");
                                                let remainder_term = builder.var("r");
                                                let na = builder.app1(core.int_nonneg, builder.var("a"));
                                                let ns0 = builder.app1(core.int_nonneg, s0);
                                                let nr0 = builder.app1(core.int_nonneg, r0);
                                                let ns = builder.app1(core.int_nonneg, sqrt_term);
                                                let nr = builder.app1(core.int_nonneg, remainder_term);
                                                let sum0 = builder.app2(
                                                    core.int_add,
                                                    builder.app2(core.int_mul, ns0, ns0),
                                                    nr0,
                                                );
                                                let sum1 = builder.app2(
                                                    core.int_add,
                                                    builder.app2(core.int_mul, ns, ns),
                                                    nr,
                                                );
                                                let eq_01 = builder.trans(
                                                    int_type,
                                                    sum0,
                                                    na,
                                                    sum1,
                                                    builder.fst(builder.var("h0")),
                                                    builder.sym(int_type, sum1, na, builder.var("heq")),
                                                );
                                                let eq_10 = builder.sym(int_type, sum0, sum1, eq_01);
                                                let eq_s = builder.apps(
                                                    builder.c0(nat_eq_from_not_lt),
                                                    &[
                                                        s0,
                                                        sqrt_term,
                                                        builder.apps(
                                                            builder.c0(isqrt_no_lt),
                                                            &[
                                                                s0,
                                                                r0,
                                                                sqrt_term,
                                                                remainder_term,
                                                                eq_01,
                                                                builder.snd(builder.var("h0")),
                                                            ],
                                                        ),
                                                        builder.apps(
                                                            builder.c0(isqrt_no_lt),
                                                            &[sqrt_term, remainder_term, s0, r0, eq_10, builder.var("hr")],
                                                        ),
                                                    ],
                                                );
                                                let sq_eq = builder.cong(
                                                    nat_type,
                                                    int_type,
                                                    builder.lam("_w", nat_type, |builder| {
                                                        let nw = builder.app1(core.int_nonneg, builder.var("_w"));
                                                        builder.app2(core.int_mul, nw, nw)
                                                    }),
                                                    s0,
                                                    sqrt_term,
                                                    eq_s,
                                                );
                                                let sum_s_r0 = builder.app2(
                                                    core.int_add,
                                                    builder.app2(core.int_mul, ns, ns),
                                                    nr0,
                                                );
                                                let eq_add = builder.trans(
                                                    int_type,
                                                    sum_s_r0,
                                                    sum0,
                                                    sum1,
                                                    builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("_w", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("_w"),
                                                                builder.shift(nr0, 0, 1),
                                                            )
                                                        }),
                                                        builder.app2(core.int_mul, ns, ns),
                                                        builder.app2(core.int_mul, ns0, ns0),
                                                        builder.sym(
                                                            int_type,
                                                            builder.app2(core.int_mul, ns0, ns0),
                                                            builder.app2(core.int_mul, ns, ns),
                                                            sq_eq,
                                                        ),
                                                    ),
                                                    eq_01,
                                                );
                                                let eq_r = builder.apps(
                                                    builder.c0(int_nonneg_inj),
                                                    &[
                                                        r0,
                                                        remainder_term,
                                                        builder.apps(
                                                            builder.c0(int_add_cancel_left),
                                                            &[
                                                                builder.app2(core.int_mul, ns, ns),
                                                                nr0,
                                                                nr,
                                                                eq_add,
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                let p1 = builder.cong(
                                                    nat_type,
                                                    nat_pair_type,
                                                    builder.lam("_w", nat_type, |builder| {
                                                        builder.app2(np_mk, builder.var("_w"), builder.var("r0"))
                                                    }),
                                                    s0,
                                                    sqrt_term,
                                                    eq_s,
                                                );
                                                let p2 = builder.cong(
                                                    nat_type,
                                                    nat_pair_type,
                                                    builder.lam("_w", nat_type, |builder| {
                                                        builder.app2(np_mk, builder.var("s"), builder.var("_w"))
                                                    }),
                                                    r0,
                                                    remainder_term,
                                                    eq_r,
                                                );
                                                builder.trans(
                                                    nat_pair_type,
                                                    builder.app2(np_mk, s0, r0),
                                                    builder.app2(np_mk, sqrt_term, r0),
                                                    builder.app2(np_mk, sqrt_term, remainder_term),
                                                    p1,
                                                    p2,
                                                )
                                            })
                                        })
                                    });
                                    builder.apps(
                                        nprec,
                                        &[mnp, br, builder.app1(nat_isqrt_rem, builder.var("a")), spec],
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
