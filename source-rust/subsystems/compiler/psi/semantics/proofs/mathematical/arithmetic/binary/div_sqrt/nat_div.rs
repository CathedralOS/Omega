// Emits unary `Nat` Euclidean division (`nat_div_rem`), its specification and uniqueness
// theorems, and shared `NatPair`/`BinDivRem` inductives for `binary/div_sqrt`.

use super::*;

pub(super) struct NatDivOps {
    pub(super) nat_pair_ty: u32, // `NatPair := MkNP Nat Nat` carrying `(q, r)` or `(s, r)`.
    pub(super) np_mk: u32,
    pub(super) np_rec: u32,
    pub(super) bin_div_rem_ty: u32, // `BinDivRem := MkBDR BinInt BinInt` for lifted binary outputs.
    pub(super) bin_div_rem_mk: u32,
    pub(super) bin_div_rem_rec: u32,
    pub(super) int_nonneg_inj: u32,
    pub(super) int_add_cancel_left: u32,
    pub(super) nat_nonneg: u32,
    pub(super) nat_le_neq_to_lt: u32,
    pub(super) nat_eq_from_not_lt: u32,
    pub(super) nat_div_rem: u32, // Rollover counter on `a`: increments `r`, resets to 0 when `S r == d`.
    pub(super) nat_div_rem_unique: u32,
}

pub(super) fn emit_nat_div_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
) -> Option<NatDivOps> {
    let nat_t = arena.insert(Term::Constant {
        declaration: core.nat,
        levels: Vec::new(),
    });
    let bi_t = arena.insert(Term::Constant {
        declaration: ops.bin_int,
        levels: Vec::new(),
    });

    // 1. Inductive NatPair := MkNP Nat Nat
    let nat_pair_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(nat_t),
            PlainField::Payload(nat_t),
        ]])?,
    )?;
    let (np_mk, np_rec) = (nat_pair_ty + 1, nat_pair_ty + 2);

    // 2. Inductive BinDivRem := MkBDR BinInt BinInt
    let bin_div_rem_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bi_t),
            PlainField::Payload(bi_t),
        ]])?,
    )?;
    let (bin_div_rem_mk, bin_div_rem_rec) = (bin_div_rem_ty + 1, bin_div_rem_ty + 2);

    // 3. Helper: int_nonneg_inj : Π(a b : Nat). Id Int (NonNeg a) (NonNeg b) -> Id Nat a b
    let int_nonneg_inj = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b_", nat_type, |builder| {
                    builder.arrow(
                        builder.id(
                            int_type,
                            builder.app1(core.int_nonneg, builder.var("a")),
                            builder.app1(core.int_nonneg, builder.var("b_")),
                        ),
                        builder.id(nat_type, builder.var("a"), builder.var("b_")),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let irec = builder.c_level(core.int_rec, 0);
            let proj = builder.lam("z", int_type, |builder| {
                builder.apps(
                    irec,
                    &[
                        builder.lam("_", int_type, |_| nat_type),
                        builder.lam("k", nat_type, |builder| builder.var("k")),
                        builder.lam("_", nat_type, |builder| builder.c0(core.nat_zero)),
                        builder.var("z"),
                    ],
                )
            });
            builder.lam("a", nat_type, |builder| {
                builder.lam("b_", nat_type, |builder| {
                    let hty = builder.id(
                        int_type,
                        builder.app1(core.int_nonneg, builder.var("a")),
                        builder.app1(core.int_nonneg, builder.var("b_")),
                    );
                    builder.lam("h", hty, |builder| {
                        builder.cong(
                            int_type,
                            nat_type,
                            proj,
                            builder.app1(core.int_nonneg, builder.var("a")),
                            builder.app1(core.int_nonneg, builder.var("b_")),
                            builder.var("h"),
                        )
                    })
                })
            })
        },
    )?;

    // 4. Helper: int_add_cancel_left : Π(k a b : Int). Id Int (k + a) (k + b) -> Id Int a b
    let int_add_cancel_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("k", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("b_", int_type, |builder| {
                        builder.arrow(
                            builder.id(
                                int_type,
                                builder.app2(core.int_add, builder.var("k"), builder.var("a")),
                                builder.app2(core.int_add, builder.var("k"), builder.var("b_")),
                            ),
                            builder.id(int_type, builder.var("a"), builder.var("b_")),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("k", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("b_", int_type, |builder| {
                        let hty = builder.id(
                            int_type,
                            builder.app2(core.int_add, builder.var("k"), builder.var("a")),
                            builder.app2(core.int_add, builder.var("k"), builder.var("b_")),
                        );
                        builder.lam("h", hty, |builder| {
                            let index_term = builder.var("k");
                            let left_term = builder.var("a");
                            let bv = builder.var("b_");
                            let ka = builder.app2(core.int_add, index_term, left_term);
                            let kb = builder.app2(core.int_add, index_term, bv);
                            let ak = builder.app2(core.int_add, left_term, index_term);
                            let bk = builder.app2(core.int_add, bv, index_term);
                            let sub_k = builder.lam("_w", int_type, |builder| {
                                builder.app2(core.int_sub, builder.var("_w"), builder.var("k"))
                            });
                            let e_ka = builder.trans(
                                int_type,
                                builder.app2(core.int_sub, ka, index_term),
                                builder.app2(core.int_sub, ak, index_term),
                                left_term,
                                builder.cong(
                                    int_type,
                                    int_type,
                                    sub_k,
                                    ka,
                                    ak,
                                    builder.app2(order_laws.int_add_comm, index_term, left_term),
                                ),
                                builder.app2(
                                    binary_add_laws.int_sub_add_cancel_right,
                                    left_term,
                                    index_term,
                                ),
                            );
                            let e_kb = builder.trans(
                                int_type,
                                builder.app2(core.int_sub, kb, index_term),
                                builder.app2(core.int_sub, bk, index_term),
                                bv,
                                builder.cong(
                                    int_type,
                                    int_type,
                                    sub_k,
                                    kb,
                                    bk,
                                    builder.app2(order_laws.int_add_comm, index_term, bv),
                                ),
                                builder.app2(
                                    binary_add_laws.int_sub_add_cancel_right,
                                    bv,
                                    index_term,
                                ),
                            );
                            let e1 = builder.sym(
                                int_type,
                                builder.app2(core.int_sub, ka, index_term),
                                left_term,
                                e_ka,
                            );
                            let e2 =
                                builder.cong(int_type, int_type, sub_k, ka, kb, builder.var("h"));
                            builder.trans_chain(
                                int_type,
                                left_term,
                                &[
                                    (builder.app2(core.int_sub, ka, index_term), e1),
                                    (builder.app2(core.int_sub, kb, index_term), e2),
                                    (bv, e_kb),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 5. Helper: nat_le_zero : Π(k : Nat). int_le int_zero (NonNeg k)
    let nat_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                builder.app2(
                    core.int_le,
                    builder.c0(core.int_zero),
                    builder.app1(core.int_nonneg, builder.var("k")),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let nk = builder.app1(core.int_nonneg, index_term);
                builder.pair(index_term, builder.app1(order_laws.int_add_zero_left, nk))
            })
        },
    )?;

    // 6. Helper: nat_le_neq_to_lt :
    //    Π(a b : Nat). int_le (NonNeg a) (NonNeg b) -> Id Two (nat_eq_bool a b) Zero -> int_lt (NonNeg a) (NonNeg b)
    #[rustfmt::skip]
    let nat_le_neq_to_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("a", nat_type, |builder| {
                builder.pi("b_", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b_");
                    builder.arrow(
                        builder.app2(core.int_le, builder.app1(core.int_nonneg, left_term), builder.app1(core.int_nonneg, bv)),
                        builder.arrow(
                            builder.id(two, builder.app2(cmp.nat_eq_bool, left_term, bv), builder.two_zero()),
                            builder.app2(core.int_lt, builder.app1(core.int_nonneg, left_term), builder.app1(core.int_nonneg, bv)),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b_", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b_");
                    builder.lam(
                        "hle",
                        builder.app2(core.int_le, builder.app1(core.int_nonneg, left_term), builder.app1(core.int_nonneg, bv)),
                        |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b_");
                            builder.lam(
                                "hne",
                                builder.id(two, builder.app2(cmp.nat_eq_bool, left_term, bv), builder.two_zero()),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let hle = builder.var("hle");
                                    let witness = builder.fst(hle);
                                    let ek = builder.snd(hle);
                                    let mk = builder.lam("k_", nat_type, |builder| {
                                        let na = builder.app1(core.int_nonneg, builder.var("a"));
                                        let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                        let nk = builder.app1(core.int_nonneg, builder.var("k_"));
                                        builder.arrow(
                                            builder.id(int_type, builder.app2(core.int_add, na, nk), nb),
                                            builder.app2(core.int_lt, na, nb),
                                        )
                                    });
                                    let cz = builder.lam(
                                        "eq0",
                                        builder.id(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app1(core.int_nonneg, left_term),
                                                builder.c0(core.int_zero),
                                            ),
                                            builder.app1(core.int_nonneg, bv),
                                        ),
                                        |builder| {
                                            let left_term = builder.var("a");
                                            let bv = builder.var("b_");
                                            let na = builder.app1(core.int_nonneg, left_term);
                                            let nb = builder.app1(core.int_nonneg, bv);
                                            let eq_ab = builder.apps(
                                                builder.c0(int_nonneg_inj),
                                                &[
                                                    left_term,
                                                    bv,
                                                    builder.trans(
                                                        int_type,
                                                        na,
                                                        builder.app2(core.int_add, na, builder.c0(core.int_zero)),
                                                        nb,
                                                        builder.sym(
                                                            int_type,
                                                            builder.app2(core.int_add, na, builder.c0(core.int_zero)),
                                                            na,
                                                            builder.app1(order_laws.int_add_zero_right, na),
                                                        ),
                                                        builder.var("eq0"),
                                                    ),
                                                ],
                                            );
                                            let eq_bool = builder.trans(
                                                two,
                                                builder.two_one(),
                                                builder.app2(cmp.nat_eq_bool, left_term, left_term),
                                                builder.two_zero(),
                                                builder.sym(
                                                    two,
                                                    builder.app2(cmp.nat_eq_bool, left_term, left_term),
                                                    builder.two_one(),
                                                    builder.app1(cmp.nat_eq_bool_refl, left_term),
                                                ),
                                                builder.trans(
                                                    two,
                                                    builder.app2(cmp.nat_eq_bool, left_term, left_term),
                                                    builder.app2(cmp.nat_eq_bool, left_term, bv),
                                                    builder.two_zero(),
                                                    builder.cong(
                                                        nat_type,
                                                        two,
                                                        builder.lam("_w", nat_type, |builder| {
                                                            builder.app2(
                                                                cmp.nat_eq_bool,
                                                                builder.var("a"),
                                                                builder.var("_w"),
                                                            )
                                                        }),
                                                        left_term,
                                                        bv,
                                                        eq_ab,
                                                    ),
                                                    builder.var("hne"),
                                                ),
                                            );
                                            // One = Zero -> goal
                                            let goal = builder.app2(core.int_lt, na, nb);
                                            let mot = builder.lam("_tw", two, |builder| {
                                                let tw = builder.var("_tw");
                                                builder.lam("_tp", builder.id(two, builder.two_one(), tw), |builder| {
                                                    let goal2 = builder.shift(goal, 0, 2);
                                                    let dm = builder.lam("_b", two, |builder| builder.type_n(0));
                                                    builder.case_two(
                                                        dm,
                                                        goal2,
                                                        builder.id(two, builder.two_one(), builder.two_one()),
                                                        builder.var("_tw"),
                                                    )
                                                })
                                            });
                                            builder.id_elim(
                                                mot,
                                                builder.refl(two, builder.two_one()),
                                                builder.two_zero(),
                                                eq_bool,
                                            )
                                        },
                                    );
                                    let cs = builder.lam("k'", nat_type, |builder| {
                                        let ih_ty = builder.arrow(
                                            builder.id(
                                                int_type,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app1(core.int_nonneg, builder.var("a")),
                                                    builder.app1(core.int_nonneg, builder.var("k'")),
                                                ),
                                                builder.app1(core.int_nonneg, builder.var("b_")),
                                            ),
                                            builder.app2(
                                                core.int_lt,
                                                builder.app1(core.int_nonneg, builder.var("a")),
                                                builder.app1(core.int_nonneg, builder.var("b_")),
                                            ),
                                        );
                                        builder.lam("_ih", ih_ty, |builder| {
                                            let na = builder.app1(core.int_nonneg, builder.var("a"));
                                            let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                            let sk = builder.app1(core.nat_succ, builder.var("k'"));
                                            builder.lam(
                                                "eqs",
                                                builder.id(
                                                    int_type,
                                                    builder.app2(core.int_add, na, builder.app1(core.int_nonneg, sk)),
                                                    nb,
                                                ),
                                                |builder| {
                                                    let na = builder.app1(core.int_nonneg, builder.var("a"));
                                                    let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                                    let kp = builder.var("k'");
                                                    let nkp = builder.app1(core.int_nonneg, kp);
                                                    let one = builder.c0(core.int_one);
                                                    let one_n =
                                                        builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                                                    let nsk = builder
                                                        .app1(core.int_nonneg, builder.app1(core.nat_succ, kp));
                                                    let a1 = builder.app2(core.int_add, na, one);
                                                    let a1_k = builder.app2(core.int_add, a1, nkp);
                                                    let a_1k = builder.app2(
                                                        core.int_add,
                                                        na,
                                                        builder.app2(core.int_add, one, nkp),
                                                    );
                                                    let a_sk = builder.app2(core.int_add, na, nsk);
                                                    let e1 = builder.apps(
                                                        builder.c0(order_laws.int_add_assoc),
                                                        &[na, one, nkp],
                                                    );
                                                    let e2 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("_w", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app1(core.int_nonneg, builder.var("a")),
                                                                builder.var("_w"),
                                                            )
                                                        }),
                                                        builder.app2(core.int_add, one, nkp),
                                                        nsk,
                                                        builder.app2(order_laws.int_add_nonneg_add, one_n, kp),
                                                    );
                                                    let eq = builder.trans_chain(
                                                        int_type,
                                                        a1_k,
                                                        &[
                                                            (a_1k, e1),
                                                            (a_sk, e2),
                                                            (nb, builder.var("eqs")),
                                                        ],
                                                    );
                                                    builder.ascribe(
                                                        builder.app2(core.int_lt, na, nb),
                                                        builder.pair(kp, eq),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    builder.apps(nrec, &[mk, cz, cs, witness, ek])
                                },
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 7. Helper: nat_eq_from_not_lt :
    //    Π(x y : Nat). (int_lt (NonNeg x) (NonNeg y) -> Empty)
    //               -> (int_lt (NonNeg y) (NonNeg x) -> Empty) -> Id Nat x y
    #[rustfmt::skip]
    let nat_eq_from_not_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let empty = builder.empty();
            builder.pi("x", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let nx = builder.app1(core.int_nonneg, builder.var("x"));
                    let ny = builder.app1(core.int_nonneg, builder.var("y"));
                    builder.arrow(
                        builder.arrow(builder.app2(core.int_lt, nx, ny), empty),
                        builder.arrow(
                            builder.arrow(builder.app2(core.int_lt, ny, nx), empty),
                            builder.id(nat_type, builder.var("x"), builder.var("y")),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let empty = builder.empty();
            let nrec = builder.c_level(core.nat_rec, 0);
            // Helper: 0 < NonNeg (Succ k)
            let zero_lt_succ = |builder: &Builder<'_>, index_term: TermHandle| {
                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                let one = builder.c0(core.int_one);
                let nk = builder.app1(core.int_nonneg, index_term);
                let nsk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, index_term));
                let z1 = builder.app2(core.int_add, builder.c0(core.int_zero), one);
                // int_add (0 + 1) (NonNeg k) = NonNeg (Succ k)
                let e1 = builder.cong(
                    int_type,
                    int_type,
                    builder.lam("_w", int_type, |builder| {
                        builder.app2(core.int_add, builder.var("_w"), builder.shift(nk, 0, 1))
                    }),
                    z1,
                    one,
                    builder.app1(order_laws.int_add_zero_left, one),
                );
                let e2 = builder.app2(order_laws.int_add_nonneg_add, one_n, index_term);
                builder.ascribe(
                    builder.app2(core.int_lt, builder.c0(core.int_zero), nsk),
                    builder.pair(
                        index_term,
                        builder.trans(
                            int_type,
                            builder.app2(core.int_add, z1, nk),
                            builder.app2(core.int_add, one, nk),
                            nsk,
                            e1,
                            e2,
                        ),
                    ),
                )
            };
            // Helper: NonNeg a < NonNeg b -> NonNeg (Succ a) < NonNeg (Succ b)
            let succ_lt = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, hlt: TermHandle| {
                let na = builder.app1(core.int_nonneg, left_term);
                let nb = builder.app1(core.int_nonneg, bv);
                let nsa = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term));
                let nsb = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, bv));
                let one = builder.c0(core.int_one);
                // a + 1 <= b => (a + 1) + 1 <= b + 1, and NonNeg (Succ x) = int_add (NonNeg x) 1!
                let le1 = builder.apps(
                    builder.c0(order_laws.int_add_monotone_both),
                    &[
                        builder.app2(core.int_add, na, one),
                        nb,
                        one,
                        one,
                        hlt,
                        builder.app1(order_laws.int_le_refl, one),
                    ],
                );
                // @Cleanup: `e_a`, `nsa`, and `nsb` are dead because
                // `int_add (NonNeg a) (NonNeg (Succ 0))` reduces to `NonNeg (Succ a)` by `Refl`.
                let e_a = builder.sym(
                    int_type,
                    builder.app2(core.int_add, na, one),
                    nsa,
                    builder.app1(order_laws.int_add_zero_right, nsa),
                );
                let _ = e_a;
                let _ = (nsa, nsb);
                le1
            };
            builder.lam("x", nat_type, |builder| {
                let mx = builder.lam("x_", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let nx = builder.app1(core.int_nonneg, builder.var("x_"));
                        let ny = builder.app1(core.int_nonneg, builder.var("y"));
                        builder.arrow(
                            builder.arrow(builder.app2(core.int_lt, nx, ny), empty),
                            builder.arrow(
                                builder.arrow(builder.app2(core.int_lt, ny, nx), empty),
                                builder.id(nat_type, builder.var("x_"), builder.var("y")),
                            ),
                        )
                    })
                });
                let cx0 = builder.lam("y", nat_type, |builder| {
                    let my = builder.lam("y_", nat_type, |builder| {
                        let nz = builder.c0(core.int_zero);
                        let ny = builder.app1(core.int_nonneg, builder.var("y_"));
                        builder.arrow(
                            builder.arrow(builder.app2(core.int_lt, nz, ny), empty),
                            builder.arrow(
                                builder.arrow(builder.app2(core.int_lt, ny, nz), empty),
                                builder.id(nat_type, builder.c0(core.nat_zero), builder.var("y_")),
                            ),
                        )
                    });
                    let cy0 = builder.lam(
                        "_1",
                        builder.arrow(builder.app2(core.int_lt, builder.c0(core.int_zero), builder.c0(core.int_zero)), empty),
                        |builder| {
                            builder.lam(
                                "_2",
                                builder.arrow(
                                    builder.app2(core.int_lt, builder.c0(core.int_zero), builder.c0(core.int_zero)),
                                    empty,
                                ),
                                |builder| builder.refl(nat_type, builder.c0(core.nat_zero)),
                            )
                        },
                    );
                    let cys = builder.lam("y'", nat_type, |builder| {
                        let ih_ty = {
                            let nz = builder.c0(core.int_zero);
                            let ny = builder.app1(core.int_nonneg, builder.var("y'"));
                            builder.arrow(
                                builder.arrow(builder.app2(core.int_lt, nz, ny), empty),
                                builder.arrow(
                                    builder.arrow(builder.app2(core.int_lt, ny, nz), empty),
                                    builder.id(nat_type, builder.c0(core.nat_zero), builder.var("y'")),
                                ),
                            )
                        };
                        builder.lam("_ihy", ih_ty, |builder| {
                            let sy = builder.app1(core.nat_succ, builder.var("y'"));
                            let nsy = builder.app1(core.int_nonneg, sy);
                            builder.lam(
                                "hxy",
                                builder.arrow(builder.app2(core.int_lt, builder.c0(core.int_zero), nsy), empty),
                                |builder| {
                                    let sy = builder.app1(core.nat_succ, builder.var("y'"));
                                    let nsy = builder.app1(core.int_nonneg, sy);
                                    builder.lam(
                                        "_hyx",
                                        builder.arrow(builder.app2(core.int_lt, nsy, builder.c0(core.int_zero)), empty),
                                        |builder| {
                                            let absurd = builder.apps(
                                                builder.var("hxy"),
                                                &[zero_lt_succ(builder, builder.var("y'"))],
                                            );
                                            builder.empty_elim(
                                                builder.id(
                                                    nat_type,
                                                    builder.c0(core.nat_zero),
                                                    builder.app1(core.nat_succ, builder.var("y'")),
                                                ),
                                                absurd,
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    });
                    builder.apps(nrec, &[my, cy0, cys, builder.var("y")])
                });
                let cxs = builder.lam("x'", nat_type, |builder| {
                    let ih_ty = builder.pi("y", nat_type, |builder| {
                        let nx = builder.app1(core.int_nonneg, builder.var("x'"));
                        let ny = builder.app1(core.int_nonneg, builder.var("y"));
                        builder.arrow(
                            builder.arrow(builder.app2(core.int_lt, nx, ny), empty),
                            builder.arrow(
                                builder.arrow(builder.app2(core.int_lt, ny, nx), empty),
                                builder.id(nat_type, builder.var("x'"), builder.var("y")),
                            ),
                        )
                    });
                    builder.lam("ihx", ih_ty, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let my = builder.lam("y_", nat_type, |builder| {
                                let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                let nsx = builder.app1(core.int_nonneg, sx);
                                let ny = builder.app1(core.int_nonneg, builder.var("y_"));
                                builder.arrow(
                                    builder.arrow(builder.app2(core.int_lt, nsx, ny), empty),
                                    builder.arrow(
                                        builder.arrow(builder.app2(core.int_lt, ny, nsx), empty),
                                        builder.id(nat_type, sx, builder.var("y_")),
                                    ),
                                )
                            });
                            let cy0 = {
                                let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                let nsx = builder.app1(core.int_nonneg, sx);
                                builder.lam(
                                    "_hxy",
                                    builder.arrow(builder.app2(core.int_lt, nsx, builder.c0(core.int_zero)), empty),
                                    |builder| {
                                        let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                        let nsx = builder.app1(core.int_nonneg, sx);
                                        builder.lam(
                                            "hyx",
                                            builder.arrow(builder.app2(core.int_lt, builder.c0(core.int_zero), nsx), empty),
                                            |builder| {
                                                let absurd = builder.apps(
                                                    builder.var("hyx"),
                                                    &[zero_lt_succ(builder, builder.var("x'"))],
                                                );
                                                builder.empty_elim(
                                                    builder.id(
                                                        nat_type,
                                                        builder.app1(core.nat_succ, builder.var("x'")),
                                                        builder.c0(core.nat_zero),
                                                    ),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            };
                            let cys = builder.lam("y'", nat_type, |builder| {
                                let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                let nsx = builder.app1(core.int_nonneg, sx);
                                let ih_y = builder.arrow(
                                    builder.arrow(
                                        builder.app2(core.int_lt, nsx, builder.app1(core.int_nonneg, builder.var("y'"))),
                                        empty,
                                    ),
                                    builder.arrow(
                                        builder.arrow(
                                            builder.app2(
                                                core.int_lt,
                                                builder.app1(core.int_nonneg, builder.var("y'")),
                                                nsx,
                                            ),
                                            empty,
                                        ),
                                        builder.id(nat_type, sx, builder.var("y'")),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                    let sy = builder.app1(core.nat_succ, builder.var("y'"));
                                    let nsx = builder.app1(core.int_nonneg, sx);
                                    let nsy = builder.app1(core.int_nonneg, sy);
                                    builder.lam("hxy", builder.arrow(builder.app2(core.int_lt, nsx, nsy), empty), |builder| {
                                        let sx = builder.app1(core.nat_succ, builder.var("x'"));
                                        let sy = builder.app1(core.nat_succ, builder.var("y'"));
                                        let nsx = builder.app1(core.int_nonneg, sx);
                                        let nsy = builder.app1(core.int_nonneg, sy);
                                        builder.lam(
                                            "hyx",
                                            builder.arrow(builder.app2(core.int_lt, nsy, nsx), empty),
                                            |builder| {
                                                let xp = builder.var("x'");
                                                let yp = builder.var("y'");
                                                let nxp = builder.app1(core.int_nonneg, xp);
                                                let nyp = builder.app1(core.int_nonneg, yp);
                                                let h1 =
                                                    builder.lam("hlt", builder.app2(core.int_lt, nxp, nyp), |builder| {
                                                        builder.apps(
                                                            builder.var("hxy"),
                                                            &[succ_lt(
                                                                builder,
                                                                builder.var("x'"),
                                                                builder.var("y'"),
                                                                builder.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let h2 =
                                                    builder.lam("hlt", builder.app2(core.int_lt, nyp, nxp), |builder| {
                                                        builder.apps(
                                                            builder.var("hyx"),
                                                            &[succ_lt(
                                                                builder,
                                                                builder.var("y'"),
                                                                builder.var("x'"),
                                                                builder.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let eq_p = builder.apps(builder.var("ihx"), &[yp, h1, h2]);
                                                builder.cong(
                                                    nat_type,
                                                    nat_type,
                                                    builder.lam("_w", nat_type, |builder| {
                                                        builder.app1(core.nat_succ, builder.var("_w"))
                                                    }),
                                                    xp,
                                                    yp,
                                                    eq_p,
                                                )
                                            },
                                        )
                                    })
                                })
                            });
                            builder.apps(nrec, &[my, cy0, cys, builder.var("y")])
                        })
                    })
                });
                builder.apps(nrec, &[mx, cx0, cxs, builder.var("x")])
            })
        },
    )?;

    // 8. nat_div_rem : Nat -> Nat -> NatPair  (counter with rollover!)
    #[rustfmt::skip]
    let nat_div_rem = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.nat), builder.arrow(builder.c0(core.nat), builder.c0(nat_pair_ty))),
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b_", nat_type, |builder| {
                    let mn = builder.lam("_", nat_type, |_| nat_pair_type);
                    let cz = builder.app2(np_mk, builder.c0(core.nat_zero), builder.c0(core.nat_zero));
                    let cs = builder.lam("_a'", nat_type, |builder| {
                        builder.lam("ih", nat_pair_type, |builder| {
                            let mnp = builder.lam("_", nat_pair_type, |_| nat_pair_type);
                            let br = builder.lam("q", nat_type, |builder| {
                                builder.lam("r", nat_type, |builder| {
                                    let sr = builder.app1(core.nat_succ, builder.var("r"));
                                    let cm = builder.lam("_", two, |_| nat_pair_type);
                                    builder.case_two(
                                        cm,
                                        builder.app2(np_mk, builder.var("q"), sr),
                                        builder.app2(
                                            np_mk,
                                            builder.app1(core.nat_succ, builder.var("q")),
                                            builder.c0(core.nat_zero),
                                        ),
                                        builder.app2(cmp.nat_eq_bool, sr, builder.var("b_")),
                                    )
                                })
                            });
                            builder.apps(nprec, &[mnp, br, builder.var("ih")])
                        })
                    });
                    builder.apps(nrec, &[mn, cz, cs, builder.var("a")])
                })
            })
        },
    )?;

    // 9. nat_div_rem_spec :
    //    Π(a b : Nat). int_lt int_zero (NonNeg b) ->
    //      let MkNP q r = nat_div_rem a b in (q * b + r = a) × (r < b)
    let div_spec_ty = |builder: &Builder<'_>,
                       left_term: TermHandle,
                       bv: TermHandle,
                       pair: TermHandle| {
        let nat_type = builder.c0(core.nat);
        let int_type = builder.c0(core.int);
        let nat_pair_type = builder.c0(nat_pair_ty);
        let nprec1 = builder.c_level(np_rec, 1);
        builder.apps(
            nprec1,
            &[
                builder.lam("_", nat_pair_type, |builder| builder.type_n(0)),
                builder.lam("q", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        let a2 = builder.shift(left_term, 0, 2);
                        let b2 = builder.shift(bv, 0, 2);
                        let nq = builder.app1(core.int_nonneg, builder.var("q"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        let na = builder.app1(core.int_nonneg, a2);
                        let nb = builder.app1(core.int_nonneg, b2);
                        builder.sigma(
                            "_1",
                            builder.id(
                                int_type,
                                builder.app2(core.int_add, builder.app2(core.int_mul, nq, nb), nr),
                                na,
                            ),
                            |builder| {
                                builder.app2(
                                    core.int_lt,
                                    builder.shift(nr, 0, 1),
                                    builder.shift(nb, 0, 1),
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
    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b_", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b_");
                    builder.arrow(
                        builder.app2(core.int_lt, builder.c0(core.int_zero), builder.app1(core.int_nonneg, bv)),
                        div_spec_ty(builder, left_term, bv, builder.app2(nat_div_rem, left_term, bv)),
                    )
                })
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
                builder.lam("b_", nat_type, |builder| {
                    let bv = builder.var("b_");
                    builder.lam(
                        "hb",
                        builder.app2(core.int_lt, builder.c0(core.int_zero), builder.app1(core.int_nonneg, bv)),
                        |builder| {
                            let mn = builder.lam("a_", nat_type, |builder| {
                                div_spec_ty(
                                    builder,
                                    builder.var("a_"),
                                    builder.var("b_"),
                                    builder.app2(nat_div_rem, builder.var("a_"), builder.var("b_")),
                                )
                            });
                            let cz = {
                                let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                let zero_int = builder.c0(core.int_zero);
                                let e0 = builder.trans(
                                    int_type,
                                    builder.app2(core.int_add, builder.app2(core.int_mul, zero_int, nb), zero_int),
                                    builder.app2(core.int_mul, zero_int, nb),
                                    zero_int,
                                    builder.app1(order_laws.int_add_zero_right, builder.app2(core.int_mul, zero_int, nb)),
                                    builder.app1(mul_laws.int_mul_zero_left, nb),
                                );
                                builder.pair(e0, builder.var("hb"))
                            };
                            let cs = builder.lam("a'", nat_type, |builder| {
                                let ih_ty = div_spec_ty(
                                    builder,
                                    builder.var("a'"),
                                    builder.var("b_"),
                                    builder.app2(nat_div_rem, builder.var("a'"), builder.var("b_")),
                                );
                                builder.lam("ih", ih_ty, |builder| {
                                    // Eliminate `nat_div_rem a' b_` carrying `ih`!
                                    let mnp = builder.lam("p_", nat_pair_type, |builder| {
                                        let p_ = builder.var("p_");
                                        let ap = builder.var("a'");
                                        let bv = builder.var("b_");
                                        let step_p = builder.apps(
                                            nprec,
                                            &[
                                                builder.lam("_", nat_pair_type, |_| nat_pair_type),
                                                builder.lam("q", nat_type, |builder| {
                                                    builder.lam("r", nat_type, |builder| {
                                                        let sr = builder.app1(core.nat_succ, builder.var("r"));
                                                        let cm = builder.lam("_", two, |_| nat_pair_type);
                                                        builder.case_two(
                                                            cm,
                                                            builder.app2(np_mk, builder.var("q"), sr),
                                                            builder.app2(
                                                                np_mk,
                                                                builder.app1(core.nat_succ, builder.var("q")),
                                                                builder.c0(core.nat_zero),
                                                            ),
                                                            builder.app2(
                                                                cmp.nat_eq_bool,
                                                                sr,
                                                                builder.var("b_"),
                                                            ),
                                                        )
                                                    })
                                                }),
                                                p_,
                                            ],
                                        );
                                        builder.arrow(
                                            div_spec_ty(builder, ap, bv, p_),
                                            div_spec_ty(builder, builder.app1(core.nat_succ, ap), bv, step_p),
                                        )
                                    });
                                    let br = builder.lam("q", nat_type, |builder| {
                                        builder.lam("r", nat_type, |builder| {
                                            let ap = builder.var("a'");
                                            let bv = builder.var("b_");
                                            let p_qr = builder.app2(np_mk, builder.var("q"), builder.var("r"));
                                            builder.lam("hqr", div_spec_ty(builder, ap, bv, p_qr), |builder| {
                                                let remainder_term = builder.var("r");
                                                let sr = builder.app1(core.nat_succ, remainder_term);
                                                let bv = builder.var("b_");
                                                let eq_b = builder.app2(cmp.nat_eq_bool, sr, bv);
                                                let mt = builder.lam("fl", two, |builder| {
                                                    let fl = builder.var("fl");
                                                    let sr1 = builder.shift(sr, 0, 1);
                                                    let cm = builder.lam("_", two, |_| nat_pair_type);
                                                    let next_pair = builder.case_two(
                                                        cm,
                                                        builder.app2(np_mk, builder.var("q"), sr1),
                                                        builder.app2(
                                                            np_mk,
                                                            builder.app1(core.nat_succ, builder.var("q")),
                                                            builder.c0(core.nat_zero),
                                                        ),
                                                        fl,
                                                    );
                                                    builder.arrow(
                                                        builder.id(two, builder.shift(eq_b, 0, 1), fl),
                                                        div_spec_ty(
                                                            builder,
                                                            builder.app1(core.nat_succ, builder.var("a'")),
                                                            builder.var("b_"),
                                                            next_pair,
                                                        ),
                                                    )
                                                });
                                                // Branch Zero: sr != b
                                                let br0 = builder.lam(
                                                    "hf",
                                                    builder.id(two, eq_b, builder.two_zero()),
                                                    |builder| {
                                                        let nq = builder.app1(core.int_nonneg, builder.var("q"));
                                                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                                        let nsr = builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("r")),
                                                        );
                                                        let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                                        let nap = builder.app1(core.int_nonneg, builder.var("a'"));
                                                        let nsap = builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("a'")),
                                                        );
                                                        let qb = builder.app2(core.int_mul, nq, nb);
                                                        let h_eq = builder.fst(builder.var("hqr"));
                                                        let h_lt = builder.snd(builder.var("hqr"));
                                                        // qb + NonNeg (Succ r) = int_succ (qb + nr) = int_succ nap = nsap
                                                        let e1 =
                                                            builder.app2(order_laws.int_add_succ_right, qb, nr);
                                                        let e2 = builder.cong(
                                                            int_type,
                                                            int_type,
                                                            builder.lam("_w", int_type, |builder| {
                                                                builder.app1(core.int_succ, builder.var("_w"))
                                                            }),
                                                            builder.app2(core.int_add, qb, nr),
                                                            nap,
                                                            h_eq,
                                                        );
                                                        let eq_new = builder.trans(
                                                            int_type,
                                                            builder.app2(core.int_add, qb, nsr),
                                                            builder.app1(
                                                                core.int_succ,
                                                                builder.app2(core.int_add, qb, nr),
                                                            ),
                                                            nsap,
                                                            e1,
                                                            e2,
                                                        );
                                                        // h_lt : int_le (nr + 1) nb = int_le nsr nb (Refl!)
                                                        let lt_new = builder.apps(
                                                            builder.c0(nat_le_neq_to_lt),
                                                            &[
                                                                builder.app1(core.nat_succ, builder.var("r")),
                                                                builder.var("b_"),
                                                                h_lt,
                                                                builder.var("hf"),
                                                            ],
                                                        );
                                                        builder.pair(eq_new, lt_new)
                                                    },
                                                );
                                                // Branch One: sr == b
                                                let br1 = builder.lam(
                                                    "ht",
                                                    builder.id(two, eq_b, builder.two_one()),
                                                    |builder| {
                                                        let nq = builder.app1(core.int_nonneg, builder.var("q"));
                                                        let nsq = builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("q")),
                                                        );
                                                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                                        let nsr = builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("r")),
                                                        );
                                                        let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                                        let nap = builder.app1(core.int_nonneg, builder.var("a'"));
                                                        let nsap = builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("a'")),
                                                        );
                                                        let zero_int = builder.c0(core.int_zero);
                                                        let qb = builder.app2(core.int_mul, nq, nb);
                                                        let sr_eq_b = builder.apps(
                                                            builder.c0(cmp.nat_eq_bool_true_to_eq),
                                                            &[
                                                                builder.app1(core.nat_succ, builder.var("r")),
                                                                builder.var("b_"),
                                                                builder.var("ht"),
                                                            ],
                                                        );
                                                        let nsr_eq_nb = builder.cong(
                                                            nat_type,
                                                            int_type,
                                                            builder.lam("_w", nat_type, |builder| {
                                                                builder.app1(core.int_nonneg, builder.var("_w"))
                                                            }),
                                                            builder.app1(core.nat_succ, builder.var("r")),
                                                            builder.var("b_"),
                                                            sr_eq_b,
                                                        );
                                                        let e1 = builder.app1(
                                                            order_laws.int_add_zero_right,
                                                            builder.app2(core.int_mul, nsq, nb),
                                                        );
                                                        let e2 =
                                                            builder.app2(mul_laws.int_mul_succ_left, nq, nb);
                                                        let e3 = builder.cong(
                                                            int_type,
                                                            int_type,
                                                            builder.lam("_w", int_type, |builder| {
                                                                builder.app2(
                                                                    core.int_add,
                                                                    builder.shift(qb, 0, 1),
                                                                    builder.var("_w"),
                                                                )
                                                            }),
                                                            nb,
                                                            nsr,
                                                            builder.sym(int_type, nsr, nb, nsr_eq_nb),
                                                        );
                                                        let e4 =
                                                            builder.app2(order_laws.int_add_succ_right, qb, nr);
                                                        let e5 = builder.cong(
                                                            int_type,
                                                            int_type,
                                                            builder.lam("_w", int_type, |builder| {
                                                                builder.app1(core.int_succ, builder.var("_w"))
                                                            }),
                                                            builder.app2(core.int_add, qb, nr),
                                                            nap,
                                                            builder.fst(builder.var("hqr")),
                                                        );
                                                        let eq_new = builder.trans_chain(
                                                            int_type,
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_mul, nsq, nb),
                                                                zero_int,
                                                            ),
                                                            &[
                                                                (builder.app2(core.int_mul, nsq, nb), e1),
                                                                (builder.app2(core.int_add, qb, nb), e2),
                                                                (builder.app2(core.int_add, qb, nsr), e3),
                                                                (
                                                                    builder.app1(
                                                                        core.int_succ,
                                                                        builder.app2(core.int_add, qb, nr),
                                                                    ),
                                                                    e4,
                                                                ),
                                                                (nsap, e5),
                                                            ],
                                                        );
                                                        builder.pair(eq_new, builder.var("hb"))
                                                    },
                                                );
                                                builder.apps(
                                                    builder.case_two(mt, br0, br1, eq_b),
                                                    &[builder.refl(two, eq_b)],
                                                )
                                            })
                                        })
                                    });
                                    builder.apps(
                                        nprec,
                                        &[
                                            mnp,
                                            br,
                                            builder.app2(nat_div_rem, builder.var("a'"), builder.var("b_")),
                                            builder.var("ih"),
                                        ],
                                    )
                                })
                            });
                            builder.apps(nrec, &[mn, cz, cs, builder.var("a")])
                        },
                    )
                })
            })
        },
    )?;

    // 10. div_no_lt :
    //     Π(b q1 r1 q2 r2 : Nat). q1*b + r1 = q2*b + r2 -> r1 < b -> q1 < q2 -> Empty
    #[rustfmt::skip]
    let div_no_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let empty = builder.empty();
            builder.pi("b_", nat_type, |builder| {
                builder.pi("q1", nat_type, |builder| {
                    builder.pi("r1", nat_type, |builder| {
                        builder.pi("q2", nat_type, |builder| {
                            builder.pi("r2", nat_type, |builder| {
                                let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                let nq1 = builder.app1(core.int_nonneg, builder.var("q1"));
                                let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                let nq2 = builder.app1(core.int_nonneg, builder.var("q2"));
                                let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                                builder.arrow(
                                    builder.id(
                                        int_type,
                                        builder.app2(core.int_add, builder.app2(core.int_mul, nq1, nb), nr1),
                                        builder.app2(core.int_add, builder.app2(core.int_mul, nq2, nb), nr2),
                                    ),
                                    builder.arrow(
                                        builder.app2(core.int_lt, nr1, nb),
                                        builder.arrow(builder.app2(core.int_lt, nq1, nq2), empty),
                                    ),
                                )
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("b_", nat_type, |builder| {
                builder.lam("q1", nat_type, |builder| {
                    builder.lam("r1", nat_type, |builder| {
                        builder.lam("q2", nat_type, |builder| {
                            builder.lam("r2", nat_type, |builder| {
                                let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                let nq1 = builder.app1(core.int_nonneg, builder.var("q1"));
                                let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                let nq2 = builder.app1(core.int_nonneg, builder.var("q2"));
                                let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                                builder.lam(
                                    "heq",
                                    builder.id(
                                        int_type,
                                        builder.app2(core.int_add, builder.app2(core.int_mul, nq1, nb), nr1),
                                        builder.app2(core.int_add, builder.app2(core.int_mul, nq2, nb), nr2),
                                    ),
                                    |builder| {
                                        let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                        let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                        builder.lam("hr1", builder.app2(core.int_lt, nr1, nb), |builder| {
                                            let nq1 = builder.app1(core.int_nonneg, builder.var("q1"));
                                            let nq2 = builder.app1(core.int_nonneg, builder.var("q2"));
                                            builder.lam("hqq", builder.app2(core.int_lt, nq1, nq2), |builder| {
                                                let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                                let nq1 = builder.app1(core.int_nonneg, builder.var("q1"));
                                                let nr1 = builder.app1(core.int_nonneg, builder.var("r1"));
                                                let nq2 = builder.app1(core.int_nonneg, builder.var("q2"));
                                                let nr2 = builder.app1(core.int_nonneg, builder.var("r2"));
                                                let one = builder.c0(core.int_one);
                                                let q1b = builder.app2(core.int_mul, nq1, nb);
                                                let q2b = builder.app2(core.int_mul, nq2, nb);
                                                let lhs = builder.app2(core.int_add, q1b, nr1);
                                                let rhs = builder.app2(core.int_add, q2b, nr2);
                                                // 1. q1*b + r1 < q1*b + b  (since (q1*b + r1) + 1 = q1*b + (r1 + 1) <= q1*b + b)
                                                let p1_le = builder.apps(
                                                    builder.c0(order_laws.int_add_monotone_both),
                                                    &[
                                                        q1b,
                                                        q1b,
                                                        builder.app2(core.int_add, nr1, one),
                                                        nb,
                                                        builder.app1(order_laws.int_le_refl, q1b),
                                                        builder.var("hr1"),
                                                    ],
                                                );
                                                let p1 = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_left),
                                                    &[
                                                        builder.app2(
                                                            core.int_add,
                                                            q1b,
                                                            builder.app2(core.int_add, nr1, one),
                                                        ),
                                                        builder.app2(core.int_add, lhs, one),
                                                        builder.app2(core.int_add, q1b, nb),
                                                        builder.sym(
                                                            int_type,
                                                            builder.app2(core.int_add, lhs, one),
                                                            builder.app2(
                                                                core.int_add,
                                                                q1b,
                                                                builder.app2(core.int_add, nr1, one),
                                                            ),
                                                            builder.apps(
                                                                builder.c0(order_laws.int_add_assoc),
                                                                &[q1b, nr1, one],
                                                            ),
                                                        ),
                                                        p1_le,
                                                    ],
                                                );
                                                // 2. q1*b + b = (q1 + 1) * b
                                                let eq_succ = builder.sym(
                                                    int_type,
                                                    builder.app2(core.int_mul, builder.app1(core.int_succ, nq1), nb),
                                                    builder.app2(core.int_add, q1b, nb),
                                                    builder.app2(mul_laws.int_mul_succ_left, nq1, nb),
                                                );
                                                let p1b = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        builder.app2(core.int_add, q1b, nb),
                                                        builder.app2(
                                                            core.int_mul,
                                                            builder.app2(core.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        eq_succ,
                                                        p1,
                                                    ],
                                                );
                                                // 3. (q1 + 1) * b <= q2 * b
                                                let p2 = builder.apps(
                                                    builder.c0(mul_laws.int_mul_le_mono_right),
                                                    &[
                                                        builder.app2(core.int_add, nq1, one),
                                                        nq2,
                                                        nb,
                                                        builder.app1(nat_nonneg, builder.var("b_")),
                                                        builder.var("hqq"),
                                                    ],
                                                );
                                                // 4. q2 * b <= q2 * b + r2 = lhs
                                                let p3_raw = builder.apps(
                                                    builder.c0(order_laws.int_add_monotone_both),
                                                    &[
                                                        q2b,
                                                        q2b,
                                                        builder.c0(core.int_zero),
                                                        nr2,
                                                        builder.app1(order_laws.int_le_refl, q2b),
                                                        builder.app1(nat_nonneg, builder.var("r2")),
                                                    ],
                                                );
                                                let p3 = builder.apps(
                                                    builder.c0(order_laws.int_le_subst_left),
                                                    &[
                                                        builder.app2(core.int_add, q2b, builder.c0(core.int_zero)),
                                                        q2b,
                                                        rhs,
                                                        builder.app1(order_laws.int_add_zero_right, q2b),
                                                        p3_raw,
                                                    ],
                                                );
                                                let p23 = builder.apps(
                                                    builder.c0(order_laws.int_le_trans),
                                                    &[
                                                        builder.app2(
                                                            core.int_mul,
                                                            builder.app2(core.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        q2b,
                                                        rhs,
                                                        p2,
                                                        p3,
                                                    ],
                                                );
                                                let lt_rhs = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        builder.app2(
                                                            core.int_mul,
                                                            builder.app2(core.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        rhs,
                                                        p1b,
                                                        p23,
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
                                        })
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 11. nat_div_rem_unique :
    //     Π(a b q r : Nat). q*b + r = a -> r < b -> Id NatPair (nat_div_rem a b) (MkNP q r)
    #[rustfmt::skip]
    let nat_div_rem_unique = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            builder.pi("a", nat_type, |builder| {
                builder.pi("b_", nat_type, |builder| {
                    builder.pi("q", nat_type, |builder| {
                        builder.pi("r", nat_type, |builder| {
                            let na = builder.app1(core.int_nonneg, builder.var("a"));
                            let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                            let nq = builder.app1(core.int_nonneg, builder.var("q"));
                            let nr = builder.app1(core.int_nonneg, builder.var("r"));
                            builder.arrow(
                                builder.id(int_type, builder.app2(core.int_add, builder.app2(core.int_mul, nq, nb), nr), na),
                                builder.arrow(
                                    builder.app2(core.int_lt, nr, nb),
                                    builder.id(
                                        nat_pair_type,
                                        builder.app2(nat_div_rem, builder.var("a"), builder.var("b_")),
                                        builder.app2(np_mk, builder.var("q"), builder.var("r")),
                                    ),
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
            let nat_pair_type = builder.c0(nat_pair_ty);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("b_", nat_type, |builder| {
                    builder.lam("q", nat_type, |builder| {
                        builder.lam("r", nat_type, |builder| {
                            let na = builder.app1(core.int_nonneg, builder.var("a"));
                            let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                            let nq = builder.app1(core.int_nonneg, builder.var("q"));
                            let nr = builder.app1(core.int_nonneg, builder.var("r"));
                            builder.lam(
                                "heq",
                                builder.id(int_type, builder.app2(core.int_add, builder.app2(core.int_mul, nq, nb), nr), na),
                                |builder| {
                                    let nb = builder.app1(core.int_nonneg, builder.var("b_"));
                                    let nr = builder.app1(core.int_nonneg, builder.var("r"));
                                    builder.lam("hr", builder.app2(core.int_lt, nr, nb), |builder| {
                                        // 0 <= r < b => 0 < b
                                        let hb = builder.apps(
                                            builder.c0(order_laws.int_le_lt_trans),
                                            &[
                                                builder.c0(core.int_zero),
                                                builder.app1(core.int_nonneg, builder.var("r")),
                                                builder.app1(core.int_nonneg, builder.var("b_")),
                                                builder.app1(nat_nonneg, builder.var("r")),
                                                builder.var("hr"),
                                            ],
                                        );
                                        let spec = builder.apps(
                                            builder.c0(nat_div_rem_spec),
                                            &[builder.var("a"), builder.var("b_"), hb],
                                        );
                                        let mnp = builder.lam("p_", nat_pair_type, |builder| {
                                            builder.arrow(
                                                div_spec_ty(
                                                    builder,
                                                    builder.var("a"),
                                                    builder.var("b_"),
                                                    builder.var("p_"),
                                                ),
                                                builder.id(
                                                    nat_pair_type,
                                                    builder.var("p_"),
                                                    builder.app2(np_mk, builder.var("q"), builder.var("r")),
                                                ),
                                            )
                                        });
                                        let br = builder.lam("q0", nat_type, |builder| {
                                            builder.lam("r0", nat_type, |builder| {
                                                let p0 = builder.app2(np_mk, builder.var("q0"), builder.var("r0"));
                                                builder.lam(
                                                    "h0",
                                                    div_spec_ty(builder, builder.var("a"), builder.var("b_"), p0),
                                                    |builder| {
                                                        let q0 = builder.var("q0");
                                                        let r0 = builder.var("r0");
                                                        let quotient_term = builder.var("q");
                                                        let remainder_term = builder.var("r");
                                                        let bv = builder.var("b_");
                                                        let na = builder.app1(core.int_nonneg, builder.var("a"));
                                                        let nb = builder.app1(core.int_nonneg, bv);
                                                        let nq0 = builder.app1(core.int_nonneg, q0);
                                                        let nr0 = builder.app1(core.int_nonneg, r0);
                                                        let nq = builder.app1(core.int_nonneg, quotient_term);
                                                        let nr = builder.app1(core.int_nonneg, remainder_term);
                                                        let sum0 = builder.app2(
                                                            core.int_add,
                                                            builder.app2(core.int_mul, nq0, nb),
                                                            nr0,
                                                        );
                                                        let sum1 = builder.app2(
                                                            core.int_add,
                                                            builder.app2(core.int_mul, nq, nb),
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
                                                        let eq_q = builder.apps(
                                                            builder.c0(nat_eq_from_not_lt),
                                                            &[
                                                                q0,
                                                                quotient_term,
                                                                builder.apps(
                                                                    builder.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        q0,
                                                                        r0,
                                                                        quotient_term,
                                                                        remainder_term,
                                                                        eq_01,
                                                                        builder.snd(builder.var("h0")),
                                                                    ],
                                                                ),
                                                                builder.apps(
                                                                    builder.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        quotient_term,
                                                                        remainder_term,
                                                                        q0,
                                                                        r0,
                                                                        eq_10,
                                                                        builder.var("hr"),
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let qb_eq = builder.cong(
                                                            nat_type,
                                                            int_type,
                                                            builder.lam("_w", nat_type, |builder| {
                                                                builder.app2(
                                                                    core.int_mul,
                                                                    builder.app1(
                                                                        core.int_nonneg,
                                                                        builder.var("_w"),
                                                                    ),
                                                                    builder.app1(
                                                                        core.int_nonneg,
                                                                        builder.var("b_"),
                                                                    ),
                                                                )
                                                            }),
                                                            q0,
                                                            quotient_term,
                                                            eq_q,
                                                        );
                                                        let sum_q_r0 = builder.app2(
                                                            core.int_add,
                                                            builder.app2(core.int_mul, nq, nb),
                                                            nr0,
                                                        );
                                                        let eq_add = builder.trans(
                                                            int_type,
                                                            sum_q_r0,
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
                                                                builder.app2(core.int_mul, nq, nb),
                                                                builder.app2(core.int_mul, nq0, nb),
                                                                builder.sym(
                                                                    int_type,
                                                                    builder.app2(core.int_mul, nq0, nb),
                                                                    builder.app2(core.int_mul, nq, nb),
                                                                    qb_eq,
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
                                                                        builder.app2(core.int_mul, nq, nb),
                                                                        nr0,
                                                                        nr,
                                                                        eq_add,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let s1 = builder.cong(
                                                            nat_type,
                                                            nat_pair_type,
                                                            builder.lam("_w", nat_type, |builder| {
                                                                builder.app2(
                                                                    np_mk,
                                                                    builder.var("_w"),
                                                                    builder.var("r0"),
                                                                )
                                                            }),
                                                            q0,
                                                            quotient_term,
                                                            eq_q,
                                                        );
                                                        let s2 = builder.cong(
                                                            nat_type,
                                                            nat_pair_type,
                                                            builder.lam("_w", nat_type, |builder| {
                                                                builder.app2(
                                                                    np_mk,
                                                                    builder.var("q"),
                                                                    builder.var("_w"),
                                                                )
                                                            }),
                                                            r0,
                                                            remainder_term,
                                                            eq_r,
                                                        );
                                                        builder.trans(
                                                            nat_pair_type,
                                                            builder.app2(np_mk, q0, r0),
                                                            builder.app2(np_mk, quotient_term, r0),
                                                            builder.app2(np_mk, quotient_term, remainder_term),
                                                            s1,
                                                            s2,
                                                        )
                                                    },
                                                )
                                            })
                                        });
                                        builder.apps(
                                            nprec,
                                            &[
                                                mnp,
                                                br,
                                                builder.app2(nat_div_rem, builder.var("a"), builder.var("b_")),
                                                spec,
                                            ],
                                        )
                                    })
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    Some(NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        int_nonneg_inj,
        int_add_cancel_left,
        nat_nonneg,
        nat_le_neq_to_lt,
        nat_eq_from_not_lt,
        nat_div_rem,
        nat_div_rem_unique,
    })
}
