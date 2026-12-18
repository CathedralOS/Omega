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
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    ba: IntegerBinaryAddLaws,
    ops: BinaryOps,
) -> Option<NatDivOps> {
    let nat_t = arena.insert(Term::Constant {
        declaration: c.nat,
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
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    b.arrow(
                        b.id(
                            i,
                            b.app1(c.int_nonneg, b.var("a")),
                            b.app1(c.int_nonneg, b.var("b_")),
                        ),
                        b.id(n, b.var("a"), b.var("b_")),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let irec = b.c_level(c.int_rec, 0);
            let proj = b.lam("z", i, |b| {
                b.apps(
                    irec,
                    &[
                        b.lam("_", i, |_| n),
                        b.lam("k", n, |b| b.var("k")),
                        b.lam("_", n, |b| b.c0(c.nat_zero)),
                        b.var("z"),
                    ],
                )
            });
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let hty = b.id(
                        i,
                        b.app1(c.int_nonneg, b.var("a")),
                        b.app1(c.int_nonneg, b.var("b_")),
                    );
                    b.lam("h", hty, |b| {
                        b.cong(
                            i,
                            n,
                            proj,
                            b.app1(c.int_nonneg, b.var("a")),
                            b.app1(c.int_nonneg, b.var("b_")),
                            b.var("h"),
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
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("b_", i, |b| {
                        b.arrow(
                            b.id(
                                i,
                                b.app2(c.int_add, b.var("k"), b.var("a")),
                                b.app2(c.int_add, b.var("k"), b.var("b_")),
                            ),
                            b.id(i, b.var("a"), b.var("b_")),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("b_", i, |b| {
                        let hty = b.id(
                            i,
                            b.app2(c.int_add, b.var("k"), b.var("a")),
                            b.app2(c.int_add, b.var("k"), b.var("b_")),
                        );
                        b.lam("h", hty, |b| {
                            let k = b.var("k");
                            let a = b.var("a");
                            let bv = b.var("b_");
                            let ka = b.app2(c.int_add, k, a);
                            let kb = b.app2(c.int_add, k, bv);
                            let ak = b.app2(c.int_add, a, k);
                            let bk = b.app2(c.int_add, bv, k);
                            let sub_k =
                                b.lam("_w", i, |b| b.app2(c.int_sub, b.var("_w"), b.var("k")));
                            let e_ka = b.trans(
                                i,
                                b.app2(c.int_sub, ka, k),
                                b.app2(c.int_sub, ak, k),
                                a,
                                b.cong(i, i, sub_k, ka, ak, b.app2(o.int_add_comm, k, a)),
                                b.app2(ba.int_sub_add_cancel_right, a, k),
                            );
                            let e_kb = b.trans(
                                i,
                                b.app2(c.int_sub, kb, k),
                                b.app2(c.int_sub, bk, k),
                                bv,
                                b.cong(i, i, sub_k, kb, bk, b.app2(o.int_add_comm, k, bv)),
                                b.app2(ba.int_sub_add_cancel_right, bv, k),
                            );
                            let e1 = b.sym(i, b.app2(c.int_sub, ka, k), a, e_ka);
                            let e2 = b.cong(i, i, sub_k, ka, kb, b.var("h"));
                            b.trans_chain(
                                i,
                                a,
                                &[
                                    (b.app2(c.int_sub, ka, k), e1),
                                    (b.app2(c.int_sub, kb, k), e2),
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
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                b.app2(c.int_le, b.c0(c.int_zero), b.app1(c.int_nonneg, b.var("k")))
            })
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("k", n, |b| {
                let k = b.var("k");
                let nk = b.app1(c.int_nonneg, k);
                b.pair(k, b.app1(o.int_add_zero_left, nk))
            })
        },
    )?;

    // 6. Helper: nat_le_neq_to_lt :
    //    Π(a b : Nat). int_le (NonNeg a) (NonNeg b) -> Id Two (nat_eq_bool a b) Zero -> int_lt (NonNeg a) (NonNeg b)
    let nat_le_neq_to_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        b.arrow(
                            b.id(two, b.app2(cmp.nat_eq_bool, a, bv), b.two_zero()),
                            b.app2(c.int_lt, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.lam(
                        "hle",
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        |b| {
                            let a = b.var("a");
                            let bv = b.var("b_");
                            b.lam(
                                "hne",
                                b.id(two, b.app2(cmp.nat_eq_bool, a, bv), b.two_zero()),
                                |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let hle = b.var("hle");
                                    let k = b.fst(hle);
                                    let ek = b.snd(hle);
                                    let mk = b.lam("k_", n, |b| {
                                        let na = b.app1(c.int_nonneg, b.var("a"));
                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                        let nk = b.app1(c.int_nonneg, b.var("k_"));
                                        b.arrow(
                                            b.id(i, b.app2(c.int_add, na, nk), nb),
                                            b.app2(c.int_lt, na, nb),
                                        )
                                    });
                                    let cz = b.lam(
                                        "eq0",
                                        b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_nonneg, a),
                                                b.c0(c.int_zero),
                                            ),
                                            b.app1(c.int_nonneg, bv),
                                        ),
                                        |b| {
                                            let a = b.var("a");
                                            let bv = b.var("b_");
                                            let na = b.app1(c.int_nonneg, a);
                                            let nb = b.app1(c.int_nonneg, bv);
                                            let eq_ab = b.apps(
                                                b.c0(int_nonneg_inj),
                                                &[
                                                    a,
                                                    bv,
                                                    b.trans(
                                                        i,
                                                        na,
                                                        b.app2(c.int_add, na, b.c0(c.int_zero)),
                                                        nb,
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_add, na, b.c0(c.int_zero)),
                                                            na,
                                                            b.app1(o.int_add_zero_right, na),
                                                        ),
                                                        b.var("eq0"),
                                                    ),
                                                ],
                                            );
                                            let eq_bool = b.trans(
                                                two,
                                                b.two_one(),
                                                b.app2(cmp.nat_eq_bool, a, a),
                                                b.two_zero(),
                                                b.sym(
                                                    two,
                                                    b.app2(cmp.nat_eq_bool, a, a),
                                                    b.two_one(),
                                                    b.app1(cmp.nat_eq_bool_refl, a),
                                                ),
                                                b.trans(
                                                    two,
                                                    b.app2(cmp.nat_eq_bool, a, a),
                                                    b.app2(cmp.nat_eq_bool, a, bv),
                                                    b.two_zero(),
                                                    b.cong(
                                                        n,
                                                        two,
                                                        b.lam("_w", n, |b| {
                                                            b.app2(
                                                                cmp.nat_eq_bool,
                                                                b.var("a"),
                                                                b.var("_w"),
                                                            )
                                                        }),
                                                        a,
                                                        bv,
                                                        eq_ab,
                                                    ),
                                                    b.var("hne"),
                                                ),
                                            );
                                            // One = Zero -> goal
                                            let goal = b.app2(c.int_lt, na, nb);
                                            let mot = b.lam("_tw", two, |b| {
                                                let tw = b.var("_tw");
                                                b.lam("_tp", b.id(two, b.two_one(), tw), |b| {
                                                    let goal2 = b.shift(goal, 0, 2);
                                                    let dm = b.lam("_b", two, |b| b.type_n(0));
                                                    b.case_two(
                                                        dm,
                                                        goal2,
                                                        b.id(two, b.two_one(), b.two_one()),
                                                        b.var("_tw"),
                                                    )
                                                })
                                            });
                                            b.id_elim(
                                                mot,
                                                b.refl(two, b.two_one()),
                                                b.two_zero(),
                                                eq_bool,
                                            )
                                        },
                                    );
                                    let cs = b.lam("k'", n, |b| {
                                        let ih_ty = b.arrow(
                                            b.id(
                                                i,
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(c.int_nonneg, b.var("a")),
                                                    b.app1(c.int_nonneg, b.var("k'")),
                                                ),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                            ),
                                            b.app2(
                                                c.int_lt,
                                                b.app1(c.int_nonneg, b.var("a")),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                            ),
                                        );
                                        b.lam("_ih", ih_ty, |b| {
                                            let na = b.app1(c.int_nonneg, b.var("a"));
                                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                                            let sk = b.app1(c.nat_succ, b.var("k'"));
                                            b.lam(
                                                "eqs",
                                                b.id(
                                                    i,
                                                    b.app2(c.int_add, na, b.app1(c.int_nonneg, sk)),
                                                    nb,
                                                ),
                                                |b| {
                                                    let na = b.app1(c.int_nonneg, b.var("a"));
                                                    let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                    let kp = b.var("k'");
                                                    let nkp = b.app1(c.int_nonneg, kp);
                                                    let one = b.c0(c.int_one);
                                                    let one_n =
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero));
                                                    let nsk = b
                                                        .app1(c.int_nonneg, b.app1(c.nat_succ, kp));
                                                    let a1 = b.app2(c.int_add, na, one);
                                                    let a1_k = b.app2(c.int_add, a1, nkp);
                                                    let a_1k = b.app2(
                                                        c.int_add,
                                                        na,
                                                        b.app2(c.int_add, one, nkp),
                                                    );
                                                    let a_sk = b.app2(c.int_add, na, nsk);
                                                    let e1 = b.apps(
                                                        b.c0(o.int_add_assoc),
                                                        &[na, one, nkp],
                                                    );
                                                    let e2 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_nonneg, b.var("a")),
                                                                b.var("_w"),
                                                            )
                                                        }),
                                                        b.app2(c.int_add, one, nkp),
                                                        nsk,
                                                        b.app2(o.int_add_nonneg_add, one_n, kp),
                                                    );
                                                    let eq = b.trans_chain(
                                                        i,
                                                        a1_k,
                                                        &[
                                                            (a_1k, e1),
                                                            (a_sk, e2),
                                                            (nb, b.var("eqs")),
                                                        ],
                                                    );
                                                    b.ascribe(
                                                        b.app2(c.int_lt, na, nb),
                                                        b.pair(kp, eq),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    b.apps(nrec, &[mk, cz, cs, k, ek])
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
    let nat_eq_from_not_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let empty = b.empty();
            b.pi("x", n, |b| {
                b.pi("y", n, |b| {
                    let nx = b.app1(c.int_nonneg, b.var("x"));
                    let ny = b.app1(c.int_nonneg, b.var("y"));
                    b.arrow(
                        b.arrow(b.app2(c.int_lt, nx, ny), empty),
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, ny, nx), empty),
                            b.id(n, b.var("x"), b.var("y")),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            let nrec = b.c_level(c.nat_rec, 0);
            // Helper: 0 < NonNeg (Succ k)
            let zero_lt_succ = |b: &Builder<'_>, k: TermHandle| {
                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let one = b.c0(c.int_one);
                let nk = b.app1(c.int_nonneg, k);
                let nsk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
                let z1 = b.app2(c.int_add, b.c0(c.int_zero), one);
                // int_add (0 + 1) (NonNeg k) = NonNeg (Succ k)
                let e1 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        b.app2(c.int_add, b.var("_w"), b.shift(nk, 0, 1))
                    }),
                    z1,
                    one,
                    b.app1(o.int_add_zero_left, one),
                );
                let e2 = b.app2(o.int_add_nonneg_add, one_n, k);
                b.ascribe(
                    b.app2(c.int_lt, b.c0(c.int_zero), nsk),
                    b.pair(
                        k,
                        b.trans(
                            i,
                            b.app2(c.int_add, z1, nk),
                            b.app2(c.int_add, one, nk),
                            nsk,
                            e1,
                            e2,
                        ),
                    ),
                )
            };
            // Helper: NonNeg a < NonNeg b -> NonNeg (Succ a) < NonNeg (Succ b)
            let succ_lt = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, hlt: TermHandle| {
                let na = b.app1(c.int_nonneg, a);
                let nb = b.app1(c.int_nonneg, bv);
                let nsa = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                let nsb = b.app1(c.int_nonneg, b.app1(c.nat_succ, bv));
                let one = b.c0(c.int_one);
                // a + 1 <= b => (a + 1) + 1 <= b + 1, and NonNeg (Succ x) = int_add (NonNeg x) 1!
                let le1 = b.apps(
                    b.c0(o.int_add_monotone_both),
                    &[
                        b.app2(c.int_add, na, one),
                        nb,
                        one,
                        one,
                        hlt,
                        b.app1(o.int_le_refl, one),
                    ],
                );
                // @Cleanup: `e_a`, `nsa`, and `nsb` are dead because
                // `int_add (NonNeg a) (NonNeg (Succ 0))` reduces to `NonNeg (Succ a)` by `Refl`.
                let e_a = b.sym(
                    i,
                    b.app2(c.int_add, na, one),
                    nsa,
                    b.app1(o.int_add_zero_right, nsa),
                );
                let _ = e_a;
                let _ = (nsa, nsb);
                le1
            };
            b.lam("x", n, |b| {
                let mx = b.lam("x_", n, |b| {
                    b.pi("y", n, |b| {
                        let nx = b.app1(c.int_nonneg, b.var("x_"));
                        let ny = b.app1(c.int_nonneg, b.var("y"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nx, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nx), empty),
                                b.id(n, b.var("x_"), b.var("y")),
                            ),
                        )
                    })
                });
                let cx0 = b.lam("y", n, |b| {
                    let my = b.lam("y_", n, |b| {
                        let nz = b.c0(c.int_zero);
                        let ny = b.app1(c.int_nonneg, b.var("y_"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nz, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nz), empty),
                                b.id(n, b.c0(c.nat_zero), b.var("y_")),
                            ),
                        )
                    });
                    let cy0 = b.lam(
                        "_1",
                        b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)), empty),
                        |b| {
                            b.lam(
                                "_2",
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                    empty,
                                ),
                                |b| b.refl(n, b.c0(c.nat_zero)),
                            )
                        },
                    );
                    let cys = b.lam("y'", n, |b| {
                        let ih_ty = {
                            let nz = b.c0(c.int_zero);
                            let ny = b.app1(c.int_nonneg, b.var("y'"));
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, nz, ny), empty),
                                b.arrow(
                                    b.arrow(b.app2(c.int_lt, ny, nz), empty),
                                    b.id(n, b.c0(c.nat_zero), b.var("y'")),
                                ),
                            )
                        };
                        b.lam("_ihy", ih_ty, |b| {
                            let sy = b.app1(c.nat_succ, b.var("y'"));
                            let nsy = b.app1(c.int_nonneg, sy);
                            b.lam(
                                "hxy",
                                b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), nsy), empty),
                                |b| {
                                    let sy = b.app1(c.nat_succ, b.var("y'"));
                                    let nsy = b.app1(c.int_nonneg, sy);
                                    b.lam(
                                        "_hyx",
                                        b.arrow(b.app2(c.int_lt, nsy, b.c0(c.int_zero)), empty),
                                        |b| {
                                            let absurd = b.apps(
                                                b.var("hxy"),
                                                &[zero_lt_succ(b, b.var("y'"))],
                                            );
                                            b.empty_elim(
                                                b.id(
                                                    n,
                                                    b.c0(c.nat_zero),
                                                    b.app1(c.nat_succ, b.var("y'")),
                                                ),
                                                absurd,
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    });
                    b.apps(nrec, &[my, cy0, cys, b.var("y")])
                });
                let cxs = b.lam("x'", n, |b| {
                    let ih_ty = b.pi("y", n, |b| {
                        let nx = b.app1(c.int_nonneg, b.var("x'"));
                        let ny = b.app1(c.int_nonneg, b.var("y"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nx, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nx), empty),
                                b.id(n, b.var("x'"), b.var("y")),
                            ),
                        )
                    });
                    b.lam("ihx", ih_ty, |b| {
                        b.lam("y", n, |b| {
                            let my = b.lam("y_", n, |b| {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                let ny = b.app1(c.int_nonneg, b.var("y_"));
                                b.arrow(
                                    b.arrow(b.app2(c.int_lt, nsx, ny), empty),
                                    b.arrow(
                                        b.arrow(b.app2(c.int_lt, ny, nsx), empty),
                                        b.id(n, sx, b.var("y_")),
                                    ),
                                )
                            });
                            let cy0 = {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                b.lam(
                                    "_hxy",
                                    b.arrow(b.app2(c.int_lt, nsx, b.c0(c.int_zero)), empty),
                                    |b| {
                                        let sx = b.app1(c.nat_succ, b.var("x'"));
                                        let nsx = b.app1(c.int_nonneg, sx);
                                        b.lam(
                                            "hyx",
                                            b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), nsx), empty),
                                            |b| {
                                                let absurd = b.apps(
                                                    b.var("hyx"),
                                                    &[zero_lt_succ(b, b.var("x'"))],
                                                );
                                                b.empty_elim(
                                                    b.id(
                                                        n,
                                                        b.app1(c.nat_succ, b.var("x'")),
                                                        b.c0(c.nat_zero),
                                                    ),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            };
                            let cys = b.lam("y'", n, |b| {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                let ih_y = b.arrow(
                                    b.arrow(
                                        b.app2(c.int_lt, nsx, b.app1(c.int_nonneg, b.var("y'"))),
                                        empty,
                                    ),
                                    b.arrow(
                                        b.arrow(
                                            b.app2(
                                                c.int_lt,
                                                b.app1(c.int_nonneg, b.var("y'")),
                                                nsx,
                                            ),
                                            empty,
                                        ),
                                        b.id(n, sx, b.var("y'")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let sx = b.app1(c.nat_succ, b.var("x'"));
                                    let sy = b.app1(c.nat_succ, b.var("y'"));
                                    let nsx = b.app1(c.int_nonneg, sx);
                                    let nsy = b.app1(c.int_nonneg, sy);
                                    b.lam("hxy", b.arrow(b.app2(c.int_lt, nsx, nsy), empty), |b| {
                                        let sx = b.app1(c.nat_succ, b.var("x'"));
                                        let sy = b.app1(c.nat_succ, b.var("y'"));
                                        let nsx = b.app1(c.int_nonneg, sx);
                                        let nsy = b.app1(c.int_nonneg, sy);
                                        b.lam(
                                            "hyx",
                                            b.arrow(b.app2(c.int_lt, nsy, nsx), empty),
                                            |b| {
                                                let xp = b.var("x'");
                                                let yp = b.var("y'");
                                                let nxp = b.app1(c.int_nonneg, xp);
                                                let nyp = b.app1(c.int_nonneg, yp);
                                                let h1 =
                                                    b.lam("hlt", b.app2(c.int_lt, nxp, nyp), |b| {
                                                        b.apps(
                                                            b.var("hxy"),
                                                            &[succ_lt(
                                                                b,
                                                                b.var("x'"),
                                                                b.var("y'"),
                                                                b.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let h2 =
                                                    b.lam("hlt", b.app2(c.int_lt, nyp, nxp), |b| {
                                                        b.apps(
                                                            b.var("hyx"),
                                                            &[succ_lt(
                                                                b,
                                                                b.var("y'"),
                                                                b.var("x'"),
                                                                b.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let eq_p = b.apps(b.var("ihx"), &[yp, h1, h2]);
                                                b.cong(
                                                    n,
                                                    n,
                                                    b.lam("_w", n, |b| {
                                                        b.app1(c.nat_succ, b.var("_w"))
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
                            b.apps(nrec, &[my, cy0, cys, b.var("y")])
                        })
                    })
                });
                b.apps(nrec, &[mx, cx0, cxs, b.var("x")])
            })
        },
    )?;

    // 8. nat_div_rem : Nat -> Nat -> NatPair  (counter with rollover!)
    let nat_div_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.arrow(b.c0(c.nat), b.c0(nat_pair_ty))),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let mn = b.lam("_", n, |_| np);
                    let cz = b.app2(np_mk, b.c0(c.nat_zero), b.c0(c.nat_zero));
                    let cs = b.lam("_a'", n, |b| {
                        b.lam("ih", np, |b| {
                            let mnp = b.lam("_", np, |_| np);
                            let br = b.lam("q", n, |b| {
                                b.lam("r", n, |b| {
                                    let sr = b.app1(c.nat_succ, b.var("r"));
                                    let cm = b.lam("_", two, |_| np);
                                    b.case_two(
                                        cm,
                                        b.app2(np_mk, b.var("q"), sr),
                                        b.app2(
                                            np_mk,
                                            b.app1(c.nat_succ, b.var("q")),
                                            b.c0(c.nat_zero),
                                        ),
                                        b.app2(cmp.nat_eq_bool, sr, b.var("b_")),
                                    )
                                })
                            });
                            b.apps(nprec, &[mnp, br, b.var("ih")])
                        })
                    });
                    b.apps(nrec, &[mn, cz, cs, b.var("a")])
                })
            })
        },
    )?;

    // 9. nat_div_rem_spec :
    //    Π(a b : Nat). int_lt int_zero (NonNeg b) ->
    //      let MkNP q r = nat_div_rem a b in (q * b + r = a) × (r < b)
    let div_spec_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, pair: TermHandle| {
        let n = b.c0(c.nat);
        let i = b.c0(c.int);
        let np = b.c0(nat_pair_ty);
        let nprec1 = b.c_level(np_rec, 1);
        b.apps(
            nprec1,
            &[
                b.lam("_", np, |b| b.type_n(0)),
                b.lam("q", n, |b| {
                    b.lam("r", n, |b| {
                        let a2 = b.shift(a, 0, 2);
                        let b2 = b.shift(bv, 0, 2);
                        let nq = b.app1(c.int_nonneg, b.var("q"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        let na = b.app1(c.int_nonneg, a2);
                        let nb = b.app1(c.int_nonneg, b2);
                        b.sigma(
                            "_1",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                            |b| b.app2(c.int_lt, b.shift(nr, 0, 1), b.shift(nb, 0, 1)),
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, bv)),
                        div_spec_ty(b, a, bv, b.app2(nat_div_rem, a, bv)),
                    )
                })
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
                b.lam("b_", n, |b| {
                    let bv = b.var("b_");
                    b.lam(
                        "hb",
                        b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, bv)),
                        |b| {
                            let mn = b.lam("a_", n, |b| {
                                div_spec_ty(
                                    b,
                                    b.var("a_"),
                                    b.var("b_"),
                                    b.app2(nat_div_rem, b.var("a_"), b.var("b_")),
                                )
                            });
                            let cz = {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let z = b.c0(c.int_zero);
                                let e0 = b.trans(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, z, nb), z),
                                    b.app2(c.int_mul, z, nb),
                                    z,
                                    b.app1(o.int_add_zero_right, b.app2(c.int_mul, z, nb)),
                                    b.app1(m.int_mul_zero_left, nb),
                                );
                                b.pair(e0, b.var("hb"))
                            };
                            let cs = b.lam("a'", n, |b| {
                                let ih_ty = div_spec_ty(
                                    b,
                                    b.var("a'"),
                                    b.var("b_"),
                                    b.app2(nat_div_rem, b.var("a'"), b.var("b_")),
                                );
                                b.lam("ih", ih_ty, |b| {
                                    // Eliminate `nat_div_rem a' b_` carrying `ih`!
                                    let mnp = b.lam("p_", np, |b| {
                                        let p_ = b.var("p_");
                                        let ap = b.var("a'");
                                        let bv = b.var("b_");
                                        let step_p = b.apps(
                                            nprec,
                                            &[
                                                b.lam("_", np, |_| np),
                                                b.lam("q", n, |b| {
                                                    b.lam("r", n, |b| {
                                                        let sr = b.app1(c.nat_succ, b.var("r"));
                                                        let cm = b.lam("_", two, |_| np);
                                                        b.case_two(
                                                            cm,
                                                            b.app2(np_mk, b.var("q"), sr),
                                                            b.app2(
                                                                np_mk,
                                                                b.app1(c.nat_succ, b.var("q")),
                                                                b.c0(c.nat_zero),
                                                            ),
                                                            b.app2(
                                                                cmp.nat_eq_bool,
                                                                sr,
                                                                b.var("b_"),
                                                            ),
                                                        )
                                                    })
                                                }),
                                                p_,
                                            ],
                                        );
                                        b.arrow(
                                            div_spec_ty(b, ap, bv, p_),
                                            div_spec_ty(b, b.app1(c.nat_succ, ap), bv, step_p),
                                        )
                                    });
                                    let br = b.lam("q", n, |b| {
                                        b.lam("r", n, |b| {
                                            let ap = b.var("a'");
                                            let bv = b.var("b_");
                                            let p_qr = b.app2(np_mk, b.var("q"), b.var("r"));
                                            b.lam("hqr", div_spec_ty(b, ap, bv, p_qr), |b| {
                                                let r = b.var("r");
                                                let sr = b.app1(c.nat_succ, r);
                                                let bv = b.var("b_");
                                                let eq_b = b.app2(cmp.nat_eq_bool, sr, bv);
                                                let mt = b.lam("fl", two, |b| {
                                                    let fl = b.var("fl");
                                                    let sr1 = b.shift(sr, 0, 1);
                                                    let cm = b.lam("_", two, |_| np);
                                                    let res = b.case_two(
                                                        cm,
                                                        b.app2(np_mk, b.var("q"), sr1),
                                                        b.app2(
                                                            np_mk,
                                                            b.app1(c.nat_succ, b.var("q")),
                                                            b.c0(c.nat_zero),
                                                        ),
                                                        fl,
                                                    );
                                                    b.arrow(
                                                        b.id(two, b.shift(eq_b, 0, 1), fl),
                                                        div_spec_ty(
                                                            b,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                            b.var("b_"),
                                                            res,
                                                        ),
                                                    )
                                                });
                                                // Branch Zero: sr != b
                                                let br0 = b.lam(
                                                    "hf",
                                                    b.id(two, eq_b, b.two_zero()),
                                                    |b| {
                                                        let nq = b.app1(c.int_nonneg, b.var("q"));
                                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                                        let nsr = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("r")),
                                                        );
                                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                                        let nsap = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                        );
                                                        let qb = b.app2(c.int_mul, nq, nb);
                                                        let h_eq = b.fst(b.var("hqr"));
                                                        let h_lt = b.snd(b.var("hqr"));
                                                        // qb + NonNeg (Succ r) = int_succ (qb + nr) = int_succ nap = nsap
                                                        let e1 =
                                                            b.app2(o.int_add_succ_right, qb, nr);
                                                        let e2 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app1(c.int_succ, b.var("_w"))
                                                            }),
                                                            b.app2(c.int_add, qb, nr),
                                                            nap,
                                                            h_eq,
                                                        );
                                                        let eq_new = b.trans(
                                                            i,
                                                            b.app2(c.int_add, qb, nsr),
                                                            b.app1(
                                                                c.int_succ,
                                                                b.app2(c.int_add, qb, nr),
                                                            ),
                                                            nsap,
                                                            e1,
                                                            e2,
                                                        );
                                                        // h_lt : int_le (nr + 1) nb = int_le nsr nb (Refl!)
                                                        let lt_new = b.apps(
                                                            b.c0(nat_le_neq_to_lt),
                                                            &[
                                                                b.app1(c.nat_succ, b.var("r")),
                                                                b.var("b_"),
                                                                h_lt,
                                                                b.var("hf"),
                                                            ],
                                                        );
                                                        b.pair(eq_new, lt_new)
                                                    },
                                                );
                                                // Branch One: sr == b
                                                let br1 = b.lam(
                                                    "ht",
                                                    b.id(two, eq_b, b.two_one()),
                                                    |b| {
                                                        let nq = b.app1(c.int_nonneg, b.var("q"));
                                                        let nsq = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("q")),
                                                        );
                                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                                        let nsr = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("r")),
                                                        );
                                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                                        let nsap = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                        );
                                                        let z = b.c0(c.int_zero);
                                                        let qb = b.app2(c.int_mul, nq, nb);
                                                        let sr_eq_b = b.apps(
                                                            b.c0(cmp.nat_eq_bool_true_to_eq),
                                                            &[
                                                                b.app1(c.nat_succ, b.var("r")),
                                                                b.var("b_"),
                                                                b.var("ht"),
                                                            ],
                                                        );
                                                        let nsr_eq_nb = b.cong(
                                                            n,
                                                            i,
                                                            b.lam("_w", n, |b| {
                                                                b.app1(c.int_nonneg, b.var("_w"))
                                                            }),
                                                            b.app1(c.nat_succ, b.var("r")),
                                                            b.var("b_"),
                                                            sr_eq_b,
                                                        );
                                                        let e1 = b.app1(
                                                            o.int_add_zero_right,
                                                            b.app2(c.int_mul, nsq, nb),
                                                        );
                                                        let e2 =
                                                            b.app2(m.int_mul_succ_left, nq, nb);
                                                        let e3 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app2(
                                                                    c.int_add,
                                                                    b.shift(qb, 0, 1),
                                                                    b.var("_w"),
                                                                )
                                                            }),
                                                            nb,
                                                            nsr,
                                                            b.sym(i, nsr, nb, nsr_eq_nb),
                                                        );
                                                        let e4 =
                                                            b.app2(o.int_add_succ_right, qb, nr);
                                                        let e5 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app1(c.int_succ, b.var("_w"))
                                                            }),
                                                            b.app2(c.int_add, qb, nr),
                                                            nap,
                                                            b.fst(b.var("hqr")),
                                                        );
                                                        let eq_new = b.trans_chain(
                                                            i,
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, nsq, nb),
                                                                z,
                                                            ),
                                                            &[
                                                                (b.app2(c.int_mul, nsq, nb), e1),
                                                                (b.app2(c.int_add, qb, nb), e2),
                                                                (b.app2(c.int_add, qb, nsr), e3),
                                                                (
                                                                    b.app1(
                                                                        c.int_succ,
                                                                        b.app2(c.int_add, qb, nr),
                                                                    ),
                                                                    e4,
                                                                ),
                                                                (nsap, e5),
                                                            ],
                                                        );
                                                        b.pair(eq_new, b.var("hb"))
                                                    },
                                                );
                                                b.apps(
                                                    b.case_two(mt, br0, br1, eq_b),
                                                    &[b.refl(two, eq_b)],
                                                )
                                            })
                                        })
                                    });
                                    b.apps(
                                        nprec,
                                        &[
                                            mnp,
                                            br,
                                            b.app2(nat_div_rem, b.var("a'"), b.var("b_")),
                                            b.var("ih"),
                                        ],
                                    )
                                })
                            });
                            b.apps(nrec, &[mn, cz, cs, b.var("a")])
                        },
                    )
                })
            })
        },
    )?;

    // 10. div_no_lt :
    //     Π(b q1 r1 q2 r2 : Nat). q1*b + r1 = q2*b + r2 -> r1 < b -> q1 < q2 -> Empty
    let div_no_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            b.pi("b_", n, |b| {
                b.pi("q1", n, |b| {
                    b.pi("r1", n, |b| {
                        b.pi("q2", n, |b| {
                            b.pi("r2", n, |b| {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                b.arrow(
                                    b.id(
                                        i,
                                        b.app2(c.int_add, b.app2(c.int_mul, nq1, nb), nr1),
                                        b.app2(c.int_add, b.app2(c.int_mul, nq2, nb), nr2),
                                    ),
                                    b.arrow(
                                        b.app2(c.int_lt, nr1, nb),
                                        b.arrow(b.app2(c.int_lt, nq1, nq2), empty),
                                    ),
                                )
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("b_", n, |b| {
                b.lam("q1", n, |b| {
                    b.lam("r1", n, |b| {
                        b.lam("q2", n, |b| {
                            b.lam("r2", n, |b| {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                b.lam(
                                    "heq",
                                    b.id(
                                        i,
                                        b.app2(c.int_add, b.app2(c.int_mul, nq1, nb), nr1),
                                        b.app2(c.int_add, b.app2(c.int_mul, nq2, nb), nr2),
                                    ),
                                    |b| {
                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                        let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                        b.lam("hr1", b.app2(c.int_lt, nr1, nb), |b| {
                                            let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                            let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                            b.lam("hqq", b.app2(c.int_lt, nq1, nq2), |b| {
                                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                                let one = b.c0(c.int_one);
                                                let q1b = b.app2(c.int_mul, nq1, nb);
                                                let q2b = b.app2(c.int_mul, nq2, nb);
                                                let lhs = b.app2(c.int_add, q1b, nr1);
                                                let rhs = b.app2(c.int_add, q2b, nr2);
                                                // 1. q1*b + r1 < q1*b + b  (since (q1*b + r1) + 1 = q1*b + (r1 + 1) <= q1*b + b)
                                                let p1_le = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        q1b,
                                                        q1b,
                                                        b.app2(c.int_add, nr1, one),
                                                        nb,
                                                        b.app1(o.int_le_refl, q1b),
                                                        b.var("hr1"),
                                                    ],
                                                );
                                                let p1 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(
                                                            c.int_add,
                                                            q1b,
                                                            b.app2(c.int_add, nr1, one),
                                                        ),
                                                        b.app2(c.int_add, lhs, one),
                                                        b.app2(c.int_add, q1b, nb),
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_add, lhs, one),
                                                            b.app2(
                                                                c.int_add,
                                                                q1b,
                                                                b.app2(c.int_add, nr1, one),
                                                            ),
                                                            b.apps(
                                                                b.c0(o.int_add_assoc),
                                                                &[q1b, nr1, one],
                                                            ),
                                                        ),
                                                        p1_le,
                                                    ],
                                                );
                                                // 2. q1*b + b = (q1 + 1) * b
                                                let eq_succ = b.sym(
                                                    i,
                                                    b.app2(c.int_mul, b.app1(c.int_succ, nq1), nb),
                                                    b.app2(c.int_add, q1b, nb),
                                                    b.app2(m.int_mul_succ_left, nq1, nb),
                                                );
                                                let p1b = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        b.app2(c.int_add, q1b, nb),
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        eq_succ,
                                                        p1,
                                                    ],
                                                );
                                                // 3. (q1 + 1) * b <= q2 * b
                                                let p2 = b.apps(
                                                    b.c0(m.int_mul_le_mono_right),
                                                    &[
                                                        b.app2(c.int_add, nq1, one),
                                                        nq2,
                                                        nb,
                                                        b.app1(nat_nonneg, b.var("b_")),
                                                        b.var("hqq"),
                                                    ],
                                                );
                                                // 4. q2 * b <= q2 * b + r2 = lhs
                                                let p3_raw = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        q2b,
                                                        q2b,
                                                        b.c0(c.int_zero),
                                                        nr2,
                                                        b.app1(o.int_le_refl, q2b),
                                                        b.app1(nat_nonneg, b.var("r2")),
                                                    ],
                                                );
                                                let p3 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(c.int_add, q2b, b.c0(c.int_zero)),
                                                        q2b,
                                                        rhs,
                                                        b.app1(o.int_add_zero_right, q2b),
                                                        p3_raw,
                                                    ],
                                                );
                                                let p23 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        q2b,
                                                        rhs,
                                                        p2,
                                                        p3,
                                                    ],
                                                );
                                                let lt_rhs = b.apps(
                                                    b.c0(o.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        rhs,
                                                        p1b,
                                                        p23,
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
    let nat_div_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    b.pi("q", n, |b| {
                        b.pi("r", n, |b| {
                            let na = b.app1(c.int_nonneg, b.var("a"));
                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                            let nq = b.app1(c.int_nonneg, b.var("q"));
                            let nr = b.app1(c.int_nonneg, b.var("r"));
                            b.arrow(
                                b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                                b.arrow(
                                    b.app2(c.int_lt, nr, nb),
                                    b.id(
                                        np,
                                        b.app2(nat_div_rem, b.var("a"), b.var("b_")),
                                        b.app2(np_mk, b.var("q"), b.var("r")),
                                    ),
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
            let np = b.c0(nat_pair_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    b.lam("q", n, |b| {
                        b.lam("r", n, |b| {
                            let na = b.app1(c.int_nonneg, b.var("a"));
                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                            let nq = b.app1(c.int_nonneg, b.var("q"));
                            let nr = b.app1(c.int_nonneg, b.var("r"));
                            b.lam(
                                "heq",
                                b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                                |b| {
                                    let nb = b.app1(c.int_nonneg, b.var("b_"));
                                    let nr = b.app1(c.int_nonneg, b.var("r"));
                                    b.lam("hr", b.app2(c.int_lt, nr, nb), |b| {
                                        // 0 <= r < b => 0 < b
                                        let hb = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[
                                                b.c0(c.int_zero),
                                                b.app1(c.int_nonneg, b.var("r")),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                                b.app1(nat_nonneg, b.var("r")),
                                                b.var("hr"),
                                            ],
                                        );
                                        let spec = b.apps(
                                            b.c0(nat_div_rem_spec),
                                            &[b.var("a"), b.var("b_"), hb],
                                        );
                                        let mnp = b.lam("p_", np, |b| {
                                            b.arrow(
                                                div_spec_ty(
                                                    b,
                                                    b.var("a"),
                                                    b.var("b_"),
                                                    b.var("p_"),
                                                ),
                                                b.id(
                                                    np,
                                                    b.var("p_"),
                                                    b.app2(np_mk, b.var("q"), b.var("r")),
                                                ),
                                            )
                                        });
                                        let br = b.lam("q0", n, |b| {
                                            b.lam("r0", n, |b| {
                                                let p0 = b.app2(np_mk, b.var("q0"), b.var("r0"));
                                                b.lam(
                                                    "h0",
                                                    div_spec_ty(b, b.var("a"), b.var("b_"), p0),
                                                    |b| {
                                                        let q0 = b.var("q0");
                                                        let r0 = b.var("r0");
                                                        let q = b.var("q");
                                                        let r = b.var("r");
                                                        let bv = b.var("b_");
                                                        let na = b.app1(c.int_nonneg, b.var("a"));
                                                        let nb = b.app1(c.int_nonneg, bv);
                                                        let nq0 = b.app1(c.int_nonneg, q0);
                                                        let nr0 = b.app1(c.int_nonneg, r0);
                                                        let nq = b.app1(c.int_nonneg, q);
                                                        let nr = b.app1(c.int_nonneg, r);
                                                        let sum0 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq0, nb),
                                                            nr0,
                                                        );
                                                        let sum1 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq, nb),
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
                                                        let eq_q = b.apps(
                                                            b.c0(nat_eq_from_not_lt),
                                                            &[
                                                                q0,
                                                                q,
                                                                b.apps(
                                                                    b.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        q0,
                                                                        r0,
                                                                        q,
                                                                        r,
                                                                        eq_01,
                                                                        b.snd(b.var("h0")),
                                                                    ],
                                                                ),
                                                                b.apps(
                                                                    b.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        q,
                                                                        r,
                                                                        q0,
                                                                        r0,
                                                                        eq_10,
                                                                        b.var("hr"),
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let qb_eq = b.cong(
                                                            n,
                                                            i,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    c.int_mul,
                                                                    b.app1(
                                                                        c.int_nonneg,
                                                                        b.var("_w"),
                                                                    ),
                                                                    b.app1(
                                                                        c.int_nonneg,
                                                                        b.var("b_"),
                                                                    ),
                                                                )
                                                            }),
                                                            q0,
                                                            q,
                                                            eq_q,
                                                        );
                                                        let sum_q_r0 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq, nb),
                                                            nr0,
                                                        );
                                                        let eq_add = b.trans(
                                                            i,
                                                            sum_q_r0,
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
                                                                b.app2(c.int_mul, nq, nb),
                                                                b.app2(c.int_mul, nq0, nb),
                                                                b.sym(
                                                                    i,
                                                                    b.app2(c.int_mul, nq0, nb),
                                                                    b.app2(c.int_mul, nq, nb),
                                                                    qb_eq,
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
                                                                        b.app2(c.int_mul, nq, nb),
                                                                        nr0,
                                                                        nr,
                                                                        eq_add,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let s1 = b.cong(
                                                            n,
                                                            np,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    np_mk,
                                                                    b.var("_w"),
                                                                    b.var("r0"),
                                                                )
                                                            }),
                                                            q0,
                                                            q,
                                                            eq_q,
                                                        );
                                                        let s2 = b.cong(
                                                            n,
                                                            np,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    np_mk,
                                                                    b.var("q"),
                                                                    b.var("_w"),
                                                                )
                                                            }),
                                                            r0,
                                                            r,
                                                            eq_r,
                                                        );
                                                        b.trans(
                                                            np,
                                                            b.app2(np_mk, q0, r0),
                                                            b.app2(np_mk, q, r0),
                                                            b.app2(np_mk, q, r),
                                                            s1,
                                                            s2,
                                                        )
                                                    },
                                                )
                                            })
                                        });
                                        b.apps(
                                            nprec,
                                            &[
                                                mnp,
                                                br,
                                                b.app2(nat_div_rem, b.var("a"), b.var("b_")),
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
