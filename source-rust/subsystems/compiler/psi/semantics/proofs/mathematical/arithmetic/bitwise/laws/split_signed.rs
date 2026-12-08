use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::order_pow2::OrderPow2Laws;
use super::*;

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_split_signed_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    p: IntegerPow2Laws,
    bw: IntegerBitwiseOps,
    ba: IntegerBinaryAddLaws,
    nb: &NatBitLemmas,
    cz: &CommZeroLaws,
    op2: &OrderPow2Laws,
) -> Option<IntegerBitwiseLaws> {
    let NatBitLemmas {
        int_nonneg_inj,
        nat_lsb_double,
        nat_lsb_succ_double,
        nat_half_double,
        nat_half_succ_double,
        nat_lsb_bit_cons,
        nat_half_bit_cons,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_succ_le,
        nat_half_le_self,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_bit_op_zero_zero,
        nat_bit_op_fuel_indep,
        nat_le_add_left,
        nat_le_add_right,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
    } = *nb;
    let CommZeroLaws {
        nat_bit_op_comm,
        nat_add_comm,
        nat_and_comm,
        nat_or_comm,
        int_and_comm,
        int_or_comm,
        nat_or_fuel_zero_left,
        nat_and_not_fuel_zero_right,
        int_and_zero_left,
        int_and_zero_right,
        int_or_zero_left,
        int_or_zero_right,
        int_double_nonneg,
        int_odd_nonneg,
        int_pow2_step,
        int_mul_pow2_zero,
        int_mul_pow2_step,
        int_and_double_double,
        int_and_double_odd,
        int_and_odd_double,
        int_and_odd_odd,
        int_or_double_double,
        int_or_double_odd,
        int_or_odd_double,
        int_or_odd_odd,
    } = *cz;
    let OrderPow2Laws {
        nat_le_double,
        nat_and_fuel_le_right,
        nat_or_fuel_ge_right,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_right,
        int_or_ge_left,
        nat_le_zero_empty,
        nat_lt_of_double_lt,
        nat_half_lt_of_lt_double,
        nat_pow2_nat,
        nonneg_nat_pow2_nat,
        nat_or_lt_pow2,
        int_or_lt_pow2,
    } = *op2;
    // 34. Helpers for block splitting:
    //     nat_mul_double_right : Π(a y : Nat). Id Nat (nat_mul a (nat_double y)) (nat_double (nat_mul a y))
    //     nat_add_double_bit_cons : Π(x : Nat) (bit : Two) (y : Nat).
    //       Id Nat (nat_add (nat_double x) (bit_cons bit y)) (bit_cons bit (nat_add x y))
    //     nat_mul_one_right : Π(a : Nat). Id Nat (nat_mul a (S 0)) a
    //     nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_mul_double_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(
                        n,
                        b.app2(c.nat_mul, a, b.app1(c.nat_double, y)),
                        b.app1(c.nat_double, b.app2(c.nat_mul, a, y)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_nonneg, a);
                    let ny = b.app1(c.int_nonneg, y);
                    let dy = b.app1(c.nat_double, y);
                    let ndy = b.app1(c.int_nonneg, dy);
                    let lhs_n = b.app2(c.nat_mul, a, dy);
                    let rhs_n = b.app1(c.nat_double, b.app2(c.nat_mul, a, y));
                    let e1 = b.sym(
                        i,
                        b.app2(c.int_mul, na, ndy),
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(m.int_mul_nonneg_nat, a, dy),
                    );
                    let e2 = b.app2(m.int_mul_comm, na, ndy);
                    let e3 = b.app2(m.int_double_mul, ny, na);
                    let e4 = b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app2(c.int_mul, ny, na),
                        b.app2(c.int_mul, na, ny),
                        b.app2(m.int_mul_comm, ny, na),
                    );
                    let e5 = b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app2(c.int_mul, na, ny),
                        b.app1(c.int_nonneg, b.app2(c.nat_mul, a, y)),
                        b.app2(m.int_mul_nonneg_nat, a, y),
                    );
                    let t1 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(c.int_mul, na, ndy),
                        b.app2(c.int_mul, ndy, na),
                        e1,
                        e2,
                    );
                    let t2 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(c.int_mul, ndy, na),
                        b.app1(c.int_double, b.app2(c.int_mul, ny, na)),
                        t1,
                        e3,
                    );
                    let t3 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app1(c.int_double, b.app2(c.int_mul, ny, na)),
                        b.app1(c.int_double, b.app2(c.int_mul, na, ny)),
                        t2,
                        e4,
                    );
                    let eq_i = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app1(c.int_double, b.app2(c.int_mul, na, ny)),
                        b.app1(c.int_nonneg, rhs_n),
                        t3,
                        e5,
                    );
                    b.apps(b.c0(int_nonneg_inj), &[lhs_n, rhs_n, eq_i])
                })
            })
        },
    )?;

    let nat_add_double_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("x", n, |b| {
                b.pi("bit", two, |b| {
                    b.pi("y", n, |b| {
                        let x = b.var("x");
                        let bit = b.var("bit");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.app2(
                                c.nat_add,
                                b.app1(c.nat_double, x),
                                b.app2(bw.nat_bit_cons, bit, y),
                            ),
                            b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("x", n, |b| {
                b.pi("bit", two, |b| {
                    b.pi("y", n, |b| {
                        let x = b.var("x");
                        let bit = b.var("bit");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.app2(
                                c.nat_add,
                                b.app1(c.nat_double, x),
                                b.app2(bw.nat_bit_cons, bit, y),
                            ),
                            b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                        )
                    })
                })
            });
            let z = b.lam("bit", two, |b| {
                b.lam("y", n, |b| {
                    b.refl(n, b.app2(bw.nat_bit_cons, b.var("bit"), b.var("y")))
                })
            });
            let s = b.lam("x", n, |b| {
                let x = b.var("x");
                let ih_ty = b.apps(motive, &[x]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("bit", two, |b| {
                        b.lam("y", n, |b| {
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let bit = b.var("bit");
                            let y = b.var("y");
                            let ss = b.lam("t", n, |b| {
                                b.app1(c.nat_succ, b.app1(c.nat_succ, b.var("t")))
                            });
                            let e_ss = b.cong(
                                n,
                                n,
                                ss,
                                b.app2(
                                    c.nat_add,
                                    b.app1(c.nat_double, x),
                                    b.app2(bw.nat_bit_cons, bit, y),
                                ),
                                b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                                b.apps(ih, &[bit, y]),
                            );
                            // Show S (S (bit_cons bit q)) = bit_cons bit (S q) by CaseTwo on bit!
                            let q = b.app2(c.nat_add, x, y);
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let q1 = b.shift(q, 0, 1);
                                b.id(
                                    n,
                                    b.app1(
                                        c.nat_succ,
                                        b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, q1)),
                                    ),
                                    b.app2(bw.nat_bit_cons, t, b.app1(c.nat_succ, q1)),
                                )
                            });
                            let e_bit = b.case_two(
                                cm,
                                b.refl(
                                    n,
                                    b.app1(c.nat_succ, b.app1(c.nat_succ, b.app1(c.nat_double, q))),
                                ),
                                b.refl(
                                    n,
                                    b.app1(
                                        c.nat_succ,
                                        b.app1(
                                            c.nat_succ,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, q)),
                                        ),
                                    ),
                                ),
                                bit,
                            );
                            b.trans(
                                n,
                                b.app2(
                                    c.nat_add,
                                    b.app1(c.nat_double, b.app1(c.nat_succ, x)),
                                    b.app2(bw.nat_bit_cons, bit, y),
                                ),
                                b.app1(
                                    c.nat_succ,
                                    b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, bit, q)),
                                ),
                                b.app2(bw.nat_bit_cons, bit, b.app1(c.nat_succ, q)),
                                e_ss,
                                e_bit,
                            )
                        })
                    })
                })
            });
            b.lam("x", n, |b| b.apps(nrec, &[motive, z, s, b.var("x")]))
        },
    )?;

    let nat_mul_one_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_mul, a, one_n), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
            b.lam("a", n, |b| {
                let a = b.var("a");
                let na = b.app1(c.int_nonneg, a);
                let a1 = b.app2(c.nat_mul, a, one_n);
                let eq_i = b.trans(
                    i,
                    b.app1(c.int_nonneg, a1),
                    b.app2(c.int_mul, na, b.c0(c.int_one)),
                    na,
                    b.sym(
                        i,
                        b.app2(c.int_mul, na, b.c0(c.int_one)),
                        b.app1(c.int_nonneg, a1),
                        b.app2(m.int_mul_nonneg_nat, a, one_n),
                    ),
                    b.app1(m.int_mul_one_right, na),
                );
                b.apps(b.c0(int_nonneg_inj), &[a1, a, eq_i])
            })
        },
    )?;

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
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.app2(nat_add_comm, a, b.c0(c.nat_zero))
            })
        },
    )?;

    // 35. nat_bit_op_split_pow2 :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(k : Nat) (a_hi a_lo b_hi b_lo : Nat).
    //       NonNeg (S a_lo) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S b_lo) <= NonNeg (nat_pow2_nat k) ->
    //       Id Nat
    //         (nat_op op (nat_add (nat_mul a_hi (nat_pow2_nat k)) a_lo)
    //                    (nat_add (nat_mul b_hi (nat_pow2_nat k)) b_lo))
    //         (nat_add (nat_mul (nat_op op a_hi b_hi) (nat_pow2_nat k))
    //                  (nat_op op a_lo b_lo))
    //     where nat_op op x y = nat_bit_op op (nat_add x y) x y
    let nat_bit_op_split_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.pi("_h00", h00_ty, |b| {
                    b.pi("k", n, |b| {
                        b.pi("ah", n, |b| {
                            b.pi("al", n, |b| {
                                b.pi("bh", n, |b| {
                                    b.pi("bl", n, |b| {
                                        let op = b.var("op");
                                        let k = b.var("k");
                                        let ah = b.var("ah");
                                        let al = b.var("al");
                                        let bh = b.var("bh");
                                        let bl = b.var("bl");
                                        let pk = b.app1(nat_pow2_nat, k);
                                        let npk = b.app1(c.int_nonneg, pk);
                                        let a_full =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), al);
                                        let b_full =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), bl);
                                        let hi_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op, b.app2(c.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[
                                                op,
                                                b.app2(c.nat_add, a_full, b_full),
                                                a_full,
                                                b_full,
                                            ],
                                        );
                                        let rhs =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, pk), lo_op);
                                        b.arrow(
                                            b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, al)),
                                                npk,
                                            ),
                                            b.arrow(
                                                b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, bl)),
                                                    npk,
                                                ),
                                                b.id(n, lhs, rhs),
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
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let one_n = b.app1(c.nat_succ, nz);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    let op = b.var("op");
                    let motive = b.lam("k", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        b.pi("ah", n, |b| {
                            b.pi("al", n, |b| {
                                b.pi("bh", n, |b| {
                                    b.pi("bl", n, |b| {
                                        let op5 = b.shift(op1, 0, 4);
                                        let k = b.var("k");
                                        let ah = b.var("ah");
                                        let al = b.var("al");
                                        let bh = b.var("bh");
                                        let bl = b.var("bl");
                                        let pk = b.app1(nat_pow2_nat, k);
                                        let npk = b.app1(c.int_nonneg, pk);
                                        let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), al);
                                        let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), bl);
                                        let hi_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                        );
                                        let rhs = b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, pk), lo_op);
                                        b.arrow(
                                            b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, al)),
                                                npk,
                                            ),
                                            b.arrow(
                                                b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, bl)),
                                                    npk,
                                                ),
                                                b.id(n, lhs, rhs),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    });
                    // Base k = 0: al = 0, bl = 0, a_full = ah*1 + 0 = ah, b_full = bh*1 + 0 = bh, rhs = hi_op*1 + 0 = hi_op
                    let z_case = b.lam("ah", n, |b| {
                        b.lam("al", n, |b| {
                            b.lam("bh", n, |b| {
                                b.lam("bl", n, |b| {
                                    let one_i = b.c0(c.int_one);
                                    let hal_ty = b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("al"))),
                                        one_i,
                                    );
                                    b.lam("hal", hal_ty, |b| {
                                        let hbl_ty = b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("bl"))),
                                            one_i,
                                        );
                                        b.lam("hbl", hbl_ty, |b| {
                                                    let op = b.var("op");
                                                    let ah = b.var("ah");
                                                    let al = b.var("al");
                                                    let bh = b.var("bh");
                                                    let bl = b.var("bl");
                                                    let hal = b.var("hal");
                                                    let hbl = b.var("hbl");
                                                    let al0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[al, b.apps(b.c0(nat_le_pred_of_succ), &[al, nz, hal])],
                                                    );
                                                    let bl0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[bl, b.apps(b.c0(nat_le_pred_of_succ), &[bl, nz, hbl])],
                                                    );
                                                    let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, one_n), al);
                                                    let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, one_n), bl);
                                                    let e_af = {
                                                        let s1 = b.cong(
                                                            n,
                                                            n,
                                                            b.lam("t", n, |b| {
                                                                b.app2(
                                                                    c.nat_add,
                                                                    b.app2(c.nat_mul, b.shift(ah, 0, 1), one_n),
                                                                    b.var("t"),
                                                                )
                                                            }),
                                                            al,
                                                            nz,
                                                            al0,
                                                        );
                                                        let s2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, ah, one_n));
                                                        let s3 = b.app1(nat_mul_one_right, ah);
                                                        let t1 = b.trans(
                                                            n,
                                                            a_full,
                                                            b.app2(c.nat_add, b.app2(c.nat_mul, ah, one_n), nz),
                                                            b.app2(c.nat_mul, ah, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        b.trans(n, a_full, b.app2(c.nat_mul, ah, one_n), ah, t1, s3)
                                                    };
                                                    let e_bf = {
                                                        let s1 = b.cong(
                                                            n,
                                                            n,
                                                            b.lam("t", n, |b| {
                                                                b.app2(
                                                                    c.nat_add,
                                                                    b.app2(c.nat_mul, b.shift(bh, 0, 1), one_n),
                                                                    b.var("t"),
                                                                )
                                                            }),
                                                            bl,
                                                            nz,
                                                            bl0,
                                                        );
                                                        let s2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, bh, one_n));
                                                        let s3 = b.app1(nat_mul_one_right, bh);
                                                        let t1 = b.trans(
                                                            n,
                                                            b_full,
                                                            b.app2(c.nat_add, b.app2(c.nat_mul, bh, one_n), nz),
                                                            b.app2(c.nat_mul, bh, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        b.trans(n, b_full, b.app2(c.nat_mul, bh, one_n), bh, t1, s3)
                                                    };
                                                    let hi_op = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                                    );
                                                    let lo_op = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, al, bl), al, bl],
                                                    );
                                                    let lhs = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                                    );
                                                    let mid_l = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, ah, b_full), ah, b_full],
                                                    );
                                                    let e_l1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let bf1 = b.shift(b_full, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, t, bf1), t, bf1],
                                                            )
                                                        }),
                                                        a_full,
                                                        ah,
                                                        e_af,
                                                    );
                                                    let e_l2 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let ah1 = b.shift(ah, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, ah1, t), ah1, t],
                                                            )
                                                        }),
                                                        b_full,
                                                        bh,
                                                        e_bf,
                                                    );
                                                    let e_lhs = b.trans(n, lhs, mid_l, hi_op, e_l1, e_l2);
                                                    // lo_op = 0
                                                    let e_lo1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let bl1 = b.shift(bl, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, t, bl1), t, bl1],
                                                            )
                                                        }),
                                                        al,
                                                        nz,
                                                        al0,
                                                    );
                                                    let e_lo2 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, nz, t), nz, t],
                                                            )
                                                        }),
                                                        bl,
                                                        nz,
                                                        bl0,
                                                    );
                                                    let e_lo = b.trans(
                                                        n,
                                                        lo_op,
                                                        b.apps(b.c0(bw.nat_bit_op), &[op, b.app2(c.nat_add, nz, bl), nz, bl]),
                                                        nz,
                                                        e_lo1,
                                                        e_lo2,
                                                    );
                                                    let rhs = b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, one_n), lo_op);
                                                    let e_r1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            b.app2(
                                                                c.nat_add,
                                                                b.app2(c.nat_mul, b.shift(hi_op, 0, 1), one_n),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        lo_op,
                                                        nz,
                                                        e_lo,
                                                    );
                                                    let e_r2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, hi_op, one_n));
                                                    let e_r3 = b.app1(nat_mul_one_right, hi_op);
                                                    let e_r12 = b.trans(
                                                        n,
                                                        rhs,
                                                        b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, one_n), nz),
                                                        b.app2(c.nat_mul, hi_op, one_n),
                                                        e_r1,
                                                        e_r2,
                                                    );
                                                    let e_rhs = b.trans(n, rhs, b.app2(c.nat_mul, hi_op, one_n), hi_op, e_r12, e_r3);
                                                    b.trans(n, lhs, hi_op, rhs, e_lhs, b.sym(n, rhs, hi_op, e_rhs))
                                                },
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    });
                    // Step k = S k': 6-step bit_cons rewrite!
                    let s_case = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let ih_ty = b.apps(b.shift(motive, 0, 1), &[k]);
                        b.lam("ih", ih_ty, |b| {
                            b.lam("ah", n, |b| {
                                b.lam("al", n, |b| {
                                    b.lam("bh", n, |b| {
                                        b.lam("bl", n, |b| {
                                            let hal_ty = b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("al"))),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                                ),
                                            );
                                            b.lam("hal", hal_ty, |b| {
                                                let hbl_ty = b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("bl"))),
                                                    b.app1(
                                                        c.int_nonneg,
                                                        b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                                    ),
                                                );
                                                b.lam("hbl", hbl_ty, |b| {
                                                            let op = b.var("op");
                                                            let h00 = b.var("h00");
                                                            let k = b.var("k");
                                                            let ih = b.var("ih");
                                                            let ah = b.var("ah");
                                                            let al = b.var("al");
                                                            let bh = b.var("bh");
                                                            let bl = b.var("bl");
                                                            let hal = b.var("hal");
                                                            let hbl = b.var("hbl");
                                                            let pk = b.app1(nat_pow2_nat, k);
                                                            let dpk = b.app1(c.nat_double, pk);
                                                            let hal_n = b.app1(bw.nat_half, al);
                                                            let lal = b.app1(bw.nat_lsb, al);
                                                            let hbl_n = b.app1(bw.nat_half, bl);
                                                            let lbl = b.app1(bw.nat_lsb, bl);
                                                            let qa = b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), hal_n);
                                                            let qb = b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), hbl_n);
                                                            let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, dpk), al);
                                                            let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, dpk), bl);
                                                            let ca = b.app2(bw.nat_bit_cons, lal, qa);
                                                            let cb = b.app2(bw.nat_bit_cons, lbl, qb);
                                                            // Helper: ah * (2*pk) + al = bit_cons lal (ah*pk + half al)
                                                            let decompose = |hi_v: TermHandle,
                                                                             lo_v: TermHandle,
                                                                             l_v: TermHandle,
                                                                             h_v: TermHandle| {
                                                                let mul_dpk = b.app2(c.nat_mul, hi_v, dpk);
                                                                let d_mul_pk = b.app1(c.nat_double, b.app2(c.nat_mul, hi_v, pk));
                                                                let full = b.app2(c.nat_add, mul_dpk, lo_v);
                                                                let m1 = b.app2(c.nat_add, d_mul_pk, lo_v);
                                                                let recon = b.app2(bw.nat_bit_cons, l_v, h_v);
                                                                let m2 = b.app2(c.nat_add, d_mul_pk, recon);
                                                                let q = b.app2(c.nat_add, b.app2(c.nat_mul, hi_v, pk), h_v);
                                                                let end = b.app2(bw.nat_bit_cons, l_v, q);
                                                                let e1 = b.cong(
                                                                    n,
                                                                    n,
                                                                    b.lam("t", n, |b| {
                                                                        b.app2(c.nat_add, b.var("t"), b.shift(lo_v, 0, 1))
                                                                    }),
                                                                    mul_dpk,
                                                                    d_mul_pk,
                                                                    b.app2(nat_mul_double_right, hi_v, pk),
                                                                );
                                                                let e2 = b.cong(
                                                                    n,
                                                                    n,
                                                                    b.lam("t", n, |b| {
                                                                        b.app2(c.nat_add, b.shift(d_mul_pk, 0, 1), b.var("t"))
                                                                    }),
                                                                    lo_v,
                                                                    recon,
                                                                    b.sym(n, recon, lo_v, b.app1(nat_reconstruct, lo_v)),
                                                                );
                                                                let e3 = b.apps(
                                                                    b.c0(nat_add_double_bit_cons),
                                                                    &[b.app2(c.nat_mul, hi_v, pk), l_v, h_v],
                                                                );
                                                                let e12 = b.trans(n, full, m1, m2, e1, e2);
                                                                b.trans(n, full, m2, end, e12, e3)
                                                            };
                                                            let e_a = decompose(ah, al, lal, hal_n);
                                                            let e_b = decompose(bh, bl, lbl, hbl_n);
                                                            let lhs = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                                            );
                                                            let s1 = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ca, b_full), ca, b_full],
                                                            );
                                                            let s2 = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ca, cb), ca, cb],
                                                            );
                                                            let bit = b.apps(op, &[lal, lbl]);
                                                            let op_q = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, qa, qb), qa, qb],
                                                            );
                                                            let s3 = b.app2(bw.nat_bit_cons, bit, op_q);
                                                            let hi_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                                            );
                                                            let lo_half_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, hal_n, hbl_n), hal_n, hbl_n],
                                                            );
                                                            let lo_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, al, bl), al, bl],
                                                            );
                                                            let q_split = b.app2(
                                                                c.nat_add,
                                                                b.app2(c.nat_mul, hi_op, pk),
                                                                lo_half_op,
                                                            );
                                                            let s4 = b.app2(bw.nat_bit_cons, bit, q_split);
                                                            let d_hi_pk = b.app1(c.nat_double, b.app2(c.nat_mul, hi_op, pk));
                                                            let bit_lo_half = b.app2(bw.nat_bit_cons, bit, lo_half_op);
                                                            let s5 = b.app2(c.nat_add, d_hi_pk, bit_lo_half);
                                                            let hi_dpk = b.app2(c.nat_mul, hi_op, dpk);
                                                            let s6 = b.app2(c.nat_add, hi_dpk, bit_lo_half);
                                                            let rhs = b.app2(c.nat_add, hi_dpk, lo_op);

                                                            let p1 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    let op1 = b.shift(op, 0, 1);
                                                                    let bf1 = b.shift(b_full, 0, 1);
                                                                    let t = b.var("t");
                                                                    b.apps(
                                                                        b.c0(bw.nat_bit_op),
                                                                        &[op1, b.app2(c.nat_add, t, bf1), t, bf1],
                                                                    )
                                                                }),
                                                                a_full,
                                                                ca,
                                                                e_a,
                                                            );
                                                            let p2 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    let op1 = b.shift(op, 0, 1);
                                                                    let ca1 = b.shift(ca, 0, 1);
                                                                    let t = b.var("t");
                                                                    b.apps(
                                                                        b.c0(bw.nat_bit_op),
                                                                        &[op1, b.app2(c.nat_add, ca1, t), ca1, t],
                                                                    )
                                                                }),
                                                                b_full,
                                                                cb,
                                                                e_b,
                                                            );
                                                            let p3 = b.apps(
                                                                b.c0(nat_bit_op_step_cons),
                                                                &[op, h00, lal, lbl, qa, qb],
                                                            );
                                                            let ih_eq = b.apps(
                                                                ih,
                                                                &[
                                                                    ah,
                                                                    hal_n,
                                                                    bh,
                                                                    hbl_n,
                                                                    b.apps(b.c0(nat_half_lt_of_lt_double), &[al, pk, hal]),
                                                                    b.apps(b.c0(nat_half_lt_of_lt_double), &[bl, pk, hbl]),
                                                                ],
                                                            );
                                                            let p4 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(bw.nat_bit_cons, b.shift(bit, 0, 1), b.var("t"))
                                                                }),
                                                                op_q,
                                                                q_split,
                                                                ih_eq,
                                                            );
                                                            let p5 = b.sym(
                                                                n,
                                                                s5,
                                                                s4,
                                                                b.apps(
                                                                    b.c0(nat_add_double_bit_cons),
                                                                    &[b.app2(c.nat_mul, hi_op, pk), bit, lo_half_op],
                                                                ),
                                                            );
                                                            let p6 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(c.nat_add, b.var("t"), b.shift(bit_lo_half, 0, 1))
                                                                }),
                                                                d_hi_pk,
                                                                hi_dpk,
                                                                b.sym(n, hi_dpk, d_hi_pk, b.app2(nat_mul_double_right, hi_op, pk)),
                                                            );
                                                            let p7 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(c.nat_add, b.shift(hi_dpk, 0, 1), b.var("t"))
                                                                }),
                                                                bit_lo_half,
                                                                lo_op,
                                                                b.sym(
                                                                    n,
                                                                    lo_op,
                                                                    bit_lo_half,
                                                                    b.apps(b.c0(nat_bit_op_unfold), &[op, h00, al, bl]),
                                                                ),
                                                            );
                                                            let t1 = b.trans(n, lhs, s1, s2, p1, p2);
                                                            let t2 = b.trans(n, lhs, s2, s3, t1, p3);
                                                            let t3 = b.trans(n, lhs, s3, s4, t2, p4);
                                                            let t4 = b.trans(n, lhs, s4, s5, t3, p5);
                                                            let t5 = b.trans(n, lhs, s5, s6, t4, p6);
                                                            b.trans(n, lhs, s6, rhs, t5, p7)
                                                        },
                                                    )
                                                },
                                            )
                                        })
                                    })
                                })
                            })
                        })
                    });
                    b.lam("k", n, |b| {
                        b.apps(
                            nrec,
                            &[
                                b.shift(motive, 0, 1),
                                b.shift(z_case, 0, 1),
                                b.shift(s_case, 0, 1),
                                b.var("k"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 36. Int-level block-splitting theorems: int_and_split_pow2 & int_or_split_pow2
    let emit_int_split = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          is_and: bool| {
        let int_op = if is_and { bw.int_and } else { bw.int_or };
        let nat_op = if is_and { bw.nat_and } else { bw.nat_or };
        let bool_op = if is_and { bw.bool_and } else { bw.bool_or };
        push_def(
            arena,
            declarations,
            |b| {
                let n = b.c0(c.nat);
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("k", n, |b| {
                    b.pi("ah", i, |b| {
                        b.pi("al", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("bl", i, |b| {
                                    let k = b.var("k");
                                    let ah = b.var("ah");
                                    let al = b.var("al");
                                    let bh = b.var("bh");
                                    let bl = b.var("bl");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let a_full = b.app2(c.int_add, b.app2(c.int_mul, ah, pk), al);
                                    let b_full = b.app2(c.int_add, b.app2(c.int_mul, bh, pk), bl);
                                    let rhs = b.app2(
                                        c.int_add,
                                        b.app2(c.int_mul, b.app2(int_op, ah, bh), pk),
                                        b.app2(int_op, al, bl),
                                    );
                                    b.arrow(
                                        b.app2(c.int_le, z, ah),
                                        b.arrow(
                                            b.app2(c.int_le, z, al),
                                            b.arrow(
                                                b.app2(c.int_lt, al, pk),
                                                b.arrow(
                                                    b.app2(c.int_le, z, bh),
                                                    b.arrow(
                                                        b.app2(c.int_le, z, bl),
                                                        b.arrow(
                                                            b.app2(c.int_lt, bl, pk),
                                                            b.id(
                                                                i,
                                                                b.app2(int_op, a_full, b_full),
                                                                rhs,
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
            },
            |b| {
                let n = b.c0(c.nat);
                let i = b.c0(c.int);
                let two = b.two();
                let z = b.c0(c.int_zero);
                b.lam("k", n, |b| {
                    b.lam("ah", i, |b| {
                        b.lam("al", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("bl", i, |b| {
                                    let hah_ty = b.app2(c.int_le, z, b.var("ah"));
                                    b.lam("hah", hah_ty, |b| {
                                        let hal_ty = b.app2(c.int_le, z, b.var("al"));
                                        b.lam("hal", hal_ty, |b| {
                                            let lt_al_ty = b.app2(c.int_lt, b.var("al"), b.app1(p.nat_pow2, b.var("k")));
                                            b.lam("lt_al", lt_al_ty, |b| {
                                                let hbh_ty = b.app2(c.int_le, z, b.var("bh"));
                                                b.lam("hbh", hbh_ty, |b| {
                                                    let hbl_ty = b.app2(c.int_le, z, b.var("bl"));
                                                    b.lam("hbl", hbl_ty, |b| {
                                                        let lt_bl_ty = b.app2(c.int_lt, b.var("bl"), b.app1(p.nat_pow2, b.var("k")));
                                                        b.lam("lt_bl", lt_bl_ty, |b| {
                                                            let k = b.var("k");
                                                            let ah = b.var("ah");
                                                            let al = b.var("al");
                                                            let bh = b.var("bh");
                                                            let bl = b.var("bl");
                                                            let hah = b.var("hah");
                                                            let hal = b.var("hal");
                                                            let lt_al = b.var("lt_al");
                                                            let hbh = b.var("hbh");
                                                            let hbl = b.var("hbl");
                                                            let lt_bl = b.var("lt_bl");
                                                            let unpack = |x: TermHandle, h: TermHandle| {
                                                                let kx = b.fst(h);
                                                                let nx = b.app1(c.int_nonneg, kx);
                                                                let ex = b.trans(
                                                                    i,
                                                                    nx,
                                                                    b.app2(c.int_add, z, nx),
                                                                    x,
                                                                    b.sym(
                                                                        i,
                                                                        b.app2(c.int_add, z, nx),
                                                                        nx,
                                                                        b.app1(o.int_add_zero_left, nx),
                                                                    ),
                                                                    b.snd(h),
                                                                );
                                                                (kx, nx, ex)
                                                            };
                                                            let (kah, n_ah, eah) = unpack(ah, hah);
                                                            let (kal, n_al, eal) = unpack(al, hal);
                                                            let (kbh, n_bh, ebh) = unpack(bh, hbh);
                                                            let (kbl, n_bl, ebl) = unpack(bl, hbl);
                                                            let pk = b.app1(p.nat_pow2, k);
                                                            let pk_n = b.app1(nat_pow2_nat, k);
                                                            let npk = b.app1(c.int_nonneg, pk_n);
                                                            let epk = b.app1(nonneg_nat_pow2_nat, k);

                                                            let lta_npk = b.apps(
                                                                b.c0(o.int_lt_subst_right),
                                                                &[
                                                                    n_al,
                                                                    pk,
                                                                    npk,
                                                                    b.sym(i, npk, pk, epk),
                                                                    b.apps(
                                                                        b.c0(o.int_lt_subst_left),
                                                                        &[al, n_al, pk, b.sym(i, n_al, al, eal), lt_al],
                                                                    ),
                                                                ],
                                                            );
                                                            let ltb_npk = b.apps(
                                                                b.c0(o.int_lt_subst_right),
                                                                &[
                                                                    n_bl,
                                                                    pk,
                                                                    npk,
                                                                    b.sym(i, npk, pk, epk),
                                                                    b.apps(
                                                                        b.c0(o.int_lt_subst_left),
                                                                        &[bl, n_bl, pk, b.sym(i, n_bl, bl, ebl), lt_bl],
                                                                    ),
                                                                ],
                                                            );
                                                            let lea = b.apps(b.c0(o.int_lt_to_add_one_le), &[n_al, npk, lta_npk]);
                                                            let leb = b.apps(b.c0(o.int_lt_to_add_one_le), &[n_bl, npk, ltb_npk]);
                                                            let nat_eq = b.apps(
                                                                b.c0(nat_bit_op_split_pow2),
                                                                &[
                                                                    b.c0(bool_op),
                                                                    b.refl(two, b.two_zero()),
                                                                    k,
                                                                    kah,
                                                                    kal,
                                                                    kbh,
                                                                    kbl,
                                                                    lea,
                                                                    leb,
                                                                ],
                                                            );
                                                            let a_nat = b.app2(c.nat_add, b.app2(c.nat_mul, kah, pk_n), kal);
                                                            let b_nat = b.app2(c.nat_add, b.app2(c.nat_mul, kbh, pk_n), kbl);
                                                            let hi_nat = b.app2(nat_op, kah, kbh);
                                                            let lo_nat = b.app2(nat_op, kal, kbl);
                                                            let rhs_nat = b.app2(c.nat_add, b.app2(c.nat_mul, hi_nat, pk_n), lo_nat);

                                                            // Bridge int_add (int_mul (NonNeg x) npk) (NonNeg y) = NonNeg (nat_add (nat_mul x pk_n) y)
                                                            let bridge = |x: TermHandle, y: TermHandle| {
                                                                let nx = b.app1(c.int_nonneg, x);
                                                                let ny = b.app1(c.int_nonneg, y);
                                                                let m_int = b.app2(c.int_mul, nx, npk);
                                                                let m_nat = b.app1(c.int_nonneg, b.app2(c.nat_mul, x, pk_n));
                                                                let e1 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), b.shift(ny, 0, 1))),
                                                                    m_int,
                                                                    m_nat,
                                                                    b.app2(m.int_mul_nonneg_nat, x, pk_n),
                                                                );
                                                                let e2 = b.app2(o.int_add_nonneg_add, b.app2(c.nat_mul, x, pk_n), y);
                                                                b.trans(
                                                                    i,
                                                                    b.app2(c.int_add, m_int, ny),
                                                                    b.app2(c.int_add, m_nat, ny),
                                                                    b.app1(c.int_nonneg, b.app2(c.nat_add, b.app2(c.nat_mul, x, pk_n), y)),
                                                                    e1,
                                                                    e2,
                                                                )
                                                            };
                                                            let br_a = bridge(kah, kal);
                                                            let br_b = bridge(kbh, kbl);
                                                            let br_r = bridge(hi_nat, lo_nat);
                                                            let a_i_npk = b.app2(c.int_add, b.app2(c.int_mul, n_ah, npk), n_al);
                                                            let b_i_npk = b.app2(c.int_add, b.app2(c.int_mul, n_bh, npk), n_bl);
                                                            let r_i_npk = b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, b.app1(c.int_nonneg, hi_nat), npk),
                                                                b.app1(c.int_nonneg, lo_nat),
                                                            );
                                                            let c1 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| b.app2(int_op, b.var("t"), b.shift(b_i_npk, 0, 1))),
                                                                a_i_npk,
                                                                b.app1(c.int_nonneg, a_nat),
                                                                br_a,
                                                            );
                                                            let c2 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        int_op,
                                                                        b.shift(b.app1(c.int_nonneg, a_nat), 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b_i_npk,
                                                                b.app1(c.int_nonneg, b_nat),
                                                                br_b,
                                                            );
                                                            let c3 = b.cong(
                                                                n,
                                                                i,
                                                                b.c0(c.int_nonneg),
                                                                b.app2(nat_op, a_nat, b_nat),
                                                                rhs_nat,
                                                                nat_eq,
                                                            );
                                                            let c4 = b.sym(i, r_i_npk, b.app1(c.int_nonneg, rhs_nat), br_r);
                                                            let p12 = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app2(int_op, b.app1(c.int_nonneg, a_nat), b_i_npk),
                                                                b.app2(
                                                                    int_op,
                                                                    b.app1(c.int_nonneg, a_nat),
                                                                    b.app1(c.int_nonneg, b_nat),
                                                                ),
                                                                c1,
                                                                c2,
                                                            );
                                                            let p123 = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app2(
                                                                    int_op,
                                                                    b.app1(c.int_nonneg, a_nat),
                                                                    b.app1(c.int_nonneg, b_nat),
                                                                ),
                                                                b.app1(c.int_nonneg, rhs_nat),
                                                                p12,
                                                                c3,
                                                            );
                                                            let base_npk = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app1(c.int_nonneg, rhs_nat),
                                                                r_i_npk,
                                                                p123,
                                                                c4,
                                                            );
                                                            // Transport npk -> pk, n_ah -> ah, n_al -> al, n_bh -> bh, n_bl -> bl
                                                            let mk_goal = |b: &Builder<'_>,
                                                                           p_t: TermHandle,
                                                                           ah_t: TermHandle,
                                                                           al_t: TermHandle,
                                                                           bh_t: TermHandle,
                                                                           bl_t: TermHandle| {
                                                                let af = b.app2(c.int_add, b.app2(c.int_mul, ah_t, p_t), al_t);
                                                                let bf = b.app2(c.int_add, b.app2(c.int_mul, bh_t, p_t), bl_t);
                                                                let rh = b.app2(
                                                                    c.int_add,
                                                                    b.app2(c.int_mul, b.app2(int_op, ah_t, bh_t), p_t),
                                                                    b.app2(int_op, al_t, bl_t),
                                                                );
                                                                b.id(i, b.app2(int_op, af, bf), rh)
                                                            };
                                                            let s0 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.var("t"),
                                                                        b.shift(n_ah, 0, 1),
                                                                        b.shift(n_al, 0, 1),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                npk,
                                                                pk,
                                                                epk,
                                                                base_npk,
                                                            );
                                                            let s1 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_al, 0, 1),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_ah,
                                                                ah,
                                                                eah,
                                                                s0,
                                                            );
                                                            let s2 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_al,
                                                                al,
                                                                eal,
                                                                s1,
                                                            );
                                                            let s3 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.shift(al, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_bh,
                                                                bh,
                                                                ebh,
                                                                s2,
                                                            );
                                                            b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.shift(al, 0, 1),
                                                                        b.shift(bh, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                n_bl,
                                                                bl,
                                                                ebl,
                                                                s3,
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
            },
        )
    };

    let int_and_split_pow2 = emit_int_split(arena, declarations, true)?;
    let int_or_split_pow2 = emit_int_split(arena, declarations, false)?;

    // int_sub_add_one : (x p : Int) -> Id Int (int_sub (int_add x int_one) p) (int_add (int_sub x p) int_one)
    let int_sub_add_one = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("p", i, |b| {
                    let x = b.var("x");
                    let p = b.var("p");
                    let one = b.c0(c.int_one);
                    b.id(
                        i,
                        b.app2(c.int_sub, b.app2(c.int_add, x, one), p),
                        b.app2(c.int_add, b.app2(c.int_sub, x, p), one),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("p", i, |b| {
                    let x = b.var("x");
                    let p = b.var("p");
                    let one = b.c0(c.int_one);
                    let neg_p = b.app1(c.int_neg, p);
                    let s0 = b.app2(c.int_sub, b.app2(c.int_add, x, one), p);
                    let one_negp = b.app2(c.int_add, one, neg_p);
                    let negp_one = b.app2(c.int_add, neg_p, one);
                    let s1 = b.app2(c.int_add, x, one_negp);
                    let s2 = b.app2(c.int_add, x, negp_one);
                    let s3 = b.app2(c.int_add, b.app2(c.int_sub, x, p), one);
                    let e01 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_p]);
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
                        one_negp,
                        negp_one,
                        b.app2(o.int_add_comm, one, neg_p),
                    );
                    let e23 = b.sym(i, s3, s2, b.apps(b.c0(o.int_add_assoc), &[x, neg_p, one]));
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    b.trans(i, s0, s2, s3, t1, e23)
                })
            })
        },
    )?;

    // nat_and_not_fuel_le_left : Π(f a y : Nat). NonNeg (nat_bit_op bool_and_not f a y) <= NonNeg a
    let nat_and_not_fuel_le_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, a),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, a),
                        )
                    })
                })
            });
            let z = b.lam("a", n, |b| {
                b.lam("_y", n, |b| {
                    let a = b.var("a");
                    let na = b.app1(c.int_nonneg, a);
                    b.ascribe(
                        b.app2(c.int_le, b.c0(c.int_zero), na),
                        b.pair(a, b.app1(o.int_add_zero_left, na)),
                    )
                })
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let a = b.var("a");
                            let y = b.var("y");
                            let la = b.app1(bw.nat_lsb, a);
                            let ly = b.app1(bw.nat_lsb, y);
                            let ha = b.app1(bw.nat_half, a);
                            let hy = b.app1(bw.nat_half, y);
                            let hi =
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, ha, hy]);
                            let h_hi = b.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg ha
                            let h_dbl = b.apps(b.c0(nat_le_double), &[hi, ha, h_hi]);
                            // bool_and_not tx ty: ty = 0 => tx, ty = 1 => 0
                            let cm_y = b.lam("ty", two, |b| {
                                let ty = b.var("ty");
                                let la1 = b.shift(la, 0, 1);
                                let hi1 = b.shift(hi, 0, 1);
                                let ha1 = b.shift(ha, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(
                                            bw.nat_bit_cons,
                                            b.app2(bw.bool_and_not, la1, ty),
                                            hi1,
                                        ),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la1, ha1)),
                                )
                            });
                            let b0 = {
                                let cm_a = b.lam("tx", two, |b| {
                                    let tx = b.var("tx");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let ha1 = b.shift(ha, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = b.apps(
                                    b.c0(nat_le_succ_mono),
                                    &[b.app1(c.nat_double, hi), b.app1(c.nat_double, ha), h_dbl],
                                );
                                b.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let b1 = {
                                let cm_a = b.lam("tx", two, |b| {
                                    let tx = b.var("tx");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let ha1 = b.shift(ha, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = b.apps(
                                    b.c0(o.int_le_trans),
                                    &[
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, ha)),
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, ha)),
                                        ),
                                        h_dbl,
                                        b.app1(nat_le_succ_self, b.app1(c.nat_double, ha)),
                                    ],
                                );
                                b.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let raw = b.case_two(cm_y, b0, b1, ly);
                            let eq_a = b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_bit_cons, la, ha),
                                a,
                                b.app1(nat_reconstruct, a),
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(
                                            bw.nat_bit_cons,
                                            b.app2(bw.bool_and_not, la, ly),
                                            hi,
                                        ),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la, ha)),
                                    b.app1(c.int_nonneg, a),
                                    eq_a,
                                    raw,
                                ],
                            )
                        })
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    // int_negsucc_le_of_nat_le : Π(m k : Nat). NonNeg m <= NonNeg k -> NegSucc k <= NegSucc m
    let int_negsucc_le_of_nat_le = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("m", n, |b| {
                b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, m), b.app1(c.int_nonneg, k)),
                        b.app2(c.int_le, b.app1(c.int_negsucc, k), b.app1(c.int_negsucc, m)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            b.lam("m", n, |b| {
                b.lam("k", n, |b| {
                    let h_ty = b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.var("m")),
                        b.app1(c.int_nonneg, b.var("k")),
                    );
                    b.lam("h", h_ty, |b| {
                        let m = b.var("m");
                        let k = b.var("k");
                        let h = b.var("h");
                        let sm = b.app1(c.nat_succ, m);
                        let sk = b.app1(c.nat_succ, k);
                        let h_succ = b.apps(b.c0(nat_le_succ_mono), &[m, k, h]);
                        let nsm = b.app1(c.int_nonneg, sm);
                        let nsk = b.app1(c.int_nonneg, sk);
                        let sub_le = b.apps(
                            b.c0(o.int_sub_monotone_antitone),
                            &[z, z, nsk, nsm, b.app1(o.int_le_refl, z), h_succ],
                        );
                        let neg_k = b.app1(c.int_negsucc, k);
                        let neg_m = b.app1(c.int_negsucc, m);
                        let sub_zk = b.app2(c.int_sub, z, nsk);
                        let sub_zm = b.app2(c.int_sub, z, nsm);
                        // int_sub z (NonNeg (S x)) = int_add z (NegSucc x)
                        let s1 = b.apps(
                            b.c0(o.int_le_subst_left),
                            &[
                                sub_zk,
                                neg_k,
                                sub_zm,
                                b.app1(o.int_add_zero_left, neg_k),
                                sub_le,
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[neg_k, sub_zm, neg_m, b.app1(o.int_add_zero_left, neg_m), s1],
                        )
                    })
                })
            })
        },
    )?;

    // int_and_nonneg_any_left : Π(a y : Int). 0 <= y -> 0 <= int_and a y
    let int_and_nonneg_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, z, b.app2(bw.int_and, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            b.app2(
                                c.int_le,
                                z,
                                b.app2(bw.int_and, b.var("t"), b.shift(nky, 0, 1)),
                            )
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and, na, ky1);
                            let nres = b.app1(c.int_nonneg, res);
                            b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            )
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and_not, ky1, na);
                            let nres = b.app1(c.int_nonneg, res);
                            b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            )
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                b.app2(
                                    c.int_le,
                                    z,
                                    b.app2(bw.int_and, b.shift(a, 0, 1), b.var("t")),
                                )
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_and_le_right_any_left : Π(a y : Int). 0 <= y -> int_and a y <= y
    let int_and_le_right_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, b.app2(bw.int_and, a, y), y),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            let nky1 = b.shift(nky, 0, 1);
                            b.app2(c.int_le, b.app2(bw.int_and, b.var("t"), nky1), nky1)
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            b.apps(
                                b.c0(nat_and_fuel_le_right),
                                &[b.app2(c.nat_add, na, ky1), na, ky1],
                            )
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            b.apps(
                                b.c0(nat_and_not_fuel_le_left),
                                &[b.app2(c.nat_add, ky1, na), ky1, na],
                            )
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                let t = b.var("t");
                                b.app2(c.int_le, b.app2(bw.int_and, b.shift(a, 0, 1), t), t)
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_or_ge_left_any_left : Π(a y : Int). 0 <= y -> a <= int_or a y
    let int_or_ge_left_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, a, b.app2(bw.int_or, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            let t = b.var("t");
                            b.app2(c.int_le, t, b.app2(bw.int_or, t, b.shift(nky, 0, 1)))
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let nna = b.app1(c.int_nonneg, na);
                            let nky1 = b.shift(nky, 0, 1);
                            let ky1 = b.shift(ky, 0, 1);
                            let h_na = b.ascribe(
                                b.app2(c.int_le, z, nna),
                                b.pair(na, b.app1(o.int_add_zero_left, nna)),
                            );
                            let h_ky = b.ascribe(
                                b.app2(c.int_le, z, nky1),
                                b.pair(ky1, b.app1(o.int_add_zero_left, nky1)),
                            );
                            b.apps(b.c0(int_or_ge_left), &[nna, nky1, h_na, h_ky])
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and_not, na, ky1);
                            let le_na = b.apps(
                                b.c0(nat_and_not_fuel_le_left),
                                &[b.app2(c.nat_add, na, ky1), na, ky1],
                            );
                            b.apps(b.c0(int_negsucc_le_of_nat_le), &[res, na, le_na])
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                let a1 = b.shift(a, 0, 1);
                                b.app2(c.int_le, a1, b.app2(bw.int_or, a1, b.var("t")))
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_or_neg_le_neg_one : Π(a y : Int). a < 0 -> 0 <= y -> int_or a y <= int_neg int_one
    let int_or_neg_le_neg_one = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let neg1 = b.app1(c.int_neg, b.c0(c.int_one));
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_lt, a, z),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, b.app2(bw.int_or, a, y), neg1),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let nz = b.c0(c.nat_zero);
            let neg1 = b.app1(c.int_neg, b.c0(c.int_one));
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_lt, b.var("a"), z);
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ky = b.fst(hy);
                            let nky = b.app1(c.int_nonneg, ky);
                            let ey = b.trans(
                                i,
                                nky,
                                b.app2(c.int_add, z, nky),
                                y,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nky),
                                    nky,
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let motive = b.lam("t", i, |b| {
                                let t = b.var("t");
                                b.arrow(
                                    b.app2(c.int_lt, t, z),
                                    b.app2(
                                        c.int_le,
                                        b.app2(bw.int_or, t, b.shift(nky, 0, 1)),
                                        neg1,
                                    ),
                                )
                            });
                            let b_nn = b.lam("na", n, |b| {
                                let na = b.var("na");
                                let nna = b.app1(c.int_nonneg, na);
                                let lt_ty = b.app2(c.int_lt, nna, z);
                                b.lam("hlt", lt_ty, |b| {
                                    let na1 = b.var("na");
                                    let nna1 = b.app1(c.int_nonneg, na1);
                                    let hlt = b.var("hlt");
                                    let z_le_na = b.ascribe(
                                        b.app2(c.int_le, z, nna1),
                                        b.pair(na1, b.app1(o.int_add_zero_left, nna1)),
                                    );
                                    let z_lt_z = b
                                        .apps(b.c0(o.int_le_lt_trans), &[z, nna1, z, z_le_na, hlt]);
                                    let absurd = b.apps(b.c0(o.int_lt_irrefl), &[z, z_lt_z]);
                                    let nky2 = b.shift(nky, 0, 2);
                                    let goal_ty =
                                        b.app2(c.int_le, b.app2(bw.int_or, nna1, nky2), neg1);
                                    b.empty_elim(goal_ty, absurd)
                                })
                            });
                            let b_ns = b.lam("na", n, |b| {
                                let na = b.var("na");
                                let lt_ty = b.app2(c.int_lt, b.app1(c.int_negsucc, na), z);
                                b.lam("_hlt", lt_ty, |b| {
                                    let na1 = b.var("na");
                                    let ky2 = b.shift(ky, 0, 2);
                                    let res = b.app2(bw.nat_and_not, na1, ky2);
                                    let nres = b.app1(c.int_nonneg, res);
                                    let z_le_res = b.ascribe(
                                        b.app2(c.int_le, z, nres),
                                        b.pair(res, b.app1(o.int_add_zero_left, nres)),
                                    );
                                    b.apps(b.c0(int_negsucc_le_of_nat_le), &[nz, res, z_le_res])
                                })
                            });
                            let at_nky = b.apps(b.apps(irec, &[motive, b_nn, b_ns, a]), &[ha]);
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    b.app2(
                                        c.int_le,
                                        b.app2(bw.int_or, b.shift(a, 0, 1), b.var("t")),
                                        neg1,
                                    )
                                }),
                                nky,
                                y,
                                ey,
                                at_nky,
                            )
                        })
                    })
                })
            })
        },
    )?;

    // int_or_lt_pow2_any_left :
    //     Π(k : Nat) (a y : Int). a < nat_pow2 k -> 0 <= y -> y < nat_pow2 k -> int_or a y < nat_pow2 k
    let int_or_lt_pow2_any_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("k", n, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(p.nat_pow2, k);
                        b.arrow(
                            b.app2(c.int_lt, a, pk),
                            b.arrow(
                                b.app2(c.int_le, z, y),
                                b.arrow(
                                    b.app2(c.int_lt, y, pk),
                                    b.app2(c.int_lt, b.app2(bw.int_or, a, y), pk),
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
            let z = b.c0(c.int_zero);
            let one = b.c0(c.int_one);
            let neg1 = b.app1(c.int_neg, one);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("k", n, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let pk = b.app1(p.nat_pow2, b.var("k"));
                        let lta_ty = b.app2(c.int_lt, b.var("a"), pk);
                        b.lam("lta", lta_ty, |b| {
                            let hy_ty = b.app2(c.int_le, z, b.var("y"));
                            b.lam("hy", hy_ty, |b| {
                                let pk2 = b.app1(p.nat_pow2, b.var("k"));
                                let lty_ty = b.app2(c.int_lt, b.var("y"), pk2);
                                b.lam("lty", lty_ty, |b| {
                                    let k = b.var("k");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let lta = b.var("lta");
                                    let hy = b.var("hy");
                                    let lty = b.var("lty");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let motive = b.lam("t", i, |b| {
                                        let t = b.var("t");
                                        let pk1 = b.shift(pk, 0, 1);
                                        let y1 = b.shift(y, 0, 1);
                                        b.arrow(
                                            b.app2(c.int_lt, t, pk1),
                                            b.app2(c.int_lt, b.app2(bw.int_or, t, y1), pk1),
                                        )
                                    });
                                    let b_nn = b.lam("na", n, |b| {
                                        let na = b.var("na");
                                        let nna = b.app1(c.int_nonneg, na);
                                        let pk1 = b.shift(pk, 0, 1);
                                        let h_ty = b.app2(c.int_lt, nna, pk1);
                                        b.lam("hlta", h_ty, |b| {
                                            let na1 = b.var("na");
                                            let nna1 = b.app1(c.int_nonneg, na1);
                                            let hlta = b.var("hlta");
                                            let k2 = b.shift(k, 0, 2);
                                            let y2 = b.shift(y, 0, 2);
                                            let hy2 = b.shift(hy, 0, 2);
                                            let lty2 = b.shift(lty, 0, 2);
                                            let z_le_na = b.ascribe(
                                                b.app2(c.int_le, z, nna1),
                                                b.pair(na1, b.app1(o.int_add_zero_left, nna1)),
                                            );
                                            b.apps(
                                                b.c0(int_or_lt_pow2),
                                                &[k2, nna1, y2, z_le_na, hlta, hy2, lty2],
                                            )
                                        })
                                    });
                                    let b_ns = b.lam("na", n, |b| {
                                        let na = b.var("na");
                                        let nsa = b.app1(c.int_negsucc, na);
                                        let pk1 = b.shift(pk, 0, 1);
                                        let h_ty = b.app2(c.int_lt, nsa, pk1);
                                        b.lam("_hlta", h_ty, |b| {
                                            let na1 = b.var("na");
                                            let nsa1 = b.app1(c.int_negsucc, na1);
                                            let k2 = b.shift(k, 0, 2);
                                            let y2 = b.shift(y, 0, 2);
                                            let hy2 = b.shift(hy, 0, 2);
                                            let pk2 = b.shift(pk, 0, 2);
                                            // NegSucc na1 < 0: 0 < NonNeg (S na1), negate order => NegSucc na1 < 0
                                            let sna = b.app1(c.nat_succ, na1);
                                            let nna1 = b.app1(c.int_nonneg, na1);
                                            let nsna = b.app1(c.int_nonneg, sna);
                                            let z_lt_sna = b.ascribe(
                                                b.app2(c.int_lt, z, nsna),
                                                b.pair(na1, b.app2(o.int_add_comm, one, nna1)),
                                            );
                                            let raw_lt = b.apps(
                                                b.c0(o.int_negate_order),
                                                &[z, nsna, z_lt_sna],
                                            );
                                            let nsa_lt_z = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    nsa1,
                                                    b.app1(c.int_neg, z),
                                                    z,
                                                    b.c0(o.int_negate_zero),
                                                    raw_lt,
                                                ],
                                            );
                                            let or_le_neg1 = b.apps(
                                                b.c0(int_or_neg_le_neg_one),
                                                &[nsa1, y2, nsa_lt_z, hy2],
                                            );
                                            // -1 < 0: 0 < 1, negate order => -1 < 0
                                            let nz = b.c0(c.nat_zero);
                                            let z_lt_one = b.ascribe(
                                                b.app2(c.int_lt, z, one),
                                                b.pair(nz, b.refl(i, one)),
                                            );
                                            let raw_neg1 = b.apps(
                                                b.c0(o.int_negate_order),
                                                &[z, one, z_lt_one],
                                            );
                                            let neg1_lt_z = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    neg1,
                                                    b.app1(c.int_neg, z),
                                                    z,
                                                    b.c0(o.int_negate_zero),
                                                    raw_neg1,
                                                ],
                                            );
                                            let or_t = b.app2(bw.int_or, nsa1, y2);
                                            let or_lt_z = b.apps(
                                                b.c0(o.int_le_lt_trans),
                                                &[or_t, neg1, z, or_le_neg1, neg1_lt_z],
                                            );
                                            let z_le_pk = b.app1(p.nat_pow2_nonneg, k2);
                                            b.apps(
                                                b.c0(o.int_lt_le_trans),
                                                &[or_t, z, pk2, or_lt_z, z_le_pk],
                                            )
                                        })
                                    });
                                    b.apps(b.apps(irec, &[motive, b_nn, b_ns, a]), &[lta])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerBitwiseLaws {
        int_and_comm,
        int_or_comm,
        int_and_zero_left,
        int_and_zero_right,
        int_or_zero_left,
        int_or_zero_right,
        int_double_nonneg,
        int_odd_nonneg,
        int_pow2_step,
        int_mul_pow2_zero,
        int_mul_pow2_step,
        int_and_double_double,
        int_and_double_odd,
        int_and_odd_double,
        int_and_odd_odd,
        int_or_double_double,
        int_or_double_odd,
        int_or_odd_double,
        int_or_odd_odd,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_left,
        int_or_ge_right,
        int_or_lt_pow2,
        int_and_nonneg_any_left,
        int_and_le_right_any_left,
        int_or_ge_left_any_left,
        int_or_neg_le_neg_one,
        int_or_lt_pow2_any_left,
        int_and_split_pow2,
        int_or_split_pow2,
        int_sub_add_one,
        int_sub_add_cancel_right: ba.int_sub_add_cancel_right,
        int_succ_double: ba.int_succ_double,
        int_succ_odd: ba.int_succ_odd,
        int_add_dd: ba.int_add_dd,
        int_add_do: ba.int_add_do,
        int_add_od: ba.int_add_od,
        int_add_oo: ba.int_add_oo,
    })
}
