// Emits `2^k` block-splitting theorems (`int_and_split_pow2`, `int_or_split_pow2`) and
// signed-left range bounds, assembling the complete `IntegerBitwiseLaws` bundle.

use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::order_pow2::OrderPow2Laws;
use super::*;

pub(super) fn emit_split_signed_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    binary_add_laws: IntegerBinaryAddLaws,
    nat_bit_lemmas: &NatBitLemmas,
    comm_zero_laws: &CommZeroLaws,
    order_pow2_laws: &OrderPow2Laws,
) -> Option<IntegerBitwiseLaws> {
    let NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_eq_zero_of_le_zero,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
        ..
    } = *nat_bit_lemmas;
    let CommZeroLaws {
        nat_add_comm,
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
    } = *comm_zero_laws;
    let OrderPow2Laws {
        nat_le_double,
        nat_and_fuel_le_right,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_right,
        int_or_ge_left,
        nat_half_lt_of_lt_double,
        nat_pow2_nat,
        nonneg_nat_pow2_nat,
        int_or_lt_pow2,
    } = *order_pow2_laws;
    // 34. Helpers for block splitting:
    //     nat_mul_double_right : Π(a y : Nat). Id Nat (nat_mul a (nat_double y)) (nat_double (nat_mul a y))
    //     nat_add_double_bit_cons : Π(x : Nat) (bit : Two) (y : Nat).
    //       Id Nat (nat_add (nat_double x) (bit_cons bit y)) (bit_cons bit (nat_add x y))
    //     nat_mul_one_right : Π(a : Nat). Id Nat (nat_mul a (S 0)) a
    //     nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_mul_double_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.id(
                        nat_type,
                        builder.app2(
                            core.nat_mul,
                            left_term,
                            builder.app1(core.nat_double, right_term),
                        ),
                        builder.app1(
                            core.nat_double,
                            builder.app2(core.nat_mul, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_nonneg, left_term);
                    let ny = builder.app1(core.int_nonneg, right_term);
                    let dy = builder.app1(core.nat_double, right_term);
                    let ndy = builder.app1(core.int_nonneg, dy);
                    let lhs_n = builder.app2(core.nat_mul, left_term, dy);
                    let rhs_n = builder.app1(
                        core.nat_double,
                        builder.app2(core.nat_mul, left_term, right_term),
                    );
                    let e1 = builder.sym(
                        int_type,
                        builder.app2(core.int_mul, na, ndy),
                        builder.app1(core.int_nonneg, lhs_n),
                        builder.app2(mul_laws.int_mul_nonneg_nat, left_term, dy),
                    );
                    let e2 = builder.app2(mul_laws.int_mul_comm, na, ndy);
                    let e3 = builder.app2(mul_laws.int_double_mul, ny, na);
                    let e4 = builder.cong(
                        int_type,
                        int_type,
                        builder.c0(core.int_double),
                        builder.app2(core.int_mul, ny, na),
                        builder.app2(core.int_mul, na, ny),
                        builder.app2(mul_laws.int_mul_comm, ny, na),
                    );
                    let e5 = builder.cong(
                        int_type,
                        int_type,
                        builder.c0(core.int_double),
                        builder.app2(core.int_mul, na, ny),
                        builder.app1(
                            core.int_nonneg,
                            builder.app2(core.nat_mul, left_term, right_term),
                        ),
                        builder.app2(mul_laws.int_mul_nonneg_nat, left_term, right_term),
                    );
                    let t1 = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, lhs_n),
                        builder.app2(core.int_mul, na, ndy),
                        builder.app2(core.int_mul, ndy, na),
                        e1,
                        e2,
                    );
                    let t2 = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, lhs_n),
                        builder.app2(core.int_mul, ndy, na),
                        builder.app1(core.int_double, builder.app2(core.int_mul, ny, na)),
                        t1,
                        e3,
                    );
                    let t3 = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, lhs_n),
                        builder.app1(core.int_double, builder.app2(core.int_mul, ny, na)),
                        builder.app1(core.int_double, builder.app2(core.int_mul, na, ny)),
                        t2,
                        e4,
                    );
                    let eq_i = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, lhs_n),
                        builder.app1(core.int_double, builder.app2(core.int_mul, na, ny)),
                        builder.app1(core.int_nonneg, rhs_n),
                        t3,
                        e5,
                    );
                    builder.apps(builder.c0(int_nonneg_inj), &[lhs_n, rhs_n, eq_i])
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let nat_add_double_bit_cons = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("x", nat_type, |builder| {
                builder.pi("bit", two, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let value_term = builder.var("x");
                        let bit = builder.var("bit");
                        let right_term = builder.var("y");
                        builder.id(
                            nat_type,
                            builder.app2(
                                core.nat_add,
                                builder.app1(core.nat_double, value_term),
                                builder.app2(bitwise_ops.nat_bit_cons, bit, right_term),
                            ),
                            builder.app2(bitwise_ops.nat_bit_cons, bit, builder.app2(core.nat_add, value_term, right_term)),
                        )
                    })
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("x", nat_type, |builder| {
                builder.pi("bit", two, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let value_term = builder.var("x");
                        let bit = builder.var("bit");
                        let right_term = builder.var("y");
                        builder.id(
                            nat_type,
                            builder.app2(
                                core.nat_add,
                                builder.app1(core.nat_double, value_term),
                                builder.app2(bitwise_ops.nat_bit_cons, bit, right_term),
                            ),
                            builder.app2(bitwise_ops.nat_bit_cons, bit, builder.app2(core.nat_add, value_term, right_term)),
                        )
                    })
                })
            });
            let zero_case = builder.lam("bit", two, |builder| {
                builder.lam("y", nat_type, |builder| {
                    builder.refl(nat_type, builder.app2(bitwise_ops.nat_bit_cons, builder.var("bit"), builder.var("y")))
                })
            });
            let succ_case = builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                let ih_ty = builder.apps(motive, &[value_term]);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("bit", two, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let value_term = builder.var("x");
                            let ih = builder.var("ih");
                            let bit = builder.var("bit");
                            let right_term = builder.var("y");
                            let ss = builder.lam("t", nat_type, |builder| {
                                builder.app1(core.nat_succ, builder.app1(core.nat_succ, builder.var("t")))
                            });
                            let e_ss = builder.cong(
                                nat_type,
                                nat_type,
                                ss,
                                builder.app2(
                                    core.nat_add,
                                    builder.app1(core.nat_double, value_term),
                                    builder.app2(bitwise_ops.nat_bit_cons, bit, right_term),
                                ),
                                builder.app2(bitwise_ops.nat_bit_cons, bit, builder.app2(core.nat_add, value_term, right_term)),
                                builder.apps(ih, &[bit, right_term]),
                            );
                            // Show S (S (bit_cons bit q)) = bit_cons bit (S q) by CaseTwo on bit!
                            let sum_term = builder.app2(core.nat_add, value_term, right_term);
                            let cm = builder.lam("t", two, |builder| {
                                let target_term = builder.var("t");
                                let q1 = builder.shift(sum_term, 0, 1);
                                builder.id(
                                    nat_type,
                                    builder.app1(
                                        core.nat_succ,
                                        builder.app1(core.nat_succ, builder.app2(bitwise_ops.nat_bit_cons, target_term, q1)),
                                    ),
                                    builder.app2(bitwise_ops.nat_bit_cons, target_term, builder.app1(core.nat_succ, q1)),
                                )
                            });
                            let e_bit = builder.case_two(
                                cm,
                                builder.refl(
                                    nat_type,
                                    builder.app1(core.nat_succ, builder.app1(core.nat_succ, builder.app1(core.nat_double, sum_term))),
                                ),
                                builder.refl(
                                    nat_type,
                                    builder.app1(
                                        core.nat_succ,
                                        builder.app1(
                                            core.nat_succ,
                                            builder.app1(core.nat_succ, builder.app1(core.nat_double, sum_term)),
                                        ),
                                    ),
                                ),
                                bit,
                            );
                            builder.trans(
                                nat_type,
                                builder.app2(
                                    core.nat_add,
                                    builder.app1(core.nat_double, builder.app1(core.nat_succ, value_term)),
                                    builder.app2(bitwise_ops.nat_bit_cons, bit, right_term),
                                ),
                                builder.app1(
                                    core.nat_succ,
                                    builder.app1(core.nat_succ, builder.app2(bitwise_ops.nat_bit_cons, bit, sum_term)),
                                ),
                                builder.app2(bitwise_ops.nat_bit_cons, bit, builder.app1(core.nat_succ, sum_term)),
                                e_ss,
                                e_bit,
                            )
                        })
                    })
                })
            });
            builder.lam("x", nat_type, |builder| builder.apps(nrec, &[motive, zero_case, succ_case, builder.var("x")]))
        },
    )?;

    let nat_mul_one_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app2(core.nat_mul, left_term, one_n),
                    left_term,
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let na = builder.app1(core.int_nonneg, left_term);
                let a1 = builder.app2(core.nat_mul, left_term, one_n);
                let eq_i = builder.trans(
                    int_type,
                    builder.app1(core.int_nonneg, a1),
                    builder.app2(core.int_mul, na, builder.c0(core.int_one)),
                    na,
                    builder.sym(
                        int_type,
                        builder.app2(core.int_mul, na, builder.c0(core.int_one)),
                        builder.app1(core.int_nonneg, a1),
                        builder.app2(mul_laws.int_mul_nonneg_nat, left_term, one_n),
                    ),
                    builder.app1(mul_laws.int_mul_one_right, na),
                );
                builder.apps(builder.c0(int_nonneg_inj), &[a1, left_term, eq_i])
            })
        },
    )?;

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
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(nat_add_comm, left_term, builder.c0(core.nat_zero))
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
    #[rustfmt::skip]
    let nat_bit_op_split_pow2 = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.pi("_h00", h00_ty, |builder| {
                    builder.pi("k", nat_type, |builder| {
                        builder.pi("ah", nat_type, |builder| {
                            builder.pi("al", nat_type, |builder| {
                                builder.pi("bh", nat_type, |builder| {
                                    builder.pi("bl", nat_type, |builder| {
                                        let operation = builder.var("op");
                                        let exponent_term = builder.var("k");
                                        let ah = builder.var("ah");
                                        let al = builder.var("al");
                                        let bh = builder.var("bh");
                                        let bl = builder.var("bl");
                                        let pk = builder.app1(nat_pow2_nat, exponent_term);
                                        let npk = builder.app1(core.int_nonneg, pk);
                                        let a_full =
                                            builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, pk), al);
                                        let b_full =
                                            builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, pk), bl);
                                        let hi_op = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[operation, builder.app2(core.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[operation, builder.app2(core.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[
                                                operation,
                                                builder.app2(core.nat_add, a_full, b_full),
                                                a_full,
                                                b_full,
                                            ],
                                        );
                                        let rhs =
                                            builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_op, pk), lo_op);
                                        builder.arrow(
                                            builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.app1(core.nat_succ, al)),
                                                npk,
                                            ),
                                            builder.arrow(
                                                builder.app2(
                                                    core.int_le,
                                                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, bl)),
                                                    npk,
                                                ),
                                                builder.id(nat_type, lhs, rhs),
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
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let nz = builder.c0(core.nat_zero);
            let one_n = builder.app1(core.nat_succ, nz);
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.lam("h00", h00_ty, |builder| {
                    let operation = builder.var("op");
                    let motive = builder.lam("k", nat_type, |builder| {
                        let op1 = builder.shift(operation, 0, 1);
                        builder.pi("ah", nat_type, |builder| {
                            builder.pi("al", nat_type, |builder| {
                                builder.pi("bh", nat_type, |builder| {
                                    builder.pi("bl", nat_type, |builder| {
                                        let op5 = builder.shift(op1, 0, 4);
                                        let exponent_term = builder.var("k");
                                        let ah = builder.var("ah");
                                        let al = builder.var("al");
                                        let bh = builder.var("bh");
                                        let bl = builder.var("bl");
                                        let pk = builder.app1(nat_pow2_nat, exponent_term);
                                        let npk = builder.app1(core.int_nonneg, pk);
                                        let a_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, pk), al);
                                        let b_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, pk), bl);
                                        let hi_op = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[op5, builder.app2(core.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[op5, builder.app2(core.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[op5, builder.app2(core.nat_add, a_full, b_full), a_full, b_full],
                                        );
                                        let rhs = builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_op, pk), lo_op);
                                        builder.arrow(
                                            builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.app1(core.nat_succ, al)),
                                                npk,
                                            ),
                                            builder.arrow(
                                                builder.app2(
                                                    core.int_le,
                                                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, bl)),
                                                    npk,
                                                ),
                                                builder.id(nat_type, lhs, rhs),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    });
                    // Base k = 0: al = 0, bl = 0, a_full = ah*1 + 0 = ah, b_full = bh*1 + 0 = bh, rhs = hi_op*1 + 0 = hi_op
                    let z_case = builder.lam("ah", nat_type, |builder| {
                        builder.lam("al", nat_type, |builder| {
                            builder.lam("bh", nat_type, |builder| {
                                builder.lam("bl", nat_type, |builder| {
                                    let one_i = builder.c0(core.int_one);
                                    let hal_ty = builder.app2(
                                        core.int_le,
                                        builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("al"))),
                                        one_i,
                                    );
                                    builder.lam("hal", hal_ty, |builder| {
                                        let hbl_ty = builder.app2(
                                            core.int_le,
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("bl"))),
                                            one_i,
                                        );
                                        builder.lam("hbl", hbl_ty, |builder| {
                                                    let operation = builder.var("op");
                                                    let ah = builder.var("ah");
                                                    let al = builder.var("al");
                                                    let bh = builder.var("bh");
                                                    let bl = builder.var("bl");
                                                    let hal = builder.var("hal");
                                                    let hbl = builder.var("hbl");
                                                    let al0 = builder.apps(
                                                        builder.c0(nat_eq_zero_of_le_zero),
                                                        &[al, builder.apps(builder.c0(nat_le_pred_of_succ), &[al, nz, hal])],
                                                    );
                                                    let bl0 = builder.apps(
                                                        builder.c0(nat_eq_zero_of_le_zero),
                                                        &[bl, builder.apps(builder.c0(nat_le_pred_of_succ), &[bl, nz, hbl])],
                                                    );
                                                    let a_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, one_n), al);
                                                    let b_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, one_n), bl);
                                                    let e_af = {
                                                        let s1 = builder.cong(
                                                            nat_type,
                                                            nat_type,
                                                            builder.lam("t", nat_type, |builder| {
                                                                builder.app2(
                                                                    core.nat_add,
                                                                    builder.app2(core.nat_mul, builder.shift(ah, 0, 1), one_n),
                                                                    builder.var("t"),
                                                                )
                                                            }),
                                                            al,
                                                            nz,
                                                            al0,
                                                        );
                                                        let s2 = builder.app1(nat_add_zero_right, builder.app2(core.nat_mul, ah, one_n));
                                                        let s3 = builder.app1(nat_mul_one_right, ah);
                                                        let t1 = builder.trans(
                                                            nat_type,
                                                            a_full,
                                                            builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, one_n), nz),
                                                            builder.app2(core.nat_mul, ah, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        builder.trans(nat_type, a_full, builder.app2(core.nat_mul, ah, one_n), ah, t1, s3)
                                                    };
                                                    let e_bf = {
                                                        let s1 = builder.cong(
                                                            nat_type,
                                                            nat_type,
                                                            builder.lam("t", nat_type, |builder| {
                                                                builder.app2(
                                                                    core.nat_add,
                                                                    builder.app2(core.nat_mul, builder.shift(bh, 0, 1), one_n),
                                                                    builder.var("t"),
                                                                )
                                                            }),
                                                            bl,
                                                            nz,
                                                            bl0,
                                                        );
                                                        let s2 = builder.app1(nat_add_zero_right, builder.app2(core.nat_mul, bh, one_n));
                                                        let s3 = builder.app1(nat_mul_one_right, bh);
                                                        let t1 = builder.trans(
                                                            nat_type,
                                                            b_full,
                                                            builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, one_n), nz),
                                                            builder.app2(core.nat_mul, bh, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        builder.trans(nat_type, b_full, builder.app2(core.nat_mul, bh, one_n), bh, t1, s3)
                                                    };
                                                    let hi_op = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, builder.app2(core.nat_add, ah, bh), ah, bh],
                                                    );
                                                    let lo_op = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, builder.app2(core.nat_add, al, bl), al, bl],
                                                    );
                                                    let lhs = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, builder.app2(core.nat_add, a_full, b_full), a_full, b_full],
                                                    );
                                                    let mid_l = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, builder.app2(core.nat_add, ah, b_full), ah, b_full],
                                                    );
                                                    let e_l1 = builder.cong(
                                                        nat_type,
                                                        nat_type,
                                                        builder.lam("t", nat_type, |builder| {
                                                            let op1 = builder.shift(operation, 0, 1);
                                                            let bf1 = builder.shift(b_full, 0, 1);
                                                            let target_term = builder.var("t");
                                                            builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[op1, builder.app2(core.nat_add, target_term, bf1), target_term, bf1],
                                                            )
                                                        }),
                                                        a_full,
                                                        ah,
                                                        e_af,
                                                    );
                                                    let e_l2 = builder.cong(
                                                        nat_type,
                                                        nat_type,
                                                        builder.lam("t", nat_type, |builder| {
                                                            let op1 = builder.shift(operation, 0, 1);
                                                            let ah1 = builder.shift(ah, 0, 1);
                                                            let target_term = builder.var("t");
                                                            builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[op1, builder.app2(core.nat_add, ah1, target_term), ah1, target_term],
                                                            )
                                                        }),
                                                        b_full,
                                                        bh,
                                                        e_bf,
                                                    );
                                                    let e_lhs = builder.trans(nat_type, lhs, mid_l, hi_op, e_l1, e_l2);
                                                    // lo_op = 0
                                                    let e_lo1 = builder.cong(
                                                        nat_type,
                                                        nat_type,
                                                        builder.lam("t", nat_type, |builder| {
                                                            let op1 = builder.shift(operation, 0, 1);
                                                            let bl1 = builder.shift(bl, 0, 1);
                                                            let target_term = builder.var("t");
                                                            builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[op1, builder.app2(core.nat_add, target_term, bl1), target_term, bl1],
                                                            )
                                                        }),
                                                        al,
                                                        nz,
                                                        al0,
                                                    );
                                                    let e_lo2 = builder.cong(
                                                        nat_type,
                                                        nat_type,
                                                        builder.lam("t", nat_type, |builder| {
                                                            let op1 = builder.shift(operation, 0, 1);
                                                            let target_term = builder.var("t");
                                                            builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[op1, builder.app2(core.nat_add, nz, target_term), nz, target_term],
                                                            )
                                                        }),
                                                        bl,
                                                        nz,
                                                        bl0,
                                                    );
                                                    let e_lo = builder.trans(
                                                        nat_type,
                                                        lo_op,
                                                        builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, builder.app2(core.nat_add, nz, bl), nz, bl]),
                                                        nz,
                                                        e_lo1,
                                                        e_lo2,
                                                    );
                                                    let rhs = builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_op, one_n), lo_op);
                                                    let e_r1 = builder.cong(
                                                        nat_type,
                                                        nat_type,
                                                        builder.lam("t", nat_type, |builder| {
                                                            builder.app2(
                                                                core.nat_add,
                                                                builder.app2(core.nat_mul, builder.shift(hi_op, 0, 1), one_n),
                                                                builder.var("t"),
                                                            )
                                                        }),
                                                        lo_op,
                                                        nz,
                                                        e_lo,
                                                    );
                                                    let e_r2 = builder.app1(nat_add_zero_right, builder.app2(core.nat_mul, hi_op, one_n));
                                                    let e_r3 = builder.app1(nat_mul_one_right, hi_op);
                                                    let e_r12 = builder.trans(
                                                        nat_type,
                                                        rhs,
                                                        builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_op, one_n), nz),
                                                        builder.app2(core.nat_mul, hi_op, one_n),
                                                        e_r1,
                                                        e_r2,
                                                    );
                                                    let e_rhs = builder.trans(nat_type, rhs, builder.app2(core.nat_mul, hi_op, one_n), hi_op, e_r12, e_r3);
                                                    builder.trans(nat_type, lhs, hi_op, rhs, e_lhs, builder.sym(nat_type, rhs, hi_op, e_rhs))
                                                },
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    });
                    // Step k = S k': 6-step bit_cons rewrite!
                    let s_case = builder.lam("k", nat_type, |builder| {
                        let exponent_term = builder.var("k");
                        let ih_ty = builder.apps(builder.shift(motive, 0, 1), &[exponent_term]);
                        builder.lam("ih", ih_ty, |builder| {
                            builder.lam("ah", nat_type, |builder| {
                                builder.lam("al", nat_type, |builder| {
                                    builder.lam("bh", nat_type, |builder| {
                                        builder.lam("bl", nat_type, |builder| {
                                            let hal_ty = builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("al"))),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(core.nat_double, builder.app1(nat_pow2_nat, builder.var("k"))),
                                                ),
                                            );
                                            builder.lam("hal", hal_ty, |builder| {
                                                let hbl_ty = builder.app2(
                                                    core.int_le,
                                                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("bl"))),
                                                    builder.app1(
                                                        core.int_nonneg,
                                                        builder.app1(core.nat_double, builder.app1(nat_pow2_nat, builder.var("k"))),
                                                    ),
                                                );
                                                builder.lam("hbl", hbl_ty, |builder| {
                                                            let operation = builder.var("op");
                                                            let h00 = builder.var("h00");
                                                            let exponent_term = builder.var("k");
                                                            let ih = builder.var("ih");
                                                            let ah = builder.var("ah");
                                                            let al = builder.var("al");
                                                            let bh = builder.var("bh");
                                                            let bl = builder.var("bl");
                                                            let hal = builder.var("hal");
                                                            let hbl = builder.var("hbl");
                                                            let pk = builder.app1(nat_pow2_nat, exponent_term);
                                                            let dpk = builder.app1(core.nat_double, pk);
                                                            let hal_n = builder.app1(bitwise_ops.nat_half, al);
                                                            let lal = builder.app1(bitwise_ops.nat_lsb, al);
                                                            let hbl_n = builder.app1(bitwise_ops.nat_half, bl);
                                                            let lbl = builder.app1(bitwise_ops.nat_lsb, bl);
                                                            let qa = builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, pk), hal_n);
                                                            let qb = builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, pk), hbl_n);
                                                            let a_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, ah, dpk), al);
                                                            let b_full = builder.app2(core.nat_add, builder.app2(core.nat_mul, bh, dpk), bl);
                                                            let ca = builder.app2(bitwise_ops.nat_bit_cons, lal, qa);
                                                            let cb = builder.app2(bitwise_ops.nat_bit_cons, lbl, qb);
                                                            // Helper: ah * (2*pk) + al = bit_cons lal (ah*pk + half al)
                                                            let decompose = |hi_v: TermHandle,
                                                                             lo_v: TermHandle,
                                                                             l_v: TermHandle,
                                                                             h_v: TermHandle| {
                                                                let mul_dpk = builder.app2(core.nat_mul, hi_v, dpk);
                                                                let d_mul_pk = builder.app1(core.nat_double, builder.app2(core.nat_mul, hi_v, pk));
                                                                let full = builder.app2(core.nat_add, mul_dpk, lo_v);
                                                                let m1 = builder.app2(core.nat_add, d_mul_pk, lo_v);
                                                                let recon = builder.app2(bitwise_ops.nat_bit_cons, l_v, h_v);
                                                                let m2 = builder.app2(core.nat_add, d_mul_pk, recon);
                                                                let sum_term = builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_v, pk), h_v);
                                                                let end = builder.app2(bitwise_ops.nat_bit_cons, l_v, sum_term);
                                                                let e1 = builder.cong(
                                                                    nat_type,
                                                                    nat_type,
                                                                    builder.lam("t", nat_type, |builder| {
                                                                        builder.app2(core.nat_add, builder.var("t"), builder.shift(lo_v, 0, 1))
                                                                    }),
                                                                    mul_dpk,
                                                                    d_mul_pk,
                                                                    builder.app2(nat_mul_double_right, hi_v, pk),
                                                                );
                                                                let e2 = builder.cong(
                                                                    nat_type,
                                                                    nat_type,
                                                                    builder.lam("t", nat_type, |builder| {
                                                                        builder.app2(core.nat_add, builder.shift(d_mul_pk, 0, 1), builder.var("t"))
                                                                    }),
                                                                    lo_v,
                                                                    recon,
                                                                    builder.sym(nat_type, recon, lo_v, builder.app1(nat_reconstruct, lo_v)),
                                                                );
                                                                let e3 = builder.apps(
                                                                    builder.c0(nat_add_double_bit_cons),
                                                                    &[builder.app2(core.nat_mul, hi_v, pk), l_v, h_v],
                                                                );
                                                                let e12 = builder.trans(nat_type, full, m1, m2, e1, e2);
                                                                builder.trans(nat_type, full, m2, end, e12, e3)
                                                            };
                                                            let e_a = decompose(ah, al, lal, hal_n);
                                                            let e_b = decompose(bh, bl, lbl, hbl_n);
                                                            let lhs = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, a_full, b_full), a_full, b_full],
                                                            );
                                                            let s1 = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, ca, b_full), ca, b_full],
                                                            );
                                                            let s2 = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, ca, cb), ca, cb],
                                                            );
                                                            let bit = builder.apps(operation, &[lal, lbl]);
                                                            let op_q = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, qa, qb), qa, qb],
                                                            );
                                                            let s3 = builder.app2(bitwise_ops.nat_bit_cons, bit, op_q);
                                                            let hi_op = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, ah, bh), ah, bh],
                                                            );
                                                            let lo_half_op = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, hal_n, hbl_n), hal_n, hbl_n],
                                                            );
                                                            let lo_op = builder.apps(
                                                                builder.c0(bitwise_ops.nat_bit_op),
                                                                &[operation, builder.app2(core.nat_add, al, bl), al, bl],
                                                            );
                                                            let q_split = builder.app2(
                                                                core.nat_add,
                                                                builder.app2(core.nat_mul, hi_op, pk),
                                                                lo_half_op,
                                                            );
                                                            let s4 = builder.app2(bitwise_ops.nat_bit_cons, bit, q_split);
                                                            let d_hi_pk = builder.app1(core.nat_double, builder.app2(core.nat_mul, hi_op, pk));
                                                            let bit_lo_half = builder.app2(bitwise_ops.nat_bit_cons, bit, lo_half_op);
                                                            let s5 = builder.app2(core.nat_add, d_hi_pk, bit_lo_half);
                                                            let hi_dpk = builder.app2(core.nat_mul, hi_op, dpk);
                                                            let s6 = builder.app2(core.nat_add, hi_dpk, bit_lo_half);
                                                            let rhs = builder.app2(core.nat_add, hi_dpk, lo_op);

                                                            let p1 = builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.lam("t", nat_type, |builder| {
                                                                    let op1 = builder.shift(operation, 0, 1);
                                                                    let bf1 = builder.shift(b_full, 0, 1);
                                                                    let target_term = builder.var("t");
                                                                    builder.apps(
                                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                                        &[op1, builder.app2(core.nat_add, target_term, bf1), target_term, bf1],
                                                                    )
                                                                }),
                                                                a_full,
                                                                ca,
                                                                e_a,
                                                            );
                                                            let p2 = builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.lam("t", nat_type, |builder| {
                                                                    let op1 = builder.shift(operation, 0, 1);
                                                                    let ca1 = builder.shift(ca, 0, 1);
                                                                    let target_term = builder.var("t");
                                                                    builder.apps(
                                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                                        &[op1, builder.app2(core.nat_add, ca1, target_term), ca1, target_term],
                                                                    )
                                                                }),
                                                                b_full,
                                                                cb,
                                                                e_b,
                                                            );
                                                            let p3 = builder.apps(
                                                                builder.c0(nat_bit_op_step_cons),
                                                                &[operation, h00, lal, lbl, qa, qb],
                                                            );
                                                            let ih_eq = builder.apps(
                                                                ih,
                                                                &[
                                                                    ah,
                                                                    hal_n,
                                                                    bh,
                                                                    hbl_n,
                                                                    builder.apps(builder.c0(nat_half_lt_of_lt_double), &[al, pk, hal]),
                                                                    builder.apps(builder.c0(nat_half_lt_of_lt_double), &[bl, pk, hbl]),
                                                                ],
                                                            );
                                                            let p4 = builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.lam("t", nat_type, |builder| {
                                                                    builder.app2(bitwise_ops.nat_bit_cons, builder.shift(bit, 0, 1), builder.var("t"))
                                                                }),
                                                                op_q,
                                                                q_split,
                                                                ih_eq,
                                                            );
                                                            let p5 = builder.sym(
                                                                nat_type,
                                                                s5,
                                                                s4,
                                                                builder.apps(
                                                                    builder.c0(nat_add_double_bit_cons),
                                                                    &[builder.app2(core.nat_mul, hi_op, pk), bit, lo_half_op],
                                                                ),
                                                            );
                                                            let p6 = builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.lam("t", nat_type, |builder| {
                                                                    builder.app2(core.nat_add, builder.var("t"), builder.shift(bit_lo_half, 0, 1))
                                                                }),
                                                                d_hi_pk,
                                                                hi_dpk,
                                                                builder.sym(nat_type, hi_dpk, d_hi_pk, builder.app2(nat_mul_double_right, hi_op, pk)),
                                                            );
                                                            let p7 = builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                builder.lam("t", nat_type, |builder| {
                                                                    builder.app2(core.nat_add, builder.shift(hi_dpk, 0, 1), builder.var("t"))
                                                                }),
                                                                bit_lo_half,
                                                                lo_op,
                                                                builder.sym(
                                                                    nat_type,
                                                                    lo_op,
                                                                    bit_lo_half,
                                                                    builder.apps(builder.c0(nat_bit_op_unfold), &[operation, h00, al, bl]),
                                                                ),
                                                            );
                                                            let t1 = builder.trans(nat_type, lhs, s1, s2, p1, p2);
                                                            let t2 = builder.trans(nat_type, lhs, s2, s3, t1, p3);
                                                            let t3 = builder.trans(nat_type, lhs, s3, s4, t2, p4);
                                                            let t4 = builder.trans(nat_type, lhs, s4, s5, t3, p5);
                                                            let t5 = builder.trans(nat_type, lhs, s5, s6, t4, p6);
                                                            builder.trans(nat_type, lhs, s6, rhs, t5, p7)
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
                    builder.lam("k", nat_type, |builder| {
                        builder.apps(
                            nrec,
                            &[
                                builder.shift(motive, 0, 1),
                                builder.shift(z_case, 0, 1),
                                builder.shift(s_case, 0, 1),
                                builder.var("k"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 36. Int-level block-splitting theorems: int_and_split_pow2 & int_or_split_pow2
    #[rustfmt::skip]
    let emit_int_split = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          is_and: bool| {
        let int_op = if is_and { bitwise_ops.int_and } else { bitwise_ops.int_or };
        let nat_op = if is_and { bitwise_ops.nat_and } else { bitwise_ops.nat_or };
        let bool_op = if is_and { bitwise_ops.bool_and } else { bitwise_ops.bool_or };
        push_def(
            arena,
            declarations,
            |builder| {
                let nat_type = builder.c0(core.nat);
                let int_type = builder.c0(core.int);
                let zero_int = builder.c0(core.int_zero);
                builder.pi("k", nat_type, |builder| {
                    builder.pi("ah", int_type, |builder| {
                        builder.pi("al", int_type, |builder| {
                            builder.pi("bh", int_type, |builder| {
                                builder.pi("bl", int_type, |builder| {
                                    let exponent_term = builder.var("k");
                                    let ah = builder.var("ah");
                                    let al = builder.var("al");
                                    let bh = builder.var("bh");
                                    let bl = builder.var("bl");
                                    let pk = builder.app1(pow2_laws.nat_pow2, exponent_term);
                                    let a_full = builder.app2(core.int_add, builder.app2(core.int_mul, ah, pk), al);
                                    let b_full = builder.app2(core.int_add, builder.app2(core.int_mul, bh, pk), bl);
                                    let rhs = builder.app2(
                                        core.int_add,
                                        builder.app2(core.int_mul, builder.app2(int_op, ah, bh), pk),
                                        builder.app2(int_op, al, bl),
                                    );
                                    builder.arrow(
                                        builder.app2(core.int_le, zero_int, ah),
                                        builder.arrow(
                                            builder.app2(core.int_le, zero_int, al),
                                            builder.arrow(
                                                builder.app2(core.int_lt, al, pk),
                                                builder.arrow(
                                                    builder.app2(core.int_le, zero_int, bh),
                                                    builder.arrow(
                                                        builder.app2(core.int_le, zero_int, bl),
                                                        builder.arrow(
                                                            builder.app2(core.int_lt, bl, pk),
                                                            builder.id(
                                                                int_type,
                                                                builder.app2(int_op, a_full, b_full),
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
            |builder| {
                let nat_type = builder.c0(core.nat);
                let int_type = builder.c0(core.int);
                let two = builder.two();
                let zero_int = builder.c0(core.int_zero);
                builder.lam("k", nat_type, |builder| {
                    builder.lam("ah", int_type, |builder| {
                        builder.lam("al", int_type, |builder| {
                            builder.lam("bh", int_type, |builder| {
                                builder.lam("bl", int_type, |builder| {
                                    let hah_ty = builder.app2(core.int_le, zero_int, builder.var("ah"));
                                    builder.lam("hah", hah_ty, |builder| {
                                        let hal_ty = builder.app2(core.int_le, zero_int, builder.var("al"));
                                        builder.lam("hal", hal_ty, |builder| {
                                            let lt_al_ty = builder.app2(core.int_lt, builder.var("al"), builder.app1(pow2_laws.nat_pow2, builder.var("k")));
                                            builder.lam("lt_al", lt_al_ty, |builder| {
                                                let hbh_ty = builder.app2(core.int_le, zero_int, builder.var("bh"));
                                                builder.lam("hbh", hbh_ty, |builder| {
                                                    let hbl_ty = builder.app2(core.int_le, zero_int, builder.var("bl"));
                                                    builder.lam("hbl", hbl_ty, |builder| {
                                                        let lt_bl_ty = builder.app2(core.int_lt, builder.var("bl"), builder.app1(pow2_laws.nat_pow2, builder.var("k")));
                                                        builder.lam("lt_bl", lt_bl_ty, |builder| {
                                                            let exponent_term = builder.var("k");
                                                            let ah = builder.var("ah");
                                                            let al = builder.var("al");
                                                            let bh = builder.var("bh");
                                                            let bl = builder.var("bl");
                                                            let hah = builder.var("hah");
                                                            let hal = builder.var("hal");
                                                            let lt_al = builder.var("lt_al");
                                                            let hbh = builder.var("hbh");
                                                            let hbl = builder.var("hbl");
                                                            let lt_bl = builder.var("lt_bl");
                                                            let unpack = |value_term: TermHandle, hypothesis: TermHandle| {
                                                                let kx = builder.fst(hypothesis);
                                                                let nx = builder.app1(core.int_nonneg, kx);
                                                                let ex = builder.trans(
                                                                    int_type,
                                                                    nx,
                                                                    builder.app2(core.int_add, zero_int, nx),
                                                                    value_term,
                                                                    builder.sym(
                                                                        int_type,
                                                                        builder.app2(core.int_add, zero_int, nx),
                                                                        nx,
                                                                        builder.app1(order_laws.int_add_zero_left, nx),
                                                                    ),
                                                                    builder.snd(hypothesis),
                                                                );
                                                                (kx, nx, ex)
                                                            };
                                                            let (kah, n_ah, eah) = unpack(ah, hah);
                                                            let (kal, n_al, eal) = unpack(al, hal);
                                                            let (kbh, n_bh, ebh) = unpack(bh, hbh);
                                                            let (kbl, n_bl, ebl) = unpack(bl, hbl);
                                                            let pk = builder.app1(pow2_laws.nat_pow2, exponent_term);
                                                            let pk_n = builder.app1(nat_pow2_nat, exponent_term);
                                                            let npk = builder.app1(core.int_nonneg, pk_n);
                                                            let epk = builder.app1(nonneg_nat_pow2_nat, exponent_term);

                                                            let lta_npk = builder.apps(
                                                                builder.c0(order_laws.int_lt_subst_right),
                                                                &[
                                                                    n_al,
                                                                    pk,
                                                                    npk,
                                                                    builder.sym(int_type, npk, pk, epk),
                                                                    builder.apps(
                                                                        builder.c0(order_laws.int_lt_subst_left),
                                                                        &[al, n_al, pk, builder.sym(int_type, n_al, al, eal), lt_al],
                                                                    ),
                                                                ],
                                                            );
                                                            let ltb_npk = builder.apps(
                                                                builder.c0(order_laws.int_lt_subst_right),
                                                                &[
                                                                    n_bl,
                                                                    pk,
                                                                    npk,
                                                                    builder.sym(int_type, npk, pk, epk),
                                                                    builder.apps(
                                                                        builder.c0(order_laws.int_lt_subst_left),
                                                                        &[bl, n_bl, pk, builder.sym(int_type, n_bl, bl, ebl), lt_bl],
                                                                    ),
                                                                ],
                                                            );
                                                            let lea = builder.apps(builder.c0(order_laws.int_lt_to_add_one_le), &[n_al, npk, lta_npk]);
                                                            let leb = builder.apps(builder.c0(order_laws.int_lt_to_add_one_le), &[n_bl, npk, ltb_npk]);
                                                            let nat_eq = builder.apps(
                                                                builder.c0(nat_bit_op_split_pow2),
                                                                &[
                                                                    builder.c0(bool_op),
                                                                    builder.refl(two, builder.two_zero()),
                                                                    exponent_term,
                                                                    kah,
                                                                    kal,
                                                                    kbh,
                                                                    kbl,
                                                                    lea,
                                                                    leb,
                                                                ],
                                                            );
                                                            let a_nat = builder.app2(core.nat_add, builder.app2(core.nat_mul, kah, pk_n), kal);
                                                            let b_nat = builder.app2(core.nat_add, builder.app2(core.nat_mul, kbh, pk_n), kbl);
                                                            let hi_nat = builder.app2(nat_op, kah, kbh);
                                                            let lo_nat = builder.app2(nat_op, kal, kbl);
                                                            let rhs_nat = builder.app2(core.nat_add, builder.app2(core.nat_mul, hi_nat, pk_n), lo_nat);

                                                            // Bridge int_add (int_mul (NonNeg x) npk) (NonNeg y) = NonNeg (nat_add (nat_mul x pk_n) y)
                                                            let bridge = |value_term: TermHandle, right_term: TermHandle| {
                                                                let nx = builder.app1(core.int_nonneg, value_term);
                                                                let ny = builder.app1(core.int_nonneg, right_term);
                                                                let m_int = builder.app2(core.int_mul, nx, npk);
                                                                let m_nat = builder.app1(core.int_nonneg, builder.app2(core.nat_mul, value_term, pk_n));
                                                                let e1 = builder.cong(
                                                                    int_type,
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| builder.app2(core.int_add, builder.var("t"), builder.shift(ny, 0, 1))),
                                                                    m_int,
                                                                    m_nat,
                                                                    builder.app2(mul_laws.int_mul_nonneg_nat, value_term, pk_n),
                                                                );
                                                                let e2 = builder.app2(order_laws.int_add_nonneg_add, builder.app2(core.nat_mul, value_term, pk_n), right_term);
                                                                builder.trans(
                                                                    int_type,
                                                                    builder.app2(core.int_add, m_int, ny),
                                                                    builder.app2(core.int_add, m_nat, ny),
                                                                    builder.app1(core.int_nonneg, builder.app2(core.nat_add, builder.app2(core.nat_mul, value_term, pk_n), right_term)),
                                                                    e1,
                                                                    e2,
                                                                )
                                                            };
                                                            let br_a = bridge(kah, kal);
                                                            let br_b = bridge(kbh, kbl);
                                                            let br_r = bridge(hi_nat, lo_nat);
                                                            let a_i_npk = builder.app2(core.int_add, builder.app2(core.int_mul, n_ah, npk), n_al);
                                                            let b_i_npk = builder.app2(core.int_add, builder.app2(core.int_mul, n_bh, npk), n_bl);
                                                            let r_i_npk = builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_mul, builder.app1(core.int_nonneg, hi_nat), npk),
                                                                builder.app1(core.int_nonneg, lo_nat),
                                                            );
                                                            let c1 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| builder.app2(int_op, builder.var("t"), builder.shift(b_i_npk, 0, 1))),
                                                                a_i_npk,
                                                                builder.app1(core.int_nonneg, a_nat),
                                                                br_a,
                                                            );
                                                            let c2 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        int_op,
                                                                        builder.shift(builder.app1(core.int_nonneg, a_nat), 0, 1),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                b_i_npk,
                                                                builder.app1(core.int_nonneg, b_nat),
                                                                br_b,
                                                            );
                                                            let c3 = builder.cong(
                                                                nat_type,
                                                                int_type,
                                                                builder.c0(core.int_nonneg),
                                                                builder.app2(nat_op, a_nat, b_nat),
                                                                rhs_nat,
                                                                nat_eq,
                                                            );
                                                            let c4 = builder.sym(int_type, r_i_npk, builder.app1(core.int_nonneg, rhs_nat), br_r);
                                                            let p12 = builder.trans(
                                                                int_type,
                                                                builder.app2(int_op, a_i_npk, b_i_npk),
                                                                builder.app2(int_op, builder.app1(core.int_nonneg, a_nat), b_i_npk),
                                                                builder.app2(
                                                                    int_op,
                                                                    builder.app1(core.int_nonneg, a_nat),
                                                                    builder.app1(core.int_nonneg, b_nat),
                                                                ),
                                                                c1,
                                                                c2,
                                                            );
                                                            let p123 = builder.trans(
                                                                int_type,
                                                                builder.app2(int_op, a_i_npk, b_i_npk),
                                                                builder.app2(
                                                                    int_op,
                                                                    builder.app1(core.int_nonneg, a_nat),
                                                                    builder.app1(core.int_nonneg, b_nat),
                                                                ),
                                                                builder.app1(core.int_nonneg, rhs_nat),
                                                                p12,
                                                                c3,
                                                            );
                                                            let base_npk = builder.trans(
                                                                int_type,
                                                                builder.app2(int_op, a_i_npk, b_i_npk),
                                                                builder.app1(core.int_nonneg, rhs_nat),
                                                                r_i_npk,
                                                                p123,
                                                                c4,
                                                            );
                                                            // Transport npk -> pk, n_ah -> ah, n_al -> al, n_bh -> bh, n_bl -> bl
                                                            let mk_goal = |builder: &Builder<'_>,
                                                                           p_t: TermHandle,
                                                                           ah_t: TermHandle,
                                                                           al_t: TermHandle,
                                                                           bh_t: TermHandle,
                                                                           bl_t: TermHandle| {
                                                                let af = builder.app2(core.int_add, builder.app2(core.int_mul, ah_t, p_t), al_t);
                                                                let bf = builder.app2(core.int_add, builder.app2(core.int_mul, bh_t, p_t), bl_t);
                                                                let rh = builder.app2(
                                                                    core.int_add,
                                                                    builder.app2(core.int_mul, builder.app2(int_op, ah_t, bh_t), p_t),
                                                                    builder.app2(int_op, al_t, bl_t),
                                                                );
                                                                builder.id(int_type, builder.app2(int_op, af, bf), rh)
                                                            };
                                                            let s0 = builder.transport(
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    mk_goal(
                                                                        builder,
                                                                        builder.var("t"),
                                                                        builder.shift(n_ah, 0, 1),
                                                                        builder.shift(n_al, 0, 1),
                                                                        builder.shift(n_bh, 0, 1),
                                                                        builder.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                npk,
                                                                pk,
                                                                epk,
                                                                base_npk,
                                                            );
                                                            let s1 = builder.transport(
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    mk_goal(
                                                                        builder,
                                                                        builder.shift(pk, 0, 1),
                                                                        builder.var("t"),
                                                                        builder.shift(n_al, 0, 1),
                                                                        builder.shift(n_bh, 0, 1),
                                                                        builder.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_ah,
                                                                ah,
                                                                eah,
                                                                s0,
                                                            );
                                                            let s2 = builder.transport(
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    mk_goal(
                                                                        builder,
                                                                        builder.shift(pk, 0, 1),
                                                                        builder.shift(ah, 0, 1),
                                                                        builder.var("t"),
                                                                        builder.shift(n_bh, 0, 1),
                                                                        builder.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_al,
                                                                al,
                                                                eal,
                                                                s1,
                                                            );
                                                            let s3 = builder.transport(
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    mk_goal(
                                                                        builder,
                                                                        builder.shift(pk, 0, 1),
                                                                        builder.shift(ah, 0, 1),
                                                                        builder.shift(al, 0, 1),
                                                                        builder.var("t"),
                                                                        builder.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_bh,
                                                                bh,
                                                                ebh,
                                                                s2,
                                                            );
                                                            builder.transport(
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    mk_goal(
                                                                        builder,
                                                                        builder.shift(pk, 0, 1),
                                                                        builder.shift(ah, 0, 1),
                                                                        builder.shift(al, 0, 1),
                                                                        builder.shift(bh, 0, 1),
                                                                        builder.var("t"),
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("p", int_type, |builder| {
                    let value_term = builder.var("x");
                    let pos_term = builder.var("p");
                    let one = builder.c0(core.int_one);
                    builder.id(
                        int_type,
                        builder.app2(
                            core.int_sub,
                            builder.app2(core.int_add, value_term, one),
                            pos_term,
                        ),
                        builder.app2(
                            core.int_add,
                            builder.app2(core.int_sub, value_term, pos_term),
                            one,
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("p", int_type, |builder| {
                    let value_term = builder.var("x");
                    let pos_term = builder.var("p");
                    let one = builder.c0(core.int_one);
                    let neg_p = builder.app1(core.int_neg, pos_term);
                    let s0 = builder.app2(
                        core.int_sub,
                        builder.app2(core.int_add, value_term, one),
                        pos_term,
                    );
                    let one_negp = builder.app2(core.int_add, one, neg_p);
                    let negp_one = builder.app2(core.int_add, neg_p, one);
                    let s1 = builder.app2(core.int_add, value_term, one_negp);
                    let s2 = builder.app2(core.int_add, value_term, negp_one);
                    let s3 = builder.app2(
                        core.int_add,
                        builder.app2(core.int_sub, value_term, pos_term),
                        one,
                    );
                    let e01 = builder.apps(
                        builder.c0(order_laws.int_add_assoc),
                        &[value_term, one, neg_p],
                    );
                    let e12 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(
                                core.int_add,
                                builder.shift(value_term, 0, 1),
                                builder.var("t"),
                            )
                        }),
                        one_negp,
                        negp_one,
                        builder.app2(order_laws.int_add_comm, one, neg_p),
                    );
                    let e23 = builder.sym(
                        int_type,
                        s3,
                        s2,
                        builder.apps(
                            builder.c0(order_laws.int_add_assoc),
                            &[value_term, neg_p, one],
                        ),
                    );
                    let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                    builder.trans(int_type, s0, s2, s3, t1, e23)
                })
            })
        },
    )?;

    // nat_and_not_fuel_le_left : Π(f a y : Nat). NonNeg (nat_bit_op bool_and_not f a y) <= NonNeg a
    #[rustfmt::skip]
    let nat_and_not_fuel_le_left = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("f", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[builder.c0(bitwise_ops.bool_and_not), fuel_term, left_term, right_term]),
                            ),
                            builder.app1(core.int_nonneg, left_term),
                        )
                    })
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("f", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[builder.c0(bitwise_ops.bool_and_not), fuel_term, left_term, right_term]),
                            ),
                            builder.app1(core.int_nonneg, left_term),
                        )
                    })
                })
            });
            let zero_case = builder.lam("a", nat_type, |builder| {
                builder.lam("_y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let na = builder.app1(core.int_nonneg, left_term);
                    builder.ascribe(
                        builder.app2(core.int_le, builder.c0(core.int_zero), na),
                        builder.pair(left_term, builder.app1(order_laws.int_add_zero_left, na)),
                    )
                })
            });
            let succ_case = builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                let ih_ty = builder.apps(motive, &[fuel_term]);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("a", nat_type, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let fuel_term = builder.var("f");
                            let ih = builder.var("ih");
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                            let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                            let ha = builder.app1(bitwise_ops.nat_half, left_term);
                            let hy = builder.app1(bitwise_ops.nat_half, right_term);
                            let high_bits =
                                builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[builder.c0(bitwise_ops.bool_and_not), fuel_term, ha, hy]);
                            let h_hi = builder.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg ha
                            let h_dbl = builder.apps(builder.c0(nat_le_double), &[high_bits, ha, h_hi]);
                            // bool_and_not tx ty: ty = 0 => tx, ty = 1 => 0
                            let cm_y = builder.lam("ty", two, |builder| {
                                let ty = builder.var("ty");
                                let la1 = builder.shift(la, 0, 1);
                                let hi1 = builder.shift(high_bits, 0, 1);
                                let ha1 = builder.shift(ha, 0, 1);
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            builder.app2(bitwise_ops.bool_and_not, la1, ty),
                                            hi1,
                                        ),
                                    ),
                                    builder.app1(core.int_nonneg, builder.app2(bitwise_ops.nat_bit_cons, la1, ha1)),
                                )
                            });
                            let b0 = {
                                let cm_a = builder.lam("tx", two, |builder| {
                                    let tx = builder.var("tx");
                                    let hi1 = builder.shift(high_bits, 0, 1);
                                    let ha1 = builder.shift(ha, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        builder.app1(core.int_nonneg, builder.app2(bitwise_ops.nat_bit_cons, tx, hi1)),
                                        builder.app1(core.int_nonneg, builder.app2(bitwise_ops.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = builder.apps(
                                    builder.c0(nat_le_succ_mono),
                                    &[builder.app1(core.nat_double, high_bits), builder.app1(core.nat_double, ha), h_dbl],
                                );
                                builder.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let b1 = {
                                let cm_a = builder.lam("tx", two, |builder| {
                                    let tx = builder.var("tx");
                                    let hi1 = builder.shift(high_bits, 0, 1);
                                    let ha1 = builder.shift(ha, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        builder.app1(core.int_nonneg, builder.app1(core.nat_double, hi1)),
                                        builder.app1(core.int_nonneg, builder.app2(bitwise_ops.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = builder.apps(
                                    builder.c0(order_laws.int_le_trans),
                                    &[
                                        builder.app1(core.int_nonneg, builder.app1(core.nat_double, high_bits)),
                                        builder.app1(core.int_nonneg, builder.app1(core.nat_double, ha)),
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(core.nat_succ, builder.app1(core.nat_double, ha)),
                                        ),
                                        h_dbl,
                                        builder.app1(nat_le_succ_self, builder.app1(core.nat_double, ha)),
                                    ],
                                );
                                builder.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let raw = builder.case_two(cm_y, b0, b1, ly);
                            let eq_a = builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_nonneg),
                                builder.app2(bitwise_ops.nat_bit_cons, la, ha),
                                left_term,
                                builder.app1(nat_reconstruct, left_term),
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            builder.app2(bitwise_ops.bool_and_not, la, ly),
                                            high_bits,
                                        ),
                                    ),
                                    builder.app1(core.int_nonneg, builder.app2(bitwise_ops.nat_bit_cons, la, ha)),
                                    builder.app1(core.int_nonneg, left_term),
                                    eq_a,
                                    raw,
                                ],
                            )
                        })
                    })
                })
            });
            builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                builder.apps(nrec, &[motive, zero_case, succ_case, fuel_term])
            })
        },
    )?;

    // int_negsucc_le_of_nat_le : Π(m k : Nat). NonNeg m <= NonNeg k -> NegSucc k <= NegSucc m
    let int_negsucc_le_of_nat_le = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("m", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let lower_term = builder.var("m");
                    let exponent_term = builder.var("k");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, lower_term),
                            builder.app1(core.int_nonneg, exponent_term),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_negsucc, exponent_term),
                            builder.app1(core.int_negsucc, lower_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let zero_int = builder.c0(core.int_zero);
            builder.lam("m", nat_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    let h_ty = builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, builder.var("m")),
                        builder.app1(core.int_nonneg, builder.var("k")),
                    );
                    builder.lam("h", h_ty, |builder| {
                        let lower_term = builder.var("m");
                        let exponent_term = builder.var("k");
                        let hypothesis = builder.var("h");
                        let sm = builder.app1(core.nat_succ, lower_term);
                        let sk = builder.app1(core.nat_succ, exponent_term);
                        let h_succ = builder.apps(
                            builder.c0(nat_le_succ_mono),
                            &[lower_term, exponent_term, hypothesis],
                        );
                        let nsm = builder.app1(core.int_nonneg, sm);
                        let nsk = builder.app1(core.int_nonneg, sk);
                        let sub_le = builder.apps(
                            builder.c0(order_laws.int_sub_monotone_antitone),
                            &[
                                zero_int,
                                zero_int,
                                nsk,
                                nsm,
                                builder.app1(order_laws.int_le_refl, zero_int),
                                h_succ,
                            ],
                        );
                        let neg_k = builder.app1(core.int_negsucc, exponent_term);
                        let neg_m = builder.app1(core.int_negsucc, lower_term);
                        let sub_zk = builder.app2(core.int_sub, zero_int, nsk);
                        let sub_zm = builder.app2(core.int_sub, zero_int, nsm);
                        // int_sub z (NonNeg (S x)) = int_add z (NegSucc x)
                        let s1 = builder.apps(
                            builder.c0(order_laws.int_le_subst_left),
                            &[
                                sub_zk,
                                neg_k,
                                sub_zm,
                                builder.app1(order_laws.int_add_zero_left, neg_k),
                                sub_le,
                            ],
                        );
                        builder.apps(
                            builder.c0(order_laws.int_le_subst_right),
                            &[
                                neg_k,
                                sub_zm,
                                neg_m,
                                builder.app1(order_laws.int_add_zero_left, neg_m),
                                s1,
                            ],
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, right_term),
                        builder.app2(
                            core.int_le,
                            zero_int,
                            builder.app2(bitwise_ops.int_and, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let zero_int = builder.c0(core.int_zero);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                    builder.lam("hy", hy_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hy = builder.var("hy");
                        let ky = builder.fst(hy);
                        let nky = builder.app1(core.int_nonneg, ky);
                        let ey = builder.trans(
                            int_type,
                            nky,
                            builder.app2(core.int_add, zero_int, nky),
                            right_term,
                            builder.sym(
                                int_type,
                                builder.app2(core.int_add, zero_int, nky),
                                nky,
                                builder.app1(order_laws.int_add_zero_left, nky),
                            ),
                            builder.snd(hy),
                        );
                        let motive = builder.lam("t", int_type, |builder| {
                            builder.app2(
                                core.int_le,
                                zero_int,
                                builder.app2(
                                    bitwise_ops.int_and,
                                    builder.var("t"),
                                    builder.shift(nky, 0, 1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let ky1 = builder.shift(ky, 0, 1);
                            let result = builder.app2(bitwise_ops.nat_and, na, ky1);
                            let nres = builder.app1(core.int_nonneg, result);
                            builder.ascribe(
                                builder.app2(core.int_le, zero_int, nres),
                                builder
                                    .pair(result, builder.app1(order_laws.int_add_zero_left, nres)),
                            )
                        });
                        let b_ns = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let ky1 = builder.shift(ky, 0, 1);
                            let result = builder.app2(bitwise_ops.nat_and_not, ky1, na);
                            let nres = builder.app1(core.int_nonneg, result);
                            builder.ascribe(
                                builder.app2(core.int_le, zero_int, nres),
                                builder
                                    .pair(result, builder.app1(order_laws.int_add_zero_left, nres)),
                            )
                        });
                        let at_nky = builder.apps(irec, &[motive, b_nn, b_ns, left_term]);
                        builder.transport(
                            int_type,
                            builder.lam("t", int_type, |builder| {
                                builder.app2(
                                    core.int_le,
                                    zero_int,
                                    builder.app2(
                                        bitwise_ops.int_and,
                                        builder.shift(left_term, 0, 1),
                                        builder.var("t"),
                                    ),
                                )
                            }),
                            nky,
                            right_term,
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, right_term),
                        builder.app2(
                            core.int_le,
                            builder.app2(bitwise_ops.int_and, left_term, right_term),
                            right_term,
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let zero_int = builder.c0(core.int_zero);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                    builder.lam("hy", hy_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hy = builder.var("hy");
                        let ky = builder.fst(hy);
                        let nky = builder.app1(core.int_nonneg, ky);
                        let ey = builder.trans(
                            int_type,
                            nky,
                            builder.app2(core.int_add, zero_int, nky),
                            right_term,
                            builder.sym(
                                int_type,
                                builder.app2(core.int_add, zero_int, nky),
                                nky,
                                builder.app1(order_laws.int_add_zero_left, nky),
                            ),
                            builder.snd(hy),
                        );
                        let motive = builder.lam("t", int_type, |builder| {
                            let nky1 = builder.shift(nky, 0, 1);
                            builder.app2(
                                core.int_le,
                                builder.app2(bitwise_ops.int_and, builder.var("t"), nky1),
                                nky1,
                            )
                        });
                        let b_nn = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let ky1 = builder.shift(ky, 0, 1);
                            builder.apps(
                                builder.c0(nat_and_fuel_le_right),
                                &[builder.app2(core.nat_add, na, ky1), na, ky1],
                            )
                        });
                        let b_ns = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let ky1 = builder.shift(ky, 0, 1);
                            builder.apps(
                                builder.c0(nat_and_not_fuel_le_left),
                                &[builder.app2(core.nat_add, ky1, na), ky1, na],
                            )
                        });
                        let at_nky = builder.apps(irec, &[motive, b_nn, b_ns, left_term]);
                        builder.transport(
                            int_type,
                            builder.lam("t", int_type, |builder| {
                                let target_term = builder.var("t");
                                builder.app2(
                                    core.int_le,
                                    builder.app2(
                                        bitwise_ops.int_and,
                                        builder.shift(left_term, 0, 1),
                                        target_term,
                                    ),
                                    target_term,
                                )
                            }),
                            nky,
                            right_term,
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, right_term),
                        builder.app2(
                            core.int_le,
                            left_term,
                            builder.app2(bitwise_ops.int_or, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let zero_int = builder.c0(core.int_zero);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                    builder.lam("hy", hy_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hy = builder.var("hy");
                        let ky = builder.fst(hy);
                        let nky = builder.app1(core.int_nonneg, ky);
                        let ey = builder.trans(
                            int_type,
                            nky,
                            builder.app2(core.int_add, zero_int, nky),
                            right_term,
                            builder.sym(
                                int_type,
                                builder.app2(core.int_add, zero_int, nky),
                                nky,
                                builder.app1(order_laws.int_add_zero_left, nky),
                            ),
                            builder.snd(hy),
                        );
                        let motive = builder.lam("t", int_type, |builder| {
                            let target_term = builder.var("t");
                            builder.app2(
                                core.int_le,
                                target_term,
                                builder.app2(
                                    bitwise_ops.int_or,
                                    target_term,
                                    builder.shift(nky, 0, 1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let nna = builder.app1(core.int_nonneg, na);
                            let nky1 = builder.shift(nky, 0, 1);
                            let ky1 = builder.shift(ky, 0, 1);
                            let h_na = builder.ascribe(
                                builder.app2(core.int_le, zero_int, nna),
                                builder.pair(na, builder.app1(order_laws.int_add_zero_left, nna)),
                            );
                            let h_ky = builder.ascribe(
                                builder.app2(core.int_le, zero_int, nky1),
                                builder.pair(ky1, builder.app1(order_laws.int_add_zero_left, nky1)),
                            );
                            builder.apps(builder.c0(int_or_ge_left), &[nna, nky1, h_na, h_ky])
                        });
                        let b_ns = builder.lam("na", nat_type, |builder| {
                            let na = builder.var("na");
                            let ky1 = builder.shift(ky, 0, 1);
                            let result = builder.app2(bitwise_ops.nat_and_not, na, ky1);
                            let le_na = builder.apps(
                                builder.c0(nat_and_not_fuel_le_left),
                                &[builder.app2(core.nat_add, na, ky1), na, ky1],
                            );
                            builder.apps(builder.c0(int_negsucc_le_of_nat_le), &[result, na, le_na])
                        });
                        let at_nky = builder.apps(irec, &[motive, b_nn, b_ns, left_term]);
                        builder.transport(
                            int_type,
                            builder.lam("t", int_type, |builder| {
                                let a1 = builder.shift(left_term, 0, 1);
                                builder.app2(
                                    core.int_le,
                                    a1,
                                    builder.app2(bitwise_ops.int_or, a1, builder.var("t")),
                                )
                            }),
                            nky,
                            right_term,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_or_neg_le_neg_one : Π(a y : Int). a < 0 -> 0 <= y -> int_or a y <= int_neg int_one
    #[rustfmt::skip]
    let int_or_neg_le_neg_one = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            let neg1 = builder.app1(core.int_neg, builder.c0(core.int_one));
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_lt, left_term, zero_int),
                        builder.arrow(
                            builder.app2(core.int_le, zero_int, right_term),
                            builder.app2(core.int_le, builder.app2(bitwise_ops.int_or, left_term, right_term), neg1),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let zero_int = builder.c0(core.int_zero);
            let nz = builder.c0(core.nat_zero);
            let neg1 = builder.app1(core.int_neg, builder.c0(core.int_one));
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ha_ty = builder.app2(core.int_lt, builder.var("a"), zero_int);
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
                            let ky = builder.fst(hy);
                            let nky = builder.app1(core.int_nonneg, ky);
                            let ey = builder.trans(
                                int_type,
                                nky,
                                builder.app2(core.int_add, zero_int, nky),
                                right_term,
                                builder.sym(
                                    int_type,
                                    builder.app2(core.int_add, zero_int, nky),
                                    nky,
                                    builder.app1(order_laws.int_add_zero_left, nky),
                                ),
                                builder.snd(hy),
                            );
                            let motive = builder.lam("t", int_type, |builder| {
                                let target_term = builder.var("t");
                                builder.arrow(
                                    builder.app2(core.int_lt, target_term, zero_int),
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(bitwise_ops.int_or, target_term, builder.shift(nky, 0, 1)),
                                        neg1,
                                    ),
                                )
                            });
                            let b_nn = builder.lam("na", nat_type, |builder| {
                                let na = builder.var("na");
                                let nna = builder.app1(core.int_nonneg, na);
                                let lt_ty = builder.app2(core.int_lt, nna, zero_int);
                                builder.lam("hlt", lt_ty, |builder| {
                                    let na1 = builder.var("na");
                                    let nna1 = builder.app1(core.int_nonneg, na1);
                                    let hlt = builder.var("hlt");
                                    let z_le_na = builder.ascribe(
                                        builder.app2(core.int_le, zero_int, nna1),
                                        builder.pair(na1, builder.app1(order_laws.int_add_zero_left, nna1)),
                                    );
                                    let z_lt_z = builder
                                        .apps(builder.c0(order_laws.int_le_lt_trans), &[zero_int, nna1, zero_int, z_le_na, hlt]);
                                    let absurd = builder.apps(builder.c0(order_laws.int_lt_irrefl), &[zero_int, z_lt_z]);
                                    let nky2 = builder.shift(nky, 0, 2);
                                    let goal_ty =
                                        builder.app2(core.int_le, builder.app2(bitwise_ops.int_or, nna1, nky2), neg1);
                                    builder.empty_elim(goal_ty, absurd)
                                })
                            });
                            let b_ns = builder.lam("na", nat_type, |builder| {
                                let na = builder.var("na");
                                let lt_ty = builder.app2(core.int_lt, builder.app1(core.int_negsucc, na), zero_int);
                                builder.lam("_hlt", lt_ty, |builder| {
                                    let na1 = builder.var("na");
                                    let ky2 = builder.shift(ky, 0, 2);
                                    let result = builder.app2(bitwise_ops.nat_and_not, na1, ky2);
                                    let nres = builder.app1(core.int_nonneg, result);
                                    let z_le_res = builder.ascribe(
                                        builder.app2(core.int_le, zero_int, nres),
                                        builder.pair(result, builder.app1(order_laws.int_add_zero_left, nres)),
                                    );
                                    builder.apps(builder.c0(int_negsucc_le_of_nat_le), &[nz, result, z_le_res])
                                })
                            });
                            let at_nky = builder.apps(builder.apps(irec, &[motive, b_nn, b_ns, left_term]), &[ha]);
                            builder.transport(
                                int_type,
                                builder.lam("t", int_type, |builder| {
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(bitwise_ops.int_or, builder.shift(left_term, 0, 1), builder.var("t")),
                                        neg1,
                                    )
                                }),
                                nky,
                                right_term,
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
    #[rustfmt::skip]
    let int_or_lt_pow2_any_left = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("k", nat_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("y", int_type, |builder| {
                        let exponent_term = builder.var("k");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let pk = builder.app1(pow2_laws.nat_pow2, exponent_term);
                        builder.arrow(
                            builder.app2(core.int_lt, left_term, pk),
                            builder.arrow(
                                builder.app2(core.int_le, zero_int, right_term),
                                builder.arrow(
                                    builder.app2(core.int_lt, right_term, pk),
                                    builder.app2(core.int_lt, builder.app2(bitwise_ops.int_or, left_term, right_term), pk),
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
            let zero_int = builder.c0(core.int_zero);
            let one = builder.c0(core.int_one);
            let neg1 = builder.app1(core.int_neg, one);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("k", nat_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let pk = builder.app1(pow2_laws.nat_pow2, builder.var("k"));
                        let lta_ty = builder.app2(core.int_lt, builder.var("a"), pk);
                        builder.lam("lta", lta_ty, |builder| {
                            let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                            builder.lam("hy", hy_ty, |builder| {
                                let pk2 = builder.app1(pow2_laws.nat_pow2, builder.var("k"));
                                let lty_ty = builder.app2(core.int_lt, builder.var("y"), pk2);
                                builder.lam("lty", lty_ty, |builder| {
                                    let exponent_term = builder.var("k");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let lta = builder.var("lta");
                                    let hy = builder.var("hy");
                                    let lty = builder.var("lty");
                                    let pk = builder.app1(pow2_laws.nat_pow2, exponent_term);
                                    let motive = builder.lam("t", int_type, |builder| {
                                        let target_term = builder.var("t");
                                        let pk1 = builder.shift(pk, 0, 1);
                                        let y1 = builder.shift(right_term, 0, 1);
                                        builder.arrow(
                                            builder.app2(core.int_lt, target_term, pk1),
                                            builder.app2(core.int_lt, builder.app2(bitwise_ops.int_or, target_term, y1), pk1),
                                        )
                                    });
                                    let b_nn = builder.lam("na", nat_type, |builder| {
                                        let na = builder.var("na");
                                        let nna = builder.app1(core.int_nonneg, na);
                                        let pk1 = builder.shift(pk, 0, 1);
                                        let h_ty = builder.app2(core.int_lt, nna, pk1);
                                        builder.lam("hlta", h_ty, |builder| {
                                            let na1 = builder.var("na");
                                            let nna1 = builder.app1(core.int_nonneg, na1);
                                            let hlta = builder.var("hlta");
                                            let k2 = builder.shift(exponent_term, 0, 2);
                                            let y2 = builder.shift(right_term, 0, 2);
                                            let hy2 = builder.shift(hy, 0, 2);
                                            let lty2 = builder.shift(lty, 0, 2);
                                            let z_le_na = builder.ascribe(
                                                builder.app2(core.int_le, zero_int, nna1),
                                                builder.pair(na1, builder.app1(order_laws.int_add_zero_left, nna1)),
                                            );
                                            builder.apps(
                                                builder.c0(int_or_lt_pow2),
                                                &[k2, nna1, y2, z_le_na, hlta, hy2, lty2],
                                            )
                                        })
                                    });
                                    let b_ns = builder.lam("na", nat_type, |builder| {
                                        let na = builder.var("na");
                                        let nsa = builder.app1(core.int_negsucc, na);
                                        let pk1 = builder.shift(pk, 0, 1);
                                        let h_ty = builder.app2(core.int_lt, nsa, pk1);
                                        builder.lam("_hlta", h_ty, |builder| {
                                            let na1 = builder.var("na");
                                            let nsa1 = builder.app1(core.int_negsucc, na1);
                                            let k2 = builder.shift(exponent_term, 0, 2);
                                            let y2 = builder.shift(right_term, 0, 2);
                                            let hy2 = builder.shift(hy, 0, 2);
                                            let pk2 = builder.shift(pk, 0, 2);
                                            // NegSucc na1 < 0: 0 < NonNeg (S na1), negate order => NegSucc na1 < 0
                                            let sna = builder.app1(core.nat_succ, na1);
                                            let nna1 = builder.app1(core.int_nonneg, na1);
                                            let nsna = builder.app1(core.int_nonneg, sna);
                                            let z_lt_sna = builder.ascribe(
                                                builder.app2(core.int_lt, zero_int, nsna),
                                                builder.pair(na1, builder.app2(order_laws.int_add_comm, one, nna1)),
                                            );
                                            let raw_lt = builder.apps(
                                                builder.c0(order_laws.int_negate_order),
                                                &[zero_int, nsna, z_lt_sna],
                                            );
                                            let nsa_lt_z = builder.apps(
                                                builder.c0(order_laws.int_lt_subst_right),
                                                &[
                                                    nsa1,
                                                    builder.app1(core.int_neg, zero_int),
                                                    zero_int,
                                                    builder.c0(order_laws.int_negate_zero),
                                                    raw_lt,
                                                ],
                                            );
                                            let or_le_neg1 = builder.apps(
                                                builder.c0(int_or_neg_le_neg_one),
                                                &[nsa1, y2, nsa_lt_z, hy2],
                                            );
                                            // -1 < 0: 0 < 1, negate order => -1 < 0
                                            let nz = builder.c0(core.nat_zero);
                                            let z_lt_one = builder.ascribe(
                                                builder.app2(core.int_lt, zero_int, one),
                                                builder.pair(nz, builder.refl(int_type, one)),
                                            );
                                            let raw_neg1 = builder.apps(
                                                builder.c0(order_laws.int_negate_order),
                                                &[zero_int, one, z_lt_one],
                                            );
                                            let neg1_lt_z = builder.apps(
                                                builder.c0(order_laws.int_lt_subst_right),
                                                &[
                                                    neg1,
                                                    builder.app1(core.int_neg, zero_int),
                                                    zero_int,
                                                    builder.c0(order_laws.int_negate_zero),
                                                    raw_neg1,
                                                ],
                                            );
                                            let or_t = builder.app2(bitwise_ops.int_or, nsa1, y2);
                                            let or_lt_z = builder.apps(
                                                builder.c0(order_laws.int_le_lt_trans),
                                                &[or_t, neg1, zero_int, or_le_neg1, neg1_lt_z],
                                            );
                                            let z_le_pk = builder.app1(pow2_laws.nat_pow2_nonneg, k2);
                                            builder.apps(
                                                builder.c0(order_laws.int_lt_le_trans),
                                                &[or_t, zero_int, pk2, or_lt_z, z_le_pk],
                                            )
                                        })
                                    });
                                    builder.apps(builder.apps(irec, &[motive, b_nn, b_ns, left_term]), &[lta])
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
        int_sub_add_cancel_right: binary_add_laws.int_sub_add_cancel_right,
        int_succ_double: binary_add_laws.int_succ_double,
        int_succ_odd: binary_add_laws.int_succ_odd,
        int_add_dd: binary_add_laws.int_add_dd,
        int_add_do: binary_add_laws.int_add_do,
        int_add_od: binary_add_laws.int_add_od,
        int_add_oo: binary_add_laws.int_add_oo,
    })
}
