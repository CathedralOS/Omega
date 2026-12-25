// Emits commutativity, zero identities, `pow2` step helpers, and the eight 1-bit
// `int_double`/`int_odd` step laws for `int_and` and `int_or` (`CommZeroLaws`).

use super::nat_bits::NatBitLemmas;
use super::*;

pub(super) struct CommZeroLaws {
    pub(super) nat_add_comm: u32,
    pub(super) int_and_comm: u32,
    pub(super) int_or_comm: u32,
    pub(super) int_and_zero_left: u32,
    pub(super) int_and_zero_right: u32,
    pub(super) int_or_zero_left: u32,
    pub(super) int_or_zero_right: u32,
    pub(super) int_double_nonneg: u32,
    pub(super) int_odd_nonneg: u32,
    pub(super) int_pow2_step: u32,
    pub(super) int_mul_pow2_zero: u32,
    pub(super) int_mul_pow2_step: u32,
    pub(super) int_and_double_double: u32, // 1-bit step laws for binary numeral evaluation.
    pub(super) int_and_double_odd: u32,
    pub(super) int_and_odd_double: u32,
    pub(super) int_and_odd_odd: u32,
    pub(super) int_or_double_double: u32,
    pub(super) int_or_double_odd: u32,
    pub(super) int_or_odd_double: u32,
    pub(super) int_or_odd_odd: u32,
}

pub(super) fn emit_comm_zero_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    nat_bit_lemmas: &NatBitLemmas,
) -> Option<CommZeroLaws> {
    let NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_left,
        nat_bit_op_step_cons,
        ..
    } = *nat_bit_lemmas;
    // 20. nat_bit_op_comm :
    //     Π(op). (Π(x y : Two). Id Two (op x y) (op y x)) ->
    //     Π(f a y : Nat). Id Nat (nat_bit_op op f a y) (nat_bit_op op f y a)
    #[rustfmt::skip]
    let nat_bit_op_comm = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let hcomm_ty = builder.pi("x", two, |builder| {
                    builder.pi("y", two, |builder| {
                        let op2 = builder.shift(operation, 0, 2);
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        builder.id(two, builder.apps(op2, &[value_term, right_term]), builder.apps(op2, &[right_term, value_term]))
                    })
                });
                builder.pi("_hc", hcomm_ty, |builder| {
                    builder.pi("f", nat_type, |builder| {
                        builder.pi("a", nat_type, |builder| {
                            builder.pi("y", nat_type, |builder| {
                                let operation = builder.var("op");
                                let fuel_term = builder.var("f");
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                builder.id(
                                    nat_type,
                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, fuel_term, left_term, right_term]),
                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, fuel_term, right_term, left_term]),
                                )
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
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let hcomm_ty = builder.pi("x", two, |builder| {
                    builder.pi("y", two, |builder| {
                        let op2 = builder.shift(operation, 0, 2);
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        builder.id(two, builder.apps(op2, &[value_term, right_term]), builder.apps(op2, &[right_term, value_term]))
                    })
                });
                builder.lam("hc", hcomm_ty, |builder| {
                    let operation = builder.var("op");
                    let hc = builder.var("hc");
                    let motive = builder.lam("f", nat_type, |builder| {
                        let op1 = builder.shift(operation, 0, 1);
                        builder.pi("a", nat_type, |builder| {
                            builder.pi("y", nat_type, |builder| {
                                let op3 = builder.shift(op1, 0, 2);
                                let fuel_term = builder.var("f");
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                builder.id(
                                    nat_type,
                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op3, fuel_term, left_term, right_term]),
                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op3, fuel_term, right_term, left_term]),
                                )
                            })
                        })
                    });
                    let zero_case = builder.lam("_a", nat_type, |builder| builder.lam("_y", nat_type, |builder| builder.refl(nat_type, builder.c0(core.nat_zero))));
                    let succ_case = builder.lam("f", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let ih_ty = builder.apps(builder.shift(motive, 0, 1), &[fuel_term]);
                        builder.lam("ih", ih_ty, |builder| {
                            builder.lam("a", nat_type, |builder| {
                                builder.lam("y", nat_type, |builder| {
                                    let op4 = builder.shift(operation, 0, 4);
                                    let hc4 = builder.shift(hc, 0, 4);
                                    let fuel_term = builder.var("f");
                                    let ih = builder.var("ih");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                                    let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                                    let ha = builder.app1(bitwise_ops.nat_half, left_term);
                                    let hy = builder.app1(bitwise_ops.nat_half, right_term);
                                    let bit1 = builder.apps(op4, &[la, ly]);
                                    let bit2 = builder.apps(op4, &[ly, la]);
                                    let hi1 = builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op4, fuel_term, ha, hy]);
                                    let hi2 = builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op4, fuel_term, hy, ha]);
                                    let e1 = builder.cong(
                                        two,
                                        nat_type,
                                        builder.lam("t", two, |builder| {
                                            let hi1_1 = builder.shift(hi1, 0, 1);
                                            builder.app2(bitwise_ops.nat_bit_cons, builder.var("t"), hi1_1)
                                        }),
                                        bit1,
                                        bit2,
                                        builder.apps(hc4, &[la, ly]),
                                    );
                                    let e2 = builder.cong(
                                        nat_type,
                                        nat_type,
                                        builder.lam("t", nat_type, |builder| {
                                            let bit2_1 = builder.shift(bit2, 0, 1);
                                            builder.app2(bitwise_ops.nat_bit_cons, bit2_1, builder.var("t"))
                                        }),
                                        hi1,
                                        hi2,
                                        builder.apps(ih, &[ha, hy]),
                                    );
                                    builder.trans(
                                        nat_type,
                                        builder.app2(bitwise_ops.nat_bit_cons, bit1, hi1),
                                        builder.app2(bitwise_ops.nat_bit_cons, bit2, hi1),
                                        builder.app2(bitwise_ops.nat_bit_cons, bit2, hi2),
                                        e1,
                                        e2,
                                    )
                                })
                            })
                        })
                    });
                    builder.lam("f", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        builder.apps(
                            nrec,
                            &[builder.shift(motive, 0, 1), builder.shift(zero_case, 0, 1), builder.shift(succ_case, 0, 1), fuel_term],
                        )
                    })
                })
            })
        },
    )?;

    // 21. nat_add_comm : Π(a y : Nat). Id Nat (nat_add a y) (nat_add y a)
    let nat_add_comm = push_def(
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
                        builder.app2(core.nat_add, left_term, right_term),
                        builder.app2(core.nat_add, right_term, left_term),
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
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let ya = builder.app2(core.nat_add, right_term, left_term);
                    let e1 = builder.sym(
                        int_type,
                        builder.app2(core.int_add, na, ny),
                        builder.app1(core.int_nonneg, ay),
                        builder.app2(order_laws.int_add_nonneg_add, left_term, right_term),
                    );
                    let e2 = builder.app2(order_laws.int_add_comm, na, ny);
                    let e3 = builder.app2(order_laws.int_add_nonneg_add, right_term, left_term);
                    let e12 = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, ay),
                        builder.app2(core.int_add, na, ny),
                        builder.app2(core.int_add, ny, na),
                        e1,
                        e2,
                    );
                    let eq_i = builder.trans(
                        int_type,
                        builder.app1(core.int_nonneg, ay),
                        builder.app2(core.int_add, ny, na),
                        builder.app1(core.int_nonneg, ya),
                        e12,
                        e3,
                    );
                    builder.apps(builder.c0(int_nonneg_inj), &[ay, ya, eq_i])
                })
            })
        },
    )?;

    // 22. nat_and_comm, nat_or_comm, int_and_comm, int_or_comm
    let bool_comm = |builder: &Builder<'_>, op_decl: u32| {
        let two = builder.two();
        builder.lam("x", two, |builder| {
            builder.lam("y", two, |builder| {
                let value_term = builder.var("x");
                let right_term = builder.var("y");
                let cmx = builder.lam("tx", two, |builder| {
                    let tx = builder.var("tx");
                    let y1 = builder.shift(right_term, 0, 1);
                    builder.id(
                        two,
                        builder.app2(op_decl, tx, y1),
                        builder.app2(op_decl, y1, tx),
                    )
                });
                let b0 = {
                    let cmy = builder.lam("ty", two, |builder| {
                        let ty = builder.var("ty");
                        builder.id(
                            two,
                            builder.app2(op_decl, builder.two_zero(), ty),
                            builder.app2(op_decl, ty, builder.two_zero()),
                        )
                    });
                    builder.case_two(
                        cmy,
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_zero(), builder.two_zero()),
                        ),
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_zero(), builder.two_one()),
                        ),
                        right_term,
                    )
                };
                let b1 = {
                    let cmy = builder.lam("ty", two, |builder| {
                        let ty = builder.var("ty");
                        builder.id(
                            two,
                            builder.app2(op_decl, builder.two_one(), ty),
                            builder.app2(op_decl, ty, builder.two_one()),
                        )
                    });
                    builder.case_two(
                        cmy,
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_one(), builder.two_zero()),
                        ),
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_one(), builder.two_one()),
                        ),
                        right_term,
                    )
                };
                builder.case_two(cmx, b0, b1, value_term)
            })
        })
    };

    let nat_and_comm = push_def(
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
                        builder.app2(bitwise_ops.nat_and, left_term, right_term),
                        builder.app2(bitwise_ops.nat_and, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let hc = bool_comm(builder, bitwise_ops.bool_and);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let ya = builder.app2(core.nat_add, right_term, left_term);
                    let e1 = builder.apps(
                        builder.c0(nat_bit_op_comm),
                        &[
                            builder.c0(bitwise_ops.bool_and),
                            hc,
                            ay,
                            left_term,
                            right_term,
                        ],
                    );
                    let e2 = builder.cong(
                        nat_type,
                        nat_type,
                        builder.lam("t", nat_type, |builder| {
                            let y1 = builder.shift(right_term, 0, 1);
                            let a1 = builder.shift(left_term, 0, 1);
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(bitwise_ops.bool_and), builder.var("t"), y1, a1],
                            )
                        }),
                        ay,
                        ya,
                        builder.app2(nat_add_comm, left_term, right_term),
                    );
                    builder.trans(
                        nat_type,
                        builder.app2(bitwise_ops.nat_and, left_term, right_term),
                        builder.apps(
                            builder.c0(bitwise_ops.nat_bit_op),
                            &[builder.c0(bitwise_ops.bool_and), ay, right_term, left_term],
                        ),
                        builder.app2(bitwise_ops.nat_and, right_term, left_term),
                        e1,
                        e2,
                    )
                })
            })
        },
    )?;

    let nat_or_comm = push_def(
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
                        builder.app2(bitwise_ops.nat_or, left_term, right_term),
                        builder.app2(bitwise_ops.nat_or, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let hc = bool_comm(builder, bitwise_ops.bool_or);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let ya = builder.app2(core.nat_add, right_term, left_term);
                    let e1 = builder.apps(
                        builder.c0(nat_bit_op_comm),
                        &[
                            builder.c0(bitwise_ops.bool_or),
                            hc,
                            ay,
                            left_term,
                            right_term,
                        ],
                    );
                    let e2 = builder.cong(
                        nat_type,
                        nat_type,
                        builder.lam("t", nat_type, |builder| {
                            let y1 = builder.shift(right_term, 0, 1);
                            let a1 = builder.shift(left_term, 0, 1);
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(bitwise_ops.bool_or), builder.var("t"), y1, a1],
                            )
                        }),
                        ay,
                        ya,
                        builder.app2(nat_add_comm, left_term, right_term),
                    );
                    builder.trans(
                        nat_type,
                        builder.app2(bitwise_ops.nat_or, left_term, right_term),
                        builder.apps(
                            builder.c0(bitwise_ops.nat_bit_op),
                            &[builder.c0(bitwise_ops.bool_or), ay, right_term, left_term],
                        ),
                        builder.app2(bitwise_ops.nat_or, right_term, left_term),
                        e1,
                        e2,
                    )
                })
            })
        },
    )?;

    let int_and_comm = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app2(bitwise_ops.int_and, left_term, right_term),
                        builder.app2(bitwise_ops.int_and, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ma = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let y1 = builder.shift(right_term, 0, 1);
                        builder.id(
                            int_type,
                            builder.app2(bitwise_ops.int_and, value_term, y1),
                            builder.app2(bitwise_ops.int_and, y1, value_term),
                        )
                    });
                    let a_nn = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("z", int_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let bin_int_term = builder.var("z");
                            builder.id(
                                int_type,
                                builder.app2(
                                    bitwise_ops.int_and,
                                    builder.app1(core.int_nonneg, na1),
                                    bin_int_term,
                                ),
                                builder.app2(
                                    bitwise_ops.int_and,
                                    bin_int_term,
                                    builder.app1(core.int_nonneg, na1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_nonneg),
                                builder.app2(bitwise_ops.nat_and, na1, nb),
                                builder.app2(bitwise_ops.nat_and, nb, na1),
                                builder.app2(nat_and_comm, na1, nb),
                            )
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.refl(
                                int_type,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app2(bitwise_ops.nat_and_not, na1, nb),
                                ),
                            )
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("z", int_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let bin_int_term = builder.var("z");
                            builder.id(
                                int_type,
                                builder.app2(
                                    bitwise_ops.int_and,
                                    builder.app1(core.int_negsucc, na1),
                                    bin_int_term,
                                ),
                                builder.app2(
                                    bitwise_ops.int_and,
                                    bin_int_term,
                                    builder.app1(core.int_negsucc, na1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.refl(
                                int_type,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app2(bitwise_ops.nat_and_not, nb, na1),
                                ),
                            )
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_negsucc),
                                builder.app2(bitwise_ops.nat_or, na1, nb),
                                builder.app2(bitwise_ops.nat_or, nb, na1),
                                builder.app2(nat_or_comm, na1, nb),
                            )
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    builder.apps(irec, &[ma, a_nn, a_ns, left_term])
                })
            })
        },
    )?;

    let int_or_comm = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app2(bitwise_ops.int_or, left_term, right_term),
                        builder.app2(bitwise_ops.int_or, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ma = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let y1 = builder.shift(right_term, 0, 1);
                        builder.id(
                            int_type,
                            builder.app2(bitwise_ops.int_or, value_term, y1),
                            builder.app2(bitwise_ops.int_or, y1, value_term),
                        )
                    });
                    let a_nn = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("z", int_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let bin_int_term = builder.var("z");
                            builder.id(
                                int_type,
                                builder.app2(
                                    bitwise_ops.int_or,
                                    builder.app1(core.int_nonneg, na1),
                                    bin_int_term,
                                ),
                                builder.app2(
                                    bitwise_ops.int_or,
                                    bin_int_term,
                                    builder.app1(core.int_nonneg, na1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_nonneg),
                                builder.app2(bitwise_ops.nat_or, na1, nb),
                                builder.app2(bitwise_ops.nat_or, nb, na1),
                                builder.app2(nat_or_comm, na1, nb),
                            )
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.refl(
                                int_type,
                                builder.app1(
                                    core.int_negsucc,
                                    builder.app2(bitwise_ops.nat_and_not, nb, na1),
                                ),
                            )
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("z", int_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let bin_int_term = builder.var("z");
                            builder.id(
                                int_type,
                                builder.app2(
                                    bitwise_ops.int_or,
                                    builder.app1(core.int_negsucc, na1),
                                    bin_int_term,
                                ),
                                builder.app2(
                                    bitwise_ops.int_or,
                                    bin_int_term,
                                    builder.app1(core.int_negsucc, na1),
                                ),
                            )
                        });
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.refl(
                                int_type,
                                builder.app1(
                                    core.int_negsucc,
                                    builder.app2(bitwise_ops.nat_and_not, na1, nb),
                                ),
                            )
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_negsucc),
                                builder.app2(bitwise_ops.nat_and, na1, nb),
                                builder.app2(bitwise_ops.nat_and, nb, na1),
                                builder.app2(nat_and_comm, na1, nb),
                            )
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    builder.apps(irec, &[ma, a_nn, a_ns, left_term])
                })
            })
        },
    )?;

    // 23. Zero laws on Nat & Int:
    //     nat_bit_op_zero_left_zero (for bool_and and bool_and_not):
    //       Π(f y : Nat). Id Nat (nat_bit_op op f 0 y) 0
    //     nat_bit_op_zero_left_id (for bool_or):
    //       Π(f y : Nat). NonNeg y <= NonNeg f -> Id Nat (nat_bit_op bool_or f 0 y) y
    //     nat_bit_op_and_not_zero_right:
    //       Π(f a : Nat). NonNeg a <= NonNeg f -> Id Nat (nat_bit_op bool_and_not f a 0) a
    let emit_zero_left_zero = |arena: &mut TermArena,
                               declarations: &mut Vec<Declaration>,
                               op_decl: u32| {
        push_def(
            arena,
            declarations,
            |builder| {
                let nat_type = builder.c0(core.nat);
                let nz = builder.c0(core.nat_zero);
                builder.pi("f", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let right_term = builder.var("y");
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(op_decl), fuel_term, nz, right_term],
                            ),
                            nz,
                        )
                    })
                })
            },
            |builder| {
                let nat_type = builder.c0(core.nat);
                let two = builder.two();
                let nrec = builder.c_level(core.nat_rec, 0);
                let nz = builder.c0(core.nat_zero);
                let motive = builder.lam("f", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let right_term = builder.var("y");
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(op_decl), fuel_term, nz, right_term],
                            ),
                            nz,
                        )
                    })
                });
                let zero_case = builder.lam("_y", nat_type, |builder| builder.refl(nat_type, nz));
                let succ_case = builder.lam("f", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    let ih_ty = builder.apps(motive, &[fuel_term]);
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let fuel_term = builder.var("f");
                            let ih = builder.var("ih");
                            let right_term = builder.var("y");
                            let hy = builder.app1(bitwise_ops.nat_half, right_term);
                            let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                            let current_term = builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(op_decl), fuel_term, nz, hy],
                            );
                            let op0_ly = builder.app2(op_decl, builder.two_zero(), ly);
                            // op 0 t = 0 for all t : Two
                            let cm = builder.lam("t", two, |builder| {
                                let target_term = builder.var("t");
                                builder.id(
                                    two,
                                    builder.app2(op_decl, builder.two_zero(), target_term),
                                    builder.two_zero(),
                                )
                            });
                            let e_bit = builder.case_two(
                                cm,
                                builder.refl(two, builder.two_zero()),
                                builder.refl(two, builder.two_zero()),
                                ly,
                            );
                            let e1 = builder.cong(
                                two,
                                nat_type,
                                builder.lam("t", two, |builder| {
                                    let cur1 = builder.shift(current_term, 0, 1);
                                    builder.app2(bitwise_ops.nat_bit_cons, builder.var("t"), cur1)
                                }),
                                op0_ly,
                                builder.two_zero(),
                                e_bit,
                            );
                            let e2 = builder.cong(
                                nat_type,
                                nat_type,
                                builder.c0(core.nat_double),
                                current_term,
                                nz,
                                builder.apps(ih, &[hy]),
                            );
                            builder.trans(
                                nat_type,
                                builder.app2(bitwise_ops.nat_bit_cons, op0_ly, current_term),
                                builder.app1(core.nat_double, current_term),
                                nz,
                                e1,
                                e2,
                            )
                        })
                    })
                });
                builder.lam("f", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    builder.apps(nrec, &[motive, zero_case, succ_case, fuel_term])
                })
            },
        )
    };

    let nat_and_fuel_zero_left = emit_zero_left_zero(arena, declarations, bitwise_ops.bool_and)?;
    let nat_and_not_fuel_zero_left =
        emit_zero_left_zero(arena, declarations, bitwise_ops.bool_and_not)?;

    let nat_or_fuel_zero_left = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nz = builder.c0(core.nat_zero);
            builder.pi("f", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, right_term),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(bitwise_ops.bool_or), fuel_term, nz, right_term],
                            ),
                            right_term,
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let nz = builder.c0(core.nat_zero);
            let motive = builder.lam("f", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, right_term),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(bitwise_ops.bool_or), fuel_term, nz, right_term],
                            ),
                            right_term,
                        ),
                    )
                })
            });
            let zero_case = builder.lam("y", nat_type, |builder| {
                let right_term = builder.var("y");
                builder.lam(
                    "hy",
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, right_term),
                        builder.c0(core.int_zero),
                    ),
                    |builder| {
                        let right_term = builder.var("y");
                        let hy = builder.var("hy");
                        builder.sym(
                            nat_type,
                            right_term,
                            nz,
                            builder.apps(builder.c0(nat_eq_zero_of_le_zero), &[right_term, hy]),
                        )
                    },
                )
            });
            let succ_case = builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                let ih_ty = builder.apps(motive, &[fuel_term]);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let right_term = builder.var("y");
                        builder.lam(
                            "hy",
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, right_term),
                                builder
                                    .app1(core.int_nonneg, builder.app1(core.nat_succ, fuel_term)),
                            ),
                            |builder| {
                                let fuel_term = builder.var("f");
                                let ih = builder.var("ih");
                                let right_term = builder.var("y");
                                let hy_le = builder.var("hy");
                                let hy = builder.app1(bitwise_ops.nat_half, right_term);
                                let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                                let current_term = builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[builder.c0(bitwise_ops.bool_or), fuel_term, nz, hy],
                                );
                                let e_ih = builder.apps(
                                    ih,
                                    &[
                                        hy,
                                        builder.apps(
                                            builder.c0(nat_half_le_pred),
                                            &[right_term, fuel_term, hy_le],
                                        ),
                                    ],
                                );
                                // bool_or 0 ly reduces definitionally to ly!
                                let e1 = builder.cong(
                                    nat_type,
                                    nat_type,
                                    builder.lam("t", nat_type, |builder| {
                                        let ly1 = builder.shift(ly, 0, 1);
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            ly1,
                                            builder.var("t"),
                                        )
                                    }),
                                    current_term,
                                    hy,
                                    e_ih,
                                );
                                builder.trans(
                                    nat_type,
                                    builder.app2(bitwise_ops.nat_bit_cons, ly, current_term),
                                    builder.app2(bitwise_ops.nat_bit_cons, ly, hy),
                                    right_term,
                                    e1,
                                    builder.app1(nat_reconstruct, right_term),
                                )
                            },
                        )
                    })
                })
            });
            builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                builder.apps(nrec, &[motive, zero_case, succ_case, fuel_term])
            })
        },
    )?;

    let nat_and_not_fuel_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nz = builder.c0(core.nat_zero);
            builder.pi("f", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    let left_term = builder.var("a");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[
                                    builder.c0(bitwise_ops.bool_and_not),
                                    fuel_term,
                                    left_term,
                                    nz,
                                ],
                            ),
                            left_term,
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let nz = builder.c0(core.nat_zero);
            let motive = builder.lam("f", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    let fuel_term = builder.var("f");
                    let left_term = builder.var("a");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[
                                    builder.c0(bitwise_ops.bool_and_not),
                                    fuel_term,
                                    left_term,
                                    nz,
                                ],
                            ),
                            left_term,
                        ),
                    )
                })
            });
            let zero_case = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.lam(
                    "ha",
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, left_term),
                        builder.c0(core.int_zero),
                    ),
                    |builder| {
                        let left_term = builder.var("a");
                        let ha = builder.var("ha");
                        builder.sym(
                            nat_type,
                            left_term,
                            nz,
                            builder.apps(builder.c0(nat_eq_zero_of_le_zero), &[left_term, ha]),
                        )
                    },
                )
            });
            let succ_case = builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                let ih_ty = builder.apps(motive, &[fuel_term]);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("a", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let left_term = builder.var("a");
                        builder.lam(
                            "ha",
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, left_term),
                                builder
                                    .app1(core.int_nonneg, builder.app1(core.nat_succ, fuel_term)),
                            ),
                            |builder| {
                                let fuel_term = builder.var("f");
                                let ih = builder.var("ih");
                                let left_term = builder.var("a");
                                let ha_le = builder.var("ha");
                                let ha = builder.app1(bitwise_ops.nat_half, left_term);
                                let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                                let current_term = builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[builder.c0(bitwise_ops.bool_and_not), fuel_term, ha, nz],
                                );
                                let e_ih = builder.apps(
                                    ih,
                                    &[
                                        ha,
                                        builder.apps(
                                            builder.c0(nat_half_le_pred),
                                            &[left_term, fuel_term, ha_le],
                                        ),
                                    ],
                                );
                                // bool_and_not la 0 reduces definitionally to la!
                                let e1 = builder.cong(
                                    nat_type,
                                    nat_type,
                                    builder.lam("t", nat_type, |builder| {
                                        let la1 = builder.shift(la, 0, 1);
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            la1,
                                            builder.var("t"),
                                        )
                                    }),
                                    current_term,
                                    ha,
                                    e_ih,
                                );
                                builder.trans(
                                    nat_type,
                                    builder.app2(bitwise_ops.nat_bit_cons, la, current_term),
                                    builder.app2(bitwise_ops.nat_bit_cons, la, ha),
                                    left_term,
                                    e1,
                                    builder.app1(nat_reconstruct, left_term),
                                )
                            },
                        )
                    })
                })
            });
            builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                builder.apps(nrec, &[motive, zero_case, succ_case, fuel_term])
            })
        },
    )?;

    let int_and_zero_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_and, builder.c0(core.int_zero), right_term),
                    builder.c0(core.int_zero),
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nz = builder.c0(core.nat_zero);
            let motive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_and, builder.c0(core.int_zero), right_term),
                    builder.c0(core.int_zero),
                )
            });
            let nn = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                builder.cong(
                    nat_type,
                    int_type,
                    builder.c0(core.int_nonneg),
                    builder.app2(bitwise_ops.nat_and, nz, index_term),
                    nz,
                    builder.app2(nat_and_fuel_zero_left, index_term, index_term),
                )
            });
            let ns = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                builder.cong(
                    nat_type,
                    int_type,
                    builder.c0(core.int_nonneg),
                    builder.app2(bitwise_ops.nat_and_not, nz, index_term),
                    nz,
                    builder.app2(nat_and_not_fuel_zero_left, index_term, index_term),
                )
            });
            builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.apps(irec, &[motive, nn, ns, right_term])
            })
        },
    )?;

    let int_and_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_and, left_term, builder.c0(core.int_zero)),
                    builder.c0(core.int_zero),
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero_int = builder.c0(core.int_zero);
                builder.trans(
                    int_type,
                    builder.app2(bitwise_ops.int_and, left_term, zero_int),
                    builder.app2(bitwise_ops.int_and, zero_int, left_term),
                    zero_int,
                    builder.app2(int_and_comm, left_term, zero_int),
                    builder.app1(int_and_zero_left, left_term),
                )
            })
        },
    )?;

    let int_or_zero_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_or, builder.c0(core.int_zero), right_term),
                    right_term,
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nz = builder.c0(core.nat_zero);
            let motive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_or, builder.c0(core.int_zero), right_term),
                    right_term,
                )
            });
            let nn = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                builder.cong(
                    nat_type,
                    int_type,
                    builder.c0(core.int_nonneg),
                    builder.app2(bitwise_ops.nat_or, nz, index_term),
                    index_term,
                    builder.apps(
                        builder.c0(nat_or_fuel_zero_left),
                        &[
                            index_term,
                            index_term,
                            builder.app1(
                                order_laws.int_le_refl,
                                builder.app1(core.int_nonneg, index_term),
                            ),
                        ],
                    ),
                )
            });
            let ns = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                builder.cong(
                    nat_type,
                    int_type,
                    builder.c0(core.int_negsucc),
                    builder.app2(bitwise_ops.nat_and_not, index_term, nz),
                    index_term,
                    builder.apps(
                        builder.c0(nat_and_not_fuel_zero_right),
                        &[
                            builder.app2(core.nat_add, index_term, nz),
                            index_term,
                            builder.app2(nat_le_add_left, index_term, nz),
                        ],
                    ),
                )
            });
            builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                builder.apps(irec, &[motive, nn, ns, right_term])
            })
        },
    )?;

    let int_or_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    int_type,
                    builder.app2(bitwise_ops.int_or, left_term, builder.c0(core.int_zero)),
                    left_term,
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero_int = builder.c0(core.int_zero);
                builder.trans(
                    int_type,
                    builder.app2(bitwise_ops.int_or, left_term, zero_int),
                    builder.app2(bitwise_ops.int_or, zero_int, left_term),
                    left_term,
                    builder.app2(int_or_comm, left_term, zero_int),
                    builder.app1(int_or_zero_left, left_term),
                )
            })
        },
    )?;

    // 24a. int_double_nonneg / int_odd_nonneg :
    //      Π(a a_full : Int). Id Int (f a) a_full -> 0 <= a -> 0 <= a_full
    let emit_nonneg_step = |arena: &mut TermArena,
                            declarations: &mut Vec<Declaration>,
                            is_odd: bool| {
        let f_decl = if is_odd {
            core.int_odd
        } else {
            core.int_double
        };
        push_def(
            arena,
            declarations,
            |builder| {
                let int_type = builder.c0(core.int);
                let zero_int = builder.c0(core.int_zero);
                builder.pi("a", int_type, |builder| {
                    builder.pi("af", int_type, |builder| {
                        let left_term = builder.var("a");
                        let af = builder.var("af");
                        builder.arrow(
                            builder.id(int_type, builder.app1(f_decl, left_term), af),
                            builder.arrow(
                                builder.app2(core.int_le, zero_int, left_term),
                                builder.app2(core.int_le, zero_int, af),
                            ),
                        )
                    })
                })
            },
            |builder| {
                let int_type = builder.c0(core.int);
                let zero_int = builder.c0(core.int_zero);
                builder.lam("a", int_type, |builder| {
                    builder.lam("af", int_type, |builder| {
                        let eq_ty = builder.id(
                            int_type,
                            builder.app1(f_decl, builder.var("a")),
                            builder.var("af"),
                        );
                        builder.lam("eq", eq_ty, |builder| {
                            let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                            builder.lam("ha", ha_ty, |builder| {
                                let left_term = builder.var("a");
                                let af = builder.var("af");
                                let eq = builder.var("eq");
                                let ha = builder.var("ha");
                                let aa = builder.app2(core.int_add, left_term, left_term);
                                let da = builder.app1(core.int_double, left_term);
                                let sum_ev = builder.apps(
                                    builder.c0(order_laws.int_add_monotone_both),
                                    &[zero_int, left_term, zero_int, left_term, ha, ha],
                                );
                                let z_le_da = builder.apps(
                                    builder.c0(order_laws.int_le_subst_right),
                                    &[
                                        zero_int,
                                        aa,
                                        da,
                                        builder.sym(
                                            int_type,
                                            da,
                                            aa,
                                            builder.app1(order_laws.int_double_eq_add, left_term),
                                        ),
                                        sum_ev,
                                    ],
                                );
                                let z_le_fa = if is_odd {
                                    let oa = builder.app1(core.int_odd, left_term);
                                    let da_le_oa = builder.apps(
                                        builder.c0(order_laws.int_lt_to_le),
                                        &[
                                            da,
                                            oa,
                                            builder.app1(order_laws.int_even_before_odd, left_term),
                                        ],
                                    );
                                    builder.apps(
                                        builder.c0(order_laws.int_le_trans),
                                        &[zero_int, da, oa, z_le_da, da_le_oa],
                                    )
                                } else {
                                    z_le_da
                                };
                                builder.apps(
                                    builder.c0(order_laws.int_le_subst_right),
                                    &[zero_int, builder.app1(f_decl, left_term), af, eq, z_le_fa],
                                )
                            })
                        })
                    })
                })
            },
        )
    };

    let int_double_nonneg = emit_nonneg_step(arena, declarations, false)?;
    let int_odd_nonneg = emit_nonneg_step(arena, declarations, true)?;

    // 24b. int_pow2_step :
    //      Π(k : Nat) (cur next : Int).
    //        Id Int (nat_pow2 k) cur -> Id Int (int_double cur) next -> Id Int (nat_pow2 (S k)) next
    let int_pow2_step = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.pi("k", nat_type, |builder| {
                builder.pi("cur", int_type, |builder| {
                    builder.pi("next", int_type, |builder| {
                        let index_term = builder.var("k");
                        let current_term = builder.var("cur");
                        let next = builder.var("next");
                        builder.arrow(
                            builder.id(
                                int_type,
                                builder.app1(pow2_laws.nat_pow2, index_term),
                                current_term,
                            ),
                            builder.arrow(
                                builder.id(
                                    int_type,
                                    builder.app1(core.int_double, current_term),
                                    next,
                                ),
                                builder.id(
                                    int_type,
                                    builder.app1(
                                        pow2_laws.nat_pow2,
                                        builder.app1(core.nat_succ, index_term),
                                    ),
                                    next,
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
            builder.lam("k", nat_type, |builder| {
                builder.lam("cur", int_type, |builder| {
                    builder.lam("next", int_type, |builder| {
                        let e1_ty = builder.id(
                            int_type,
                            builder.app1(pow2_laws.nat_pow2, builder.var("k")),
                            builder.var("cur"),
                        );
                        builder.lam("e1", e1_ty, |builder| {
                            let e2_ty = builder.id(
                                int_type,
                                builder.app1(core.int_double, builder.var("cur")),
                                builder.var("next"),
                            );
                            builder.lam("e2", e2_ty, |builder| {
                                let index_term = builder.var("k");
                                let current_term = builder.var("cur");
                                let next = builder.var("next");
                                let e1 = builder.var("e1");
                                let e2 = builder.var("e2");
                                let pk = builder.app1(pow2_laws.nat_pow2, index_term);
                                let dpk = builder.app1(core.int_double, pk);
                                let dcur = builder.app1(core.int_double, current_term);
                                let c1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.c0(core.int_double),
                                    pk,
                                    current_term,
                                    e1,
                                );
                                builder.trans(int_type, dpk, dcur, next, c1, e2)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24c0. int_mul_pow2_zero : Π(a : Int). Id Int (int_mul a (nat_pow2 0)) a
    let int_mul_pow2_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    int_type,
                    builder.app2(
                        core.int_mul,
                        left_term,
                        builder.app1(pow2_laws.nat_pow2, builder.c0(core.nat_zero)),
                    ),
                    left_term,
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.app1(mul_laws.int_mul_one_right, builder.var("a"))
            })
        },
    )?;

    // 24c. int_mul_pow2_step :
    //      Π(a : Int) (k : Nat) (cur next : Int).
    //        Id Int (int_mul a (nat_pow2 k)) cur -> Id Int (int_double cur) next ->
    //        Id Int (int_mul a (nat_pow2 (S k))) next
    #[rustfmt::skip]
    let int_mul_pow2_step = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    builder.pi("cur", int_type, |builder| {
                        builder.pi("next", int_type, |builder| {
                            let left_term = builder.var("a");
                            let index_term = builder.var("k");
                            let current_term = builder.var("cur");
                            let next = builder.var("next");
                            builder.arrow(
                                builder.id(int_type, builder.app2(core.int_mul, left_term, builder.app1(pow2_laws.nat_pow2, index_term)), current_term),
                                builder.arrow(
                                    builder.id(int_type, builder.app1(core.int_double, current_term), next),
                                    builder.id(
                                        int_type,
                                        builder.app2(
                                            core.int_mul,
                                            left_term,
                                            builder.app1(pow2_laws.nat_pow2, builder.app1(core.nat_succ, index_term)),
                                        ),
                                        next,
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
            builder.lam("a", int_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    builder.lam("cur", int_type, |builder| {
                        builder.lam("next", int_type, |builder| {
                            let e1_ty = builder.id(
                                int_type,
                                builder.app2(core.int_mul, builder.var("a"), builder.app1(pow2_laws.nat_pow2, builder.var("k"))),
                                builder.var("cur"),
                            );
                            builder.lam("e1", e1_ty, |builder| {
                                let e2_ty =
                                    builder.id(int_type, builder.app1(core.int_double, builder.var("cur")), builder.var("next"));
                                builder.lam("e2", e2_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let index_term = builder.var("k");
                                    let current_term = builder.var("cur");
                                    let next = builder.var("next");
                                    let e1 = builder.var("e1");
                                    let e2 = builder.var("e2");
                                    let pk = builder.app1(pow2_laws.nat_pow2, index_term);
                                    let dpk = builder.app1(core.int_double, pk);
                                    let lhs = builder.app2(core.int_mul, left_term, dpk);
                                    let s1 = builder.app2(core.int_mul, dpk, left_term);
                                    let s2 = builder.app1(core.int_double, builder.app2(core.int_mul, pk, left_term));
                                    let s3 = builder.app1(core.int_double, builder.app2(core.int_mul, left_term, pk));
                                    let s4 = builder.app1(core.int_double, current_term);
                                    let p1 = builder.app2(mul_laws.int_mul_comm, left_term, dpk);
                                    let p2 = builder.app2(mul_laws.int_double_mul, pk, left_term);
                                    let p3 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.c0(core.int_double),
                                        builder.app2(core.int_mul, pk, left_term),
                                        builder.app2(core.int_mul, left_term, pk),
                                        builder.app2(mul_laws.int_mul_comm, pk, left_term),
                                    );
                                    let p4 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.c0(core.int_double),
                                        builder.app2(core.int_mul, left_term, pk),
                                        current_term,
                                        e1,
                                    );
                                    let t1 = builder.trans(int_type, lhs, s1, s2, p1, p2);
                                    let t2 = builder.trans(int_type, lhs, s2, s3, t1, p3);
                                    let t3 = builder.trans(int_type, lhs, s3, s4, t2, p4);
                                    builder.trans(int_type, lhs, s4, next, t3, e2)
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24d. Eight 1-bit binary numeral evaluation step laws:
    //      int_{and,or}_{double,odd}_{double,odd} :
    //        Π(af yf rf a y r : Int).
    //          Id Int af (fa a) -> Id Int yf (fy y) -> Id Int (fres r) rf ->
    //          0 <= a -> 0 <= y -> Id Int (int_op a y) r ->
    //          Id Int (int_op af yf) rf
    #[rustfmt::skip]
    let emit_bin_step = |arena: &mut TermArena,
                         declarations: &mut Vec<Declaration>,
                         is_and: bool,
                         odd_a: bool,
                         odd_y: bool| {
        let int_op = if is_and { bitwise_ops.int_and } else { bitwise_ops.int_or };
        let nat_op = if is_and { bitwise_ops.nat_and } else { bitwise_ops.nat_or };
        let bool_op = if is_and { bitwise_ops.bool_and } else { bitwise_ops.bool_or };
        let fa = if odd_a { core.int_odd } else { core.int_double };
        let fy = if odd_y { core.int_odd } else { core.int_double };
        let res_odd = if is_and {
            odd_a && odd_y
        } else {
            odd_a || odd_y
        };
        let fres = if res_odd { core.int_odd } else { core.int_double };
        push_def(
            arena,
            declarations,
            |builder| {
                let int_type = builder.c0(core.int);
                let zero_int = builder.c0(core.int_zero);
                builder.pi("af", int_type, |builder| {
                    builder.pi("yf", int_type, |builder| {
                        builder.pi("rf", int_type, |builder| {
                            builder.pi("a", int_type, |builder| {
                                builder.pi("y", int_type, |builder| {
                                    builder.pi("r", int_type, |builder| {
                                        let af = builder.var("af");
                                        let yf = builder.var("yf");
                                        let rf = builder.var("rf");
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let result_term = builder.var("r");
                                        builder.arrow(
                                            builder.id(int_type, af, builder.app1(fa, left_term)),
                                            builder.arrow(
                                                builder.id(int_type, yf, builder.app1(fy, right_term)),
                                                builder.arrow(
                                                    builder.id(int_type, builder.app1(fres, result_term), rf),
                                                    builder.arrow(
                                                        builder.app2(core.int_le, zero_int, left_term),
                                                        builder.arrow(
                                                            builder.app2(core.int_le, zero_int, right_term),
                                                            builder.arrow(
                                                                builder.id(int_type, builder.app2(int_op, left_term, right_term), result_term),
                                                                builder.id(int_type, builder.app2(int_op, af, yf), rf),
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
                })
            },
            |builder| {
                let int_type = builder.c0(core.int);
                let nat_type = builder.c0(core.nat);
                let two = builder.two();
                let zero_int = builder.c0(core.int_zero);
                builder.lam("af", int_type, |builder| {
                    builder.lam("yf", int_type, |builder| {
                        builder.lam("rf", int_type, |builder| {
                            builder.lam("a", int_type, |builder| {
                                builder.lam("y", int_type, |builder| {
                                    builder.lam("r", int_type, |builder| {
                                        let eq_a_ty = builder.id(int_type, builder.var("af"), builder.app1(fa, builder.var("a")));
                                        builder.lam("eq_a", eq_a_ty, |builder| {
                                            let eq_y_ty =
                                                builder.id(int_type, builder.var("yf"), builder.app1(fy, builder.var("y")));
                                            builder.lam("eq_y", eq_y_ty, |builder| {
                                                let eq_r_ty =
                                                    builder.id(int_type, builder.app1(fres, builder.var("r")), builder.var("rf"));
                                                builder.lam("eq_r", eq_r_ty, |builder| {
                                                    let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                                                    builder.lam("ha", ha_ty, |builder| {
                                                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                                                        builder.lam("hy", hy_ty, |builder| {
                                                            let hr_ty = builder.id(
                                                                int_type,
                                                                builder.app2(
                                                                    int_op,
                                                                    builder.var("a"),
                                                                    builder.var("y"),
                                                                ),
                                                                builder.var("r"),
                                                            );
                                                            builder.lam("hr", hr_ty, |builder| {
                                                                let af = builder.var("af");
                                                                let yf = builder.var("yf");
                                                                let rf = builder.var("rf");
                                                                let left_term = builder.var("a");
                                                                let right_term = builder.var("y");
                                                                let result_term = builder.var("r");
                                                                let eq_a = builder.var("eq_a");
                                                                let eq_y = builder.var("eq_y");
                                                                let eq_r = builder.var("eq_r");
                                                                let ha = builder.var("ha");
                                                                let hy = builder.var("hy");
                                                                let hr = builder.var("hr");
                                                                let ka = builder.fst(ha);
                                                                let nka = builder.app1(core.int_nonneg, ka);
                                                                let ea = builder.trans(
                                                                    int_type,
                                                                    nka,
                                                                    builder.app2(core.int_add, zero_int, nka),
                                                                    left_term,
                                                                    builder.sym(
                                                                        int_type,
                                                                        builder.app2(core.int_add, zero_int, nka),
                                                                        nka,
                                                                        builder.app1(
                                                                            order_laws.int_add_zero_left,
                                                                            nka,
                                                                        ),
                                                                    ),
                                                                    builder.snd(ha),
                                                                );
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
                                                                        builder.app1(
                                                                            order_laws.int_add_zero_left,
                                                                            nky,
                                                                        ),
                                                                    ),
                                                                    builder.snd(hy),
                                                                );
                                                                let ba = if odd_a {
                                                                    builder.two_one()
                                                                } else {
                                                                    builder.two_zero()
                                                                };
                                                                let bb = if odd_y {
                                                                    builder.two_one()
                                                                } else {
                                                                    builder.two_zero()
                                                                };
                                                                let nat_eq = builder.apps(
                                                                    builder.c0(nat_bit_op_step_cons),
                                                                    &[
                                                                        builder.c0(bool_op),
                                                                        builder.refl(two, builder.two_zero()),
                                                                        ba,
                                                                        bb,
                                                                        ka,
                                                                        ky,
                                                                    ],
                                                                );
                                                                let base = builder.cong(
                                                                    nat_type,
                                                                    int_type,
                                                                    builder.c0(core.int_nonneg),
                                                                    builder.app2(
                                                                        nat_op,
                                                                        builder.app2(
                                                                            bitwise_ops.nat_bit_cons,
                                                                            ba,
                                                                            ka,
                                                                        ),
                                                                        builder.app2(
                                                                            bitwise_ops.nat_bit_cons,
                                                                            bb,
                                                                            ky,
                                                                        ),
                                                                    ),
                                                                    builder.app2(
                                                                        bitwise_ops.nat_bit_cons,
                                                                        builder.app2(bool_op, ba, bb),
                                                                        builder.app2(nat_op, ka, ky),
                                                                    ),
                                                                    nat_eq,
                                                                );
                                                                let step_a = builder.transport(
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| {
                                                                        let target_term = builder.var("t");
                                                                        let nky1 =
                                                                            builder.shift(nky, 0, 1);
                                                                        builder.id(
                                                                            int_type,
                                                                            builder.app2(
                                                                                int_op,
                                                                                builder.app1(fa, target_term),
                                                                                builder.app1(fy, nky1),
                                                                            ),
                                                                            builder.app1(
                                                                                fres,
                                                                                builder.app2(
                                                                                    int_op, target_term, nky1,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nka,
                                                                    left_term,
                                                                    ea,
                                                                    base,
                                                                );
                                                                let core_step = builder.transport(
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| {
                                                                        let target_term = builder.var("t");
                                                                        let a1 = builder.shift(left_term, 0, 1);
                                                                        builder.id(
                                                                            int_type,
                                                                            builder.app2(
                                                                                int_op,
                                                                                builder.app1(fa, a1),
                                                                                builder.app1(fy, target_term),
                                                                            ),
                                                                            builder.app1(
                                                                                fres,
                                                                                builder.app2(
                                                                                    int_op, a1, target_term,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nky,
                                                                    right_term,
                                                                    ey,
                                                                    step_a,
                                                                );
                                                                let fa_a = builder.app1(fa, left_term);
                                                                let fy_y = builder.app1(fy, right_term);
                                                                let p1 = builder.cong(
                                                                    int_type,
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| {
                                                                        builder.app2(
                                                                            int_op,
                                                                            builder.var("t"),
                                                                            builder.shift(yf, 0, 1),
                                                                        )
                                                                    }),
                                                                    af,
                                                                    fa_a,
                                                                    eq_a,
                                                                );
                                                                let p2 = builder.cong(
                                                                    int_type,
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| {
                                                                        builder.app2(
                                                                            int_op,
                                                                            builder.shift(fa_a, 0, 1),
                                                                            builder.var("t"),
                                                                        )
                                                                    }),
                                                                    yf,
                                                                    fy_y,
                                                                    eq_y,
                                                                );
                                                                let p4 = builder.cong(
                                                                    int_type,
                                                                    int_type,
                                                                    builder.c0(fres),
                                                                    builder.app2(int_op, left_term, right_term),
                                                                    result_term,
                                                                    hr,
                                                                );
                                                                let lhs = builder.app2(int_op, af, yf);
                                                                let s1 = builder.app2(int_op, fa_a, yf);
                                                                let s2 = builder.app2(int_op, fa_a, fy_y);
                                                                let s3 = builder.app1(
                                                                    fres,
                                                                    builder.app2(int_op, left_term, right_term),
                                                                );
                                                                let s4 = builder.app1(fres, result_term);
                                                                let t1 =
                                                                    builder.trans(int_type, lhs, s1, s2, p1, p2);
                                                                let t2 = builder.trans(
                                                                    int_type, lhs, s2, s3, t1, core_step,
                                                                );
                                                                let t3 =
                                                                    builder.trans(int_type, lhs, s3, s4, t2, p4);
                                                                builder.trans(int_type, lhs, s4, rf, t3, eq_r)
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
                })
            },
        )
    };

    let int_and_double_double = emit_bin_step(arena, declarations, true, false, false)?;
    let int_and_double_odd = emit_bin_step(arena, declarations, true, false, true)?;
    let int_and_odd_double = emit_bin_step(arena, declarations, true, true, false)?;
    let int_and_odd_odd = emit_bin_step(arena, declarations, true, true, true)?;
    let int_or_double_double = emit_bin_step(arena, declarations, false, false, false)?;
    let int_or_double_odd = emit_bin_step(arena, declarations, false, false, true)?;
    let int_or_odd_double = emit_bin_step(arena, declarations, false, true, false)?;
    let int_or_odd_odd = emit_bin_step(arena, declarations, false, true, true)?;

    Some(CommZeroLaws {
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
    })
}
