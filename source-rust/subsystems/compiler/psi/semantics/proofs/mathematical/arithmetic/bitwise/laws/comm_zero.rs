use super::nat_bits::NatBitLemmas;
use super::*;

#[allow(dead_code)]
pub(super) struct CommZeroLaws {
    pub(super) nat_bit_op_comm: u32,
    pub(super) nat_add_comm: u32,
    pub(super) nat_and_comm: u32,
    pub(super) nat_or_comm: u32,
    pub(super) int_and_comm: u32,
    pub(super) int_or_comm: u32,
    pub(super) nat_or_fuel_zero_left: u32,
    pub(super) nat_and_not_fuel_zero_right: u32,
    pub(super) int_and_zero_left: u32,
    pub(super) int_and_zero_right: u32,
    pub(super) int_or_zero_left: u32,
    pub(super) int_or_zero_right: u32,
    pub(super) int_double_nonneg: u32,
    pub(super) int_odd_nonneg: u32,
    pub(super) int_pow2_step: u32,
    pub(super) int_mul_pow2_zero: u32,
    pub(super) int_mul_pow2_step: u32,
    pub(super) int_and_double_double: u32,
    pub(super) int_and_double_odd: u32,
    pub(super) int_and_odd_double: u32,
    pub(super) int_and_odd_odd: u32,
    pub(super) int_or_double_double: u32,
    pub(super) int_or_double_odd: u32,
    pub(super) int_or_odd_double: u32,
    pub(super) int_or_odd_odd: u32,
}

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_comm_zero_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    p: IntegerPow2Laws,
    bw: IntegerBitwiseOps,
    nb: &NatBitLemmas,
) -> Option<CommZeroLaws> {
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
    // 20. nat_bit_op_comm :
    //     Π(op). (Π(x y : Two). Id Two (op x y) (op y x)) ->
    //     Π(f a y : Nat). Id Nat (nat_bit_op op f a y) (nat_bit_op op f y a)
    let nat_bit_op_comm = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let hcomm_ty = b.pi("x", two, |b| {
                    b.pi("y", two, |b| {
                        let op2 = b.shift(op, 0, 2);
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(two, b.apps(op2, &[x, y]), b.apps(op2, &[y, x]))
                    })
                });
                b.pi("_hc", hcomm_ty, |b| {
                    b.pi("f", n, |b| {
                        b.pi("a", n, |b| {
                            b.pi("y", n, |b| {
                                let op = b.var("op");
                                let f = b.var("f");
                                let a = b.var("a");
                                let y = b.var("y");
                                b.id(
                                    n,
                                    b.apps(b.c0(bw.nat_bit_op), &[op, f, a, y]),
                                    b.apps(b.c0(bw.nat_bit_op), &[op, f, y, a]),
                                )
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
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let hcomm_ty = b.pi("x", two, |b| {
                    b.pi("y", two, |b| {
                        let op2 = b.shift(op, 0, 2);
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(two, b.apps(op2, &[x, y]), b.apps(op2, &[y, x]))
                    })
                });
                b.lam("hc", hcomm_ty, |b| {
                    let op = b.var("op");
                    let hc = b.var("hc");
                    let motive = b.lam("f", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        b.pi("a", n, |b| {
                            b.pi("y", n, |b| {
                                let op3 = b.shift(op1, 0, 2);
                                let f = b.var("f");
                                let a = b.var("a");
                                let y = b.var("y");
                                b.id(
                                    n,
                                    b.apps(b.c0(bw.nat_bit_op), &[op3, f, a, y]),
                                    b.apps(b.c0(bw.nat_bit_op), &[op3, f, y, a]),
                                )
                            })
                        })
                    });
                    let z = b.lam("_a", n, |b| b.lam("_y", n, |b| b.refl(n, b.c0(c.nat_zero))));
                    let s = b.lam("f", n, |b| {
                        let f = b.var("f");
                        let ih_ty = b.apps(b.shift(motive, 0, 1), &[f]);
                        b.lam("ih", ih_ty, |b| {
                            b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let op4 = b.shift(op, 0, 4);
                                    let hc4 = b.shift(hc, 0, 4);
                                    let f = b.var("f");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let bit1 = b.apps(op4, &[la, ly]);
                                    let bit2 = b.apps(op4, &[ly, la]);
                                    let hi1 = b.apps(b.c0(bw.nat_bit_op), &[op4, f, ha, hy]);
                                    let hi2 = b.apps(b.c0(bw.nat_bit_op), &[op4, f, hy, ha]);
                                    let e1 = b.cong(
                                        two,
                                        n,
                                        b.lam("t", two, |b| {
                                            let hi1_1 = b.shift(hi1, 0, 1);
                                            b.app2(bw.nat_bit_cons, b.var("t"), hi1_1)
                                        }),
                                        bit1,
                                        bit2,
                                        b.apps(hc4, &[la, ly]),
                                    );
                                    let e2 = b.cong(
                                        n,
                                        n,
                                        b.lam("t", n, |b| {
                                            let bit2_1 = b.shift(bit2, 0, 1);
                                            b.app2(bw.nat_bit_cons, bit2_1, b.var("t"))
                                        }),
                                        hi1,
                                        hi2,
                                        b.apps(ih, &[ha, hy]),
                                    );
                                    b.trans(
                                        n,
                                        b.app2(bw.nat_bit_cons, bit1, hi1),
                                        b.app2(bw.nat_bit_cons, bit2, hi1),
                                        b.app2(bw.nat_bit_cons, bit2, hi2),
                                        e1,
                                        e2,
                                    )
                                })
                            })
                        })
                    });
                    b.lam("f", n, |b| {
                        let f = b.var("f");
                        b.apps(
                            nrec,
                            &[b.shift(motive, 0, 1), b.shift(z, 0, 1), b.shift(s, 0, 1), f],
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
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(c.nat_add, a, y), b.app2(c.nat_add, y, a))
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
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.sym(
                        i,
                        b.app2(c.int_add, na, ny),
                        b.app1(c.int_nonneg, ay),
                        b.app2(o.int_add_nonneg_add, a, y),
                    );
                    let e2 = b.app2(o.int_add_comm, na, ny);
                    let e3 = b.app2(o.int_add_nonneg_add, y, a);
                    let e12 = b.trans(
                        i,
                        b.app1(c.int_nonneg, ay),
                        b.app2(c.int_add, na, ny),
                        b.app2(c.int_add, ny, na),
                        e1,
                        e2,
                    );
                    let eq_i = b.trans(
                        i,
                        b.app1(c.int_nonneg, ay),
                        b.app2(c.int_add, ny, na),
                        b.app1(c.int_nonneg, ya),
                        e12,
                        e3,
                    );
                    b.apps(b.c0(int_nonneg_inj), &[ay, ya, eq_i])
                })
            })
        },
    )?;

    // 22. nat_and_comm, nat_or_comm, int_and_comm, int_or_comm
    let bool_comm = |b: &Builder<'_>, op_decl: u32| {
        let two = b.two();
        b.lam("x", two, |b| {
            b.lam("y", two, |b| {
                let x = b.var("x");
                let y = b.var("y");
                let cmx = b.lam("tx", two, |b| {
                    let tx = b.var("tx");
                    let y1 = b.shift(y, 0, 1);
                    b.id(two, b.app2(op_decl, tx, y1), b.app2(op_decl, y1, tx))
                });
                let b0 = {
                    let cmy = b.lam("ty", two, |b| {
                        let ty = b.var("ty");
                        b.id(
                            two,
                            b.app2(op_decl, b.two_zero(), ty),
                            b.app2(op_decl, ty, b.two_zero()),
                        )
                    });
                    b.case_two(
                        cmy,
                        b.refl(two, b.app2(op_decl, b.two_zero(), b.two_zero())),
                        b.refl(two, b.app2(op_decl, b.two_zero(), b.two_one())),
                        y,
                    )
                };
                let b1 = {
                    let cmy = b.lam("ty", two, |b| {
                        let ty = b.var("ty");
                        b.id(
                            two,
                            b.app2(op_decl, b.two_one(), ty),
                            b.app2(op_decl, ty, b.two_one()),
                        )
                    });
                    b.case_two(
                        cmy,
                        b.refl(two, b.app2(op_decl, b.two_one(), b.two_zero())),
                        b.refl(two, b.app2(op_decl, b.two_one(), b.two_one())),
                        y,
                    )
                };
                b.case_two(cmx, b0, b1, x)
            })
        })
    };

    let nat_and_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(bw.nat_and, a, y), b.app2(bw.nat_and, y, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let hc = bool_comm(b, bw.bool_and);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.apps(b.c0(nat_bit_op_comm), &[b.c0(bw.bool_and), hc, ay, a, y]);
                    let e2 = b.cong(
                        n,
                        n,
                        b.lam("t", n, |b| {
                            let y1 = b.shift(y, 0, 1);
                            let a1 = b.shift(a, 0, 1);
                            b.apps(
                                b.c0(bw.nat_bit_op),
                                &[b.c0(bw.bool_and), b.var("t"), y1, a1],
                            )
                        }),
                        ay,
                        ya,
                        b.app2(nat_add_comm, a, y),
                    );
                    b.trans(
                        n,
                        b.app2(bw.nat_and, a, y),
                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), ay, y, a]),
                        b.app2(bw.nat_and, y, a),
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
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(bw.nat_or, a, y), b.app2(bw.nat_or, y, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let hc = bool_comm(b, bw.bool_or);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.apps(b.c0(nat_bit_op_comm), &[b.c0(bw.bool_or), hc, ay, a, y]);
                    let e2 = b.cong(
                        n,
                        n,
                        b.lam("t", n, |b| {
                            let y1 = b.shift(y, 0, 1);
                            let a1 = b.shift(a, 0, 1);
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), b.var("t"), y1, a1])
                        }),
                        ay,
                        ya,
                        b.app2(nat_add_comm, a, y),
                    );
                    b.trans(
                        n,
                        b.app2(bw.nat_or, a, y),
                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), ay, y, a]),
                        b.app2(bw.nat_or, y, a),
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
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(i, b.app2(bw.int_and, a, y), b.app2(bw.int_and, y, a))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ma = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y1 = b.shift(y, 0, 1);
                        b.id(i, b.app2(bw.int_and, x, y1), b.app2(bw.int_and, y1, x))
                    });
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_and, b.app1(c.int_nonneg, na1), z),
                                b.app2(bw.int_and, z, b.app1(c.int_nonneg, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_and, na1, nb),
                                b.app2(bw.nat_and, nb, na1),
                                b.app2(nat_and_comm, na1, nb),
                            )
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_nonneg, b.app2(bw.nat_and_not, na1, nb)))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_and, b.app1(c.int_negsucc, na1), z),
                                b.app2(bw.int_and, z, b.app1(c.int_negsucc, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_nonneg, b.app2(bw.nat_and_not, nb, na1)))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_negsucc),
                                b.app2(bw.nat_or, na1, nb),
                                b.app2(bw.nat_or, nb, na1),
                                b.app2(nat_or_comm, na1, nb),
                            )
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, a])
                })
            })
        },
    )?;

    let int_or_comm = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(i, b.app2(bw.int_or, a, y), b.app2(bw.int_or, y, a))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ma = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y1 = b.shift(y, 0, 1);
                        b.id(i, b.app2(bw.int_or, x, y1), b.app2(bw.int_or, y1, x))
                    });
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_or, b.app1(c.int_nonneg, na1), z),
                                b.app2(bw.int_or, z, b.app1(c.int_nonneg, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_or, na1, nb),
                                b.app2(bw.nat_or, nb, na1),
                                b.app2(nat_or_comm, na1, nb),
                            )
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_negsucc, b.app2(bw.nat_and_not, nb, na1)))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_or, b.app1(c.int_negsucc, na1), z),
                                b.app2(bw.int_or, z, b.app1(c.int_negsucc, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_negsucc, b.app2(bw.nat_and_not, na1, nb)))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_negsucc),
                                b.app2(bw.nat_and, na1, nb),
                                b.app2(bw.nat_and, nb, na1),
                                b.app2(nat_and_comm, na1, nb),
                            )
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, a])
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
            |b| {
                let n = b.c0(c.nat);
                let nz = b.c0(c.nat_zero);
                b.pi("f", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, y]),
                            nz,
                        )
                    })
                })
            },
            |b| {
                let n = b.c0(c.nat);
                let two = b.two();
                let nrec = b.c_level(c.nat_rec, 0);
                let nz = b.c0(c.nat_zero);
                let motive = b.lam("f", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, y]),
                            nz,
                        )
                    })
                });
                let z = b.lam("_y", n, |b| b.refl(n, nz));
                let s = b.lam("f", n, |b| {
                    let f = b.var("f");
                    let ih_ty = b.apps(motive, &[f]);
                    b.lam("ih", ih_ty, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let y = b.var("y");
                            let hy = b.app1(bw.nat_half, y);
                            let ly = b.app1(bw.nat_lsb, y);
                            let cur = b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, hy]);
                            let op0_ly = b.app2(op_decl, b.two_zero(), ly);
                            // op 0 t = 0 for all t : Two
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                b.id(two, b.app2(op_decl, b.two_zero(), t), b.two_zero())
                            });
                            let e_bit = b.case_two(
                                cm,
                                b.refl(two, b.two_zero()),
                                b.refl(two, b.two_zero()),
                                ly,
                            );
                            let e1 = b.cong(
                                two,
                                n,
                                b.lam("t", two, |b| {
                                    let cur1 = b.shift(cur, 0, 1);
                                    b.app2(bw.nat_bit_cons, b.var("t"), cur1)
                                }),
                                op0_ly,
                                b.two_zero(),
                                e_bit,
                            );
                            let e2 = b.cong(n, n, b.c0(c.nat_double), cur, nz, b.apps(ih, &[hy]));
                            b.trans(
                                n,
                                b.app2(bw.nat_bit_cons, op0_ly, cur),
                                b.app1(c.nat_double, cur),
                                nz,
                                e1,
                                e2,
                            )
                        })
                    })
                });
                b.lam("f", n, |b| {
                    let f = b.var("f");
                    b.apps(nrec, &[motive, z, s, f])
                })
            },
        )
    };

    let nat_and_fuel_zero_left = emit_zero_left_zero(arena, declarations, bw.bool_and)?;
    let nat_and_not_fuel_zero_left = emit_zero_left_zero(arena, declarations, bw.bool_and_not)?;

    let nat_or_fuel_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nz = b.c0(c.nat_zero);
            b.pi("f", n, |b| {
                b.pi("y", n, |b| {
                    let f = b.var("f");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, y]),
                            y,
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("f", n, |b| {
                b.pi("y", n, |b| {
                    let f = b.var("f");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, y]),
                            y,
                        ),
                    )
                })
            });
            let z = b.lam("y", n, |b| {
                let y = b.var("y");
                b.lam(
                    "hy",
                    b.app2(c.int_le, b.app1(c.int_nonneg, y), b.c0(c.int_zero)),
                    |b| {
                        let y = b.var("y");
                        let hy = b.var("hy");
                        b.sym(n, y, nz, b.apps(b.c0(nat_eq_zero_of_le_zero), &[y, hy]))
                    },
                )
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.lam(
                            "hy",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                            ),
                            |b| {
                                let f = b.var("f");
                                let ih = b.var("ih");
                                let y = b.var("y");
                                let hy_le = b.var("hy");
                                let hy = b.app1(bw.nat_half, y);
                                let ly = b.app1(bw.nat_lsb, y);
                                let cur =
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, hy]);
                                let e_ih = b.apps(
                                    ih,
                                    &[hy, b.apps(b.c0(nat_half_le_pred), &[y, f, hy_le])],
                                );
                                // bool_or 0 ly reduces definitionally to ly!
                                let e1 = b.cong(
                                    n,
                                    n,
                                    b.lam("t", n, |b| {
                                        let ly1 = b.shift(ly, 0, 1);
                                        b.app2(bw.nat_bit_cons, ly1, b.var("t"))
                                    }),
                                    cur,
                                    hy,
                                    e_ih,
                                );
                                b.trans(
                                    n,
                                    b.app2(bw.nat_bit_cons, ly, cur),
                                    b.app2(bw.nat_bit_cons, ly, hy),
                                    y,
                                    e1,
                                    b.app1(nat_reconstruct, y),
                                )
                            },
                        )
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    let nat_and_not_fuel_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nz = b.c0(c.nat_zero);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    let f = b.var("f");
                    let a = b.var("a");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, nz]),
                            a,
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    let f = b.var("f");
                    let a = b.var("a");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, nz]),
                            a,
                        ),
                    )
                })
            });
            let z = b.lam("a", n, |b| {
                let a = b.var("a");
                b.lam(
                    "ha",
                    b.app2(c.int_le, b.app1(c.int_nonneg, a), b.c0(c.int_zero)),
                    |b| {
                        let a = b.var("a");
                        let ha = b.var("ha");
                        b.sym(n, a, nz, b.apps(b.c0(nat_eq_zero_of_le_zero), &[a, ha]))
                    },
                )
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        b.lam(
                            "ha",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, a),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                            ),
                            |b| {
                                let f = b.var("f");
                                let ih = b.var("ih");
                                let a = b.var("a");
                                let ha_le = b.var("ha");
                                let ha = b.app1(bw.nat_half, a);
                                let la = b.app1(bw.nat_lsb, a);
                                let cur = b
                                    .apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, ha, nz]);
                                let e_ih = b.apps(
                                    ih,
                                    &[ha, b.apps(b.c0(nat_half_le_pred), &[a, f, ha_le])],
                                );
                                // bool_and_not la 0 reduces definitionally to la!
                                let e1 = b.cong(
                                    n,
                                    n,
                                    b.lam("t", n, |b| {
                                        let la1 = b.shift(la, 0, 1);
                                        b.app2(bw.nat_bit_cons, la1, b.var("t"))
                                    }),
                                    cur,
                                    ha,
                                    e_ih,
                                );
                                b.trans(
                                    n,
                                    b.app2(bw.nat_bit_cons, la, cur),
                                    b.app2(bw.nat_bit_cons, la, ha),
                                    a,
                                    e1,
                                    b.app1(nat_reconstruct, a),
                                )
                            },
                        )
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    let int_and_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_and, b.c0(c.int_zero), y), b.c0(c.int_zero))
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_and, b.c0(c.int_zero), y), b.c0(c.int_zero))
            });
            let nn = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_and, nz, k),
                    nz,
                    b.app2(nat_and_fuel_zero_left, k, k),
                )
            });
            let ns = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_and_not, nz, k),
                    nz,
                    b.app2(nat_and_not_fuel_zero_left, k, k),
                )
            });
            b.lam("y", i, |b| {
                let y = b.var("y");
                b.apps(irec, &[motive, nn, ns, y])
            })
        },
    )?;

    let int_and_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(i, b.app2(bw.int_and, a, b.c0(c.int_zero)), b.c0(c.int_zero))
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                b.trans(
                    i,
                    b.app2(bw.int_and, a, z),
                    b.app2(bw.int_and, z, a),
                    z,
                    b.app2(int_and_comm, a, z),
                    b.app1(int_and_zero_left, a),
                )
            })
        },
    )?;

    let int_or_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_or, b.c0(c.int_zero), y), y)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_or, b.c0(c.int_zero), y), y)
            });
            let nn = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_or, nz, k),
                    k,
                    b.apps(
                        b.c0(nat_or_fuel_zero_left),
                        &[k, k, b.app1(o.int_le_refl, b.app1(c.int_nonneg, k))],
                    ),
                )
            });
            let ns = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_negsucc),
                    b.app2(bw.nat_and_not, k, nz),
                    k,
                    b.apps(
                        b.c0(nat_and_not_fuel_zero_right),
                        &[b.app2(c.nat_add, k, nz), k, b.app2(nat_le_add_left, k, nz)],
                    ),
                )
            });
            b.lam("y", i, |b| {
                let y = b.var("y");
                b.apps(irec, &[motive, nn, ns, y])
            })
        },
    )?;

    let int_or_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(i, b.app2(bw.int_or, a, b.c0(c.int_zero)), a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                b.trans(
                    i,
                    b.app2(bw.int_or, a, z),
                    b.app2(bw.int_or, z, a),
                    a,
                    b.app2(int_or_comm, a, z),
                    b.app1(int_or_zero_left, a),
                )
            })
        },
    )?;

    // 24a. int_double_nonneg / int_odd_nonneg :
    //      Π(a a_full : Int). Id Int (f a) a_full -> 0 <= a -> 0 <= a_full
    let emit_nonneg_step = |arena: &mut TermArena,
                            declarations: &mut Vec<Declaration>,
                            is_odd: bool| {
        let f_decl = if is_odd { c.int_odd } else { c.int_double };
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("a", i, |b| {
                    b.pi("af", i, |b| {
                        let a = b.var("a");
                        let af = b.var("af");
                        b.arrow(
                            b.id(i, b.app1(f_decl, a), af),
                            b.arrow(b.app2(c.int_le, z, a), b.app2(c.int_le, z, af)),
                        )
                    })
                })
            },
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.lam("a", i, |b| {
                    b.lam("af", i, |b| {
                        let eq_ty = b.id(i, b.app1(f_decl, b.var("a")), b.var("af"));
                        b.lam("eq", eq_ty, |b| {
                            let ha_ty = b.app2(c.int_le, z, b.var("a"));
                            b.lam("ha", ha_ty, |b| {
                                let a = b.var("a");
                                let af = b.var("af");
                                let eq = b.var("eq");
                                let ha = b.var("ha");
                                let aa = b.app2(c.int_add, a, a);
                                let da = b.app1(c.int_double, a);
                                let sum_ev =
                                    b.apps(b.c0(o.int_add_monotone_both), &[z, a, z, a, ha, ha]);
                                let z_le_da = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        z,
                                        aa,
                                        da,
                                        b.sym(i, da, aa, b.app1(o.int_double_eq_add, a)),
                                        sum_ev,
                                    ],
                                );
                                let z_le_fa = if is_odd {
                                    let oa = b.app1(c.int_odd, a);
                                    let da_le_oa = b.apps(
                                        b.c0(o.int_lt_to_le),
                                        &[da, oa, b.app1(o.int_even_before_odd, a)],
                                    );
                                    b.apps(b.c0(o.int_le_trans), &[z, da, oa, z_le_da, da_le_oa])
                                } else {
                                    z_le_da
                                };
                                b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[z, b.app1(f_decl, a), af, eq, z_le_fa],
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
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("k", n, |b| {
                b.pi("cur", i, |b| {
                    b.pi("next", i, |b| {
                        let k = b.var("k");
                        let cur = b.var("cur");
                        let next = b.var("next");
                        b.arrow(
                            b.id(i, b.app1(p.nat_pow2, k), cur),
                            b.arrow(
                                b.id(i, b.app1(c.int_double, cur), next),
                                b.id(i, b.app1(p.nat_pow2, b.app1(c.nat_succ, k)), next),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("k", n, |b| {
                b.lam("cur", i, |b| {
                    b.lam("next", i, |b| {
                        let e1_ty = b.id(i, b.app1(p.nat_pow2, b.var("k")), b.var("cur"));
                        b.lam("e1", e1_ty, |b| {
                            let e2_ty = b.id(i, b.app1(c.int_double, b.var("cur")), b.var("next"));
                            b.lam("e2", e2_ty, |b| {
                                let k = b.var("k");
                                let cur = b.var("cur");
                                let next = b.var("next");
                                let e1 = b.var("e1");
                                let e2 = b.var("e2");
                                let pk = b.app1(p.nat_pow2, k);
                                let dpk = b.app1(c.int_double, pk);
                                let dcur = b.app1(c.int_double, cur);
                                let c1 = b.cong(i, i, b.c0(c.int_double), pk, cur, e1);
                                b.trans(i, dpk, dcur, next, c1, e2)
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
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app2(c.int_mul, a, b.app1(p.nat_pow2, b.c0(c.nat_zero))),
                    a,
                )
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| b.app1(m.int_mul_one_right, b.var("a")))
        },
    )?;

    // 24c. int_mul_pow2_step :
    //      Π(a : Int) (k : Nat) (cur next : Int).
    //        Id Int (int_mul a (nat_pow2 k)) cur -> Id Int (int_double cur) next ->
    //        Id Int (int_mul a (nat_pow2 (S k))) next
    let int_mul_pow2_step = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("k", n, |b| {
                    b.pi("cur", i, |b| {
                        b.pi("next", i, |b| {
                            let a = b.var("a");
                            let k = b.var("k");
                            let cur = b.var("cur");
                            let next = b.var("next");
                            b.arrow(
                                b.id(i, b.app2(c.int_mul, a, b.app1(p.nat_pow2, k)), cur),
                                b.arrow(
                                    b.id(i, b.app1(c.int_double, cur), next),
                                    b.id(
                                        i,
                                        b.app2(
                                            c.int_mul,
                                            a,
                                            b.app1(p.nat_pow2, b.app1(c.nat_succ, k)),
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
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    b.lam("cur", i, |b| {
                        b.lam("next", i, |b| {
                            let e1_ty = b.id(
                                i,
                                b.app2(c.int_mul, b.var("a"), b.app1(p.nat_pow2, b.var("k"))),
                                b.var("cur"),
                            );
                            b.lam("e1", e1_ty, |b| {
                                let e2_ty =
                                    b.id(i, b.app1(c.int_double, b.var("cur")), b.var("next"));
                                b.lam("e2", e2_ty, |b| {
                                    let a = b.var("a");
                                    let k = b.var("k");
                                    let cur = b.var("cur");
                                    let next = b.var("next");
                                    let e1 = b.var("e1");
                                    let e2 = b.var("e2");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let dpk = b.app1(c.int_double, pk);
                                    let lhs = b.app2(c.int_mul, a, dpk);
                                    let s1 = b.app2(c.int_mul, dpk, a);
                                    let s2 = b.app1(c.int_double, b.app2(c.int_mul, pk, a));
                                    let s3 = b.app1(c.int_double, b.app2(c.int_mul, a, pk));
                                    let s4 = b.app1(c.int_double, cur);
                                    let p1 = b.app2(m.int_mul_comm, a, dpk);
                                    let p2 = b.app2(m.int_double_mul, pk, a);
                                    let p3 = b.cong(
                                        i,
                                        i,
                                        b.c0(c.int_double),
                                        b.app2(c.int_mul, pk, a),
                                        b.app2(c.int_mul, a, pk),
                                        b.app2(m.int_mul_comm, pk, a),
                                    );
                                    let p4 = b.cong(
                                        i,
                                        i,
                                        b.c0(c.int_double),
                                        b.app2(c.int_mul, a, pk),
                                        cur,
                                        e1,
                                    );
                                    let t1 = b.trans(i, lhs, s1, s2, p1, p2);
                                    let t2 = b.trans(i, lhs, s2, s3, t1, p3);
                                    let t3 = b.trans(i, lhs, s3, s4, t2, p4);
                                    b.trans(i, lhs, s4, next, t3, e2)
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
    let emit_bin_step = |arena: &mut TermArena,
                         declarations: &mut Vec<Declaration>,
                         is_and: bool,
                         odd_a: bool,
                         odd_y: bool| {
        let int_op = if is_and { bw.int_and } else { bw.int_or };
        let nat_op = if is_and { bw.nat_and } else { bw.nat_or };
        let bool_op = if is_and { bw.bool_and } else { bw.bool_or };
        let fa = if odd_a { c.int_odd } else { c.int_double };
        let fy = if odd_y { c.int_odd } else { c.int_double };
        let res_odd = if is_and {
            odd_a && odd_y
        } else {
            odd_a || odd_y
        };
        let fres = if res_odd { c.int_odd } else { c.int_double };
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("af", i, |b| {
                    b.pi("yf", i, |b| {
                        b.pi("rf", i, |b| {
                            b.pi("a", i, |b| {
                                b.pi("y", i, |b| {
                                    b.pi("r", i, |b| {
                                        let af = b.var("af");
                                        let yf = b.var("yf");
                                        let rf = b.var("rf");
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let r = b.var("r");
                                        b.arrow(
                                            b.id(i, af, b.app1(fa, a)),
                                            b.arrow(
                                                b.id(i, yf, b.app1(fy, y)),
                                                b.arrow(
                                                    b.id(i, b.app1(fres, r), rf),
                                                    b.arrow(
                                                        b.app2(c.int_le, z, a),
                                                        b.arrow(
                                                            b.app2(c.int_le, z, y),
                                                            b.arrow(
                                                                b.id(i, b.app2(int_op, a, y), r),
                                                                b.id(i, b.app2(int_op, af, yf), rf),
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
            |b| {
                let i = b.c0(c.int);
                let n = b.c0(c.nat);
                let two = b.two();
                let z = b.c0(c.int_zero);
                b.lam("af", i, |b| {
                    b.lam("yf", i, |b| {
                        b.lam("rf", i, |b| {
                            b.lam("a", i, |b| {
                                b.lam("y", i, |b| {
                                    b.lam("r", i, |b| {
                                        let eq_a_ty = b.id(i, b.var("af"), b.app1(fa, b.var("a")));
                                        b.lam("eq_a", eq_a_ty, |b| {
                                            let eq_y_ty =
                                                b.id(i, b.var("yf"), b.app1(fy, b.var("y")));
                                            b.lam("eq_y", eq_y_ty, |b| {
                                                let eq_r_ty =
                                                    b.id(i, b.app1(fres, b.var("r")), b.var("rf"));
                                                b.lam("eq_r", eq_r_ty, |b| {
                                                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                                                    b.lam("ha", ha_ty, |b| {
                                                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                                                        b.lam("hy", hy_ty, |b| {
                                                            let hr_ty = b.id(
                                                                i,
                                                                b.app2(
                                                                    int_op,
                                                                    b.var("a"),
                                                                    b.var("y"),
                                                                ),
                                                                b.var("r"),
                                                            );
                                                            b.lam("hr", hr_ty, |b| {
                                                                let af = b.var("af");
                                                                let yf = b.var("yf");
                                                                let rf = b.var("rf");
                                                                let a = b.var("a");
                                                                let y = b.var("y");
                                                                let r = b.var("r");
                                                                let eq_a = b.var("eq_a");
                                                                let eq_y = b.var("eq_y");
                                                                let eq_r = b.var("eq_r");
                                                                let ha = b.var("ha");
                                                                let hy = b.var("hy");
                                                                let hr = b.var("hr");
                                                                let ka = b.fst(ha);
                                                                let nka = b.app1(c.int_nonneg, ka);
                                                                let ea = b.trans(
                                                                    i,
                                                                    nka,
                                                                    b.app2(c.int_add, z, nka),
                                                                    a,
                                                                    b.sym(
                                                                        i,
                                                                        b.app2(c.int_add, z, nka),
                                                                        nka,
                                                                        b.app1(
                                                                            o.int_add_zero_left,
                                                                            nka,
                                                                        ),
                                                                    ),
                                                                    b.snd(ha),
                                                                );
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
                                                                        b.app1(
                                                                            o.int_add_zero_left,
                                                                            nky,
                                                                        ),
                                                                    ),
                                                                    b.snd(hy),
                                                                );
                                                                let ba = if odd_a {
                                                                    b.two_one()
                                                                } else {
                                                                    b.two_zero()
                                                                };
                                                                let bb = if odd_y {
                                                                    b.two_one()
                                                                } else {
                                                                    b.two_zero()
                                                                };
                                                                let nat_eq = b.apps(
                                                                    b.c0(nat_bit_op_step_cons),
                                                                    &[
                                                                        b.c0(bool_op),
                                                                        b.refl(two, b.two_zero()),
                                                                        ba,
                                                                        bb,
                                                                        ka,
                                                                        ky,
                                                                    ],
                                                                );
                                                                let base = b.cong(
                                                                    n,
                                                                    i,
                                                                    b.c0(c.int_nonneg),
                                                                    b.app2(
                                                                        nat_op,
                                                                        b.app2(
                                                                            bw.nat_bit_cons,
                                                                            ba,
                                                                            ka,
                                                                        ),
                                                                        b.app2(
                                                                            bw.nat_bit_cons,
                                                                            bb,
                                                                            ky,
                                                                        ),
                                                                    ),
                                                                    b.app2(
                                                                        bw.nat_bit_cons,
                                                                        b.app2(bool_op, ba, bb),
                                                                        b.app2(nat_op, ka, ky),
                                                                    ),
                                                                    nat_eq,
                                                                );
                                                                let step_a = b.transport(
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        let t = b.var("t");
                                                                        let nky1 =
                                                                            b.shift(nky, 0, 1);
                                                                        b.id(
                                                                            i,
                                                                            b.app2(
                                                                                int_op,
                                                                                b.app1(fa, t),
                                                                                b.app1(fy, nky1),
                                                                            ),
                                                                            b.app1(
                                                                                fres,
                                                                                b.app2(
                                                                                    int_op, t, nky1,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nka,
                                                                    a,
                                                                    ea,
                                                                    base,
                                                                );
                                                                let core_step = b.transport(
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        let t = b.var("t");
                                                                        let a1 = b.shift(a, 0, 1);
                                                                        b.id(
                                                                            i,
                                                                            b.app2(
                                                                                int_op,
                                                                                b.app1(fa, a1),
                                                                                b.app1(fy, t),
                                                                            ),
                                                                            b.app1(
                                                                                fres,
                                                                                b.app2(
                                                                                    int_op, a1, t,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nky,
                                                                    y,
                                                                    ey,
                                                                    step_a,
                                                                );
                                                                let fa_a = b.app1(fa, a);
                                                                let fy_y = b.app1(fy, y);
                                                                let p1 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            int_op,
                                                                            b.var("t"),
                                                                            b.shift(yf, 0, 1),
                                                                        )
                                                                    }),
                                                                    af,
                                                                    fa_a,
                                                                    eq_a,
                                                                );
                                                                let p2 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            int_op,
                                                                            b.shift(fa_a, 0, 1),
                                                                            b.var("t"),
                                                                        )
                                                                    }),
                                                                    yf,
                                                                    fy_y,
                                                                    eq_y,
                                                                );
                                                                let p4 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.c0(fres),
                                                                    b.app2(int_op, a, y),
                                                                    r,
                                                                    hr,
                                                                );
                                                                let lhs = b.app2(int_op, af, yf);
                                                                let s1 = b.app2(int_op, fa_a, yf);
                                                                let s2 = b.app2(int_op, fa_a, fy_y);
                                                                let s3 = b.app1(
                                                                    fres,
                                                                    b.app2(int_op, a, y),
                                                                );
                                                                let s4 = b.app1(fres, r);
                                                                let t1 =
                                                                    b.trans(i, lhs, s1, s2, p1, p2);
                                                                let t2 = b.trans(
                                                                    i, lhs, s2, s3, t1, core_step,
                                                                );
                                                                let t3 =
                                                                    b.trans(i, lhs, s3, s4, t2, p4);
                                                                b.trans(i, lhs, s4, rf, t3, eq_r)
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
    })
}
