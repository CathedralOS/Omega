use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::*;

#[allow(dead_code)]
pub(super) struct OrderPow2Laws {
    pub(super) nat_le_double: u32,
    pub(super) nat_and_fuel_le_right: u32,
    pub(super) nat_or_fuel_ge_right: u32,
    pub(super) int_and_nonneg: u32,
    pub(super) int_and_le_right: u32,
    pub(super) int_or_ge_right: u32,
    pub(super) int_or_ge_left: u32,
    pub(super) nat_le_zero_empty: u32,
    pub(super) nat_lt_of_double_lt: u32,
    pub(super) nat_half_lt_of_lt_double: u32,
    pub(super) nat_pow2_nat: u32,
    pub(super) nonneg_nat_pow2_nat: u32,
    pub(super) nat_or_lt_pow2: u32,
    pub(super) int_or_lt_pow2: u32,
}

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_order_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    p: IntegerPow2Laws,
    bw: IntegerBitwiseOps,
    nb: &NatBitLemmas,
    cz: &CommZeroLaws,
) -> Option<OrderPow2Laws> {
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
    // 25. Order helpers for nat_bit_cons:
    //     nat_le_double : Π(a y : Nat). NonNeg a <= NonNeg y -> NonNeg (nat_double a) <= NonNeg (nat_double y)
    //     nat_le_bit_cons : Π(b1 b2 : Two) (a y : Nat).
    //       (if b1 <= b2: (0,0), (0,1), (1,1)) -> NonNeg a <= NonNeg y -> NonNeg (bit_cons b1 a) <= NonNeg (bit_cons b2 y)
    let nat_le_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y)),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_double, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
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
                    b.lam(
                        "h",
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y)),
                        |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let na = b.app1(c.int_nonneg, a);
                            let ny = b.app1(c.int_nonneg, y);
                            let da = b.app1(c.int_double, na);
                            let dy = b.app1(c.int_double, ny);
                            let raw =
                                b.apps(b.c0(o.int_add_monotone_both), &[na, ny, na, ny, h, h]);
                            let e_l = b.sym(
                                i,
                                da,
                                b.app2(c.int_add, na, na),
                                b.app1(o.int_double_eq_add, na),
                            );
                            let e_r = b.sym(
                                i,
                                dy,
                                b.app2(c.int_add, ny, ny),
                                b.app1(o.int_double_eq_add, ny),
                            );
                            let s1 = b.apps(
                                b.c0(o.int_le_subst_left),
                                &[
                                    b.app2(c.int_add, na, na),
                                    da,
                                    b.app2(c.int_add, ny, ny),
                                    e_l,
                                    raw,
                                ],
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[da, b.app2(c.int_add, ny, ny), dy, e_r, s1],
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 26. nat_and_fuel_le_right : Π(f a y : Nat). NonNeg (nat_bit_op bool_and f a y) <= NonNeg y
    let nat_and_fuel_le_right = push_def(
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
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, y),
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
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, y),
                        )
                    })
                })
            });
            let z = b.lam("_a", n, |b| {
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    let ny = b.app1(c.int_nonneg, y);
                    b.ascribe(
                        b.app2(c.int_le, b.c0(c.int_zero), ny),
                        b.pair(y, b.app1(o.int_add_zero_left, ny)),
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
                            let hi = b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, ha, hy]);
                            let h_hi = b.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg hy
                            let h_dbl = b.apps(b.c0(nat_le_double), &[hi, hy, h_hi]);
                            // Prove NonNeg (bit_cons (bool_and la ly) hi) <= NonNeg (bit_cons ly hy)
                            let cm_x = b.lam("tx", two, |b| {
                                let tx = b.var("tx");
                                let ly1 = b.shift(ly, 0, 1);
                                let hi1 = b.shift(hi, 0, 1);
                                let hy1 = b.shift(hy, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(bw.nat_bit_cons, b.app2(bw.bool_and, tx, ly1), hi1),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly1, hy1)),
                                )
                            });
                            let b0 = {
                                let cm_y = b.lam("ty", two, |b| {
                                    let ty = b.var("ty");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let hy1 = b.shift(hy, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hy1)),
                                    )
                                });
                                let y1_le = b.apps(
                                    b.c0(o.int_le_trans),
                                    &[
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hy)),
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, hy)),
                                        ),
                                        h_dbl,
                                        b.app1(nat_le_succ_self, b.app1(c.nat_double, hy)),
                                    ],
                                );
                                b.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let b1 = {
                                let cm_y = b.lam("ty", two, |b| {
                                    let ty = b.var("ty");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let hy1 = b.shift(hy, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hy1)),
                                    )
                                });
                                let y1_le = b.apps(
                                    b.c0(nat_le_succ_mono),
                                    &[b.app1(c.nat_double, hi), b.app1(c.nat_double, hy), h_dbl],
                                );
                                b.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let raw = b.case_two(cm_x, b0, b1, la);
                            let eq_y = b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_bit_cons, ly, hy),
                                y,
                                b.app1(nat_reconstruct, y),
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(bw.nat_bit_cons, b.app2(bw.bool_and, la, ly), hi),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly, hy)),
                                    b.app1(c.int_nonneg, y),
                                    eq_y,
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

    // 27. nat_or_fuel_ge_right : Π(f a y : Nat). NonNeg y <= NonNeg f -> NonNeg y <= NonNeg (nat_bit_op bool_or f a y)
    let nat_or_fuel_ge_right = push_def(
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
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(
                                    c.int_nonneg,
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, a, y]),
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
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(
                                    c.int_nonneg,
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, a, y]),
                                ),
                            ),
                        )
                    })
                })
            });
            let z = b.lam("_a", n, |b| {
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.lam(
                        "hy",
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.c0(c.int_zero)),
                        |b| b.var("hy"),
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
                            let y = b.var("y");
                            b.lam(
                                "hy_le",
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, y),
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                                ),
                                |b| {
                                    let f = b.var("f");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let hy_le = b.var("hy_le");
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let hi =
                                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, ha, hy]);
                                    let h_hi = b.apps(
                                        ih,
                                        &[ha, hy, b.apps(b.c0(nat_half_le_pred), &[y, f, hy_le])],
                                    );
                                    let h_dbl = b.apps(b.c0(nat_le_double), &[hy, hi, h_hi]);
                                    let cm_x = b.lam("tx", two, |b| {
                                        let tx = b.var("tx");
                                        let ly1 = b.shift(ly, 0, 1);
                                        let hi1 = b.shift(hi, 0, 1);
                                        let hy1 = b.shift(hy, 0, 1);
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly1, hy1)),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    bw.nat_bit_cons,
                                                    b.app2(bw.bool_or, tx, ly1),
                                                    hi1,
                                                ),
                                            ),
                                        )
                                    });
                                    let b0 = {
                                        let cm_y = b.lam("ty", two, |b| {
                                            let ty = b.var("ty");
                                            let hi1 = b.shift(hi, 0, 1);
                                            let hy1 = b.shift(hy, 0, 1);
                                            b.app2(
                                                c.int_le,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hy1),
                                                ),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hi1),
                                                ),
                                            )
                                        });
                                        let y1_le = b.apps(
                                            b.c0(nat_le_succ_mono),
                                            &[
                                                b.app1(c.nat_double, hy),
                                                b.app1(c.nat_double, hi),
                                                h_dbl,
                                            ],
                                        );
                                        b.case_two(cm_y, h_dbl, y1_le, ly)
                                    };
                                    let b1 = {
                                        let cm_y = b.lam("ty", two, |b| {
                                            let ty = b.var("ty");
                                            let hi1 = b.shift(hi, 0, 1);
                                            let hy1 = b.shift(hy, 0, 1);
                                            b.app2(
                                                c.int_le,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hy1),
                                                ),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi1)),
                                                ),
                                            )
                                        });
                                        let y0_le = b.apps(
                                            b.c0(o.int_le_trans),
                                            &[
                                                b.app1(c.int_nonneg, b.app1(c.nat_double, hy)),
                                                b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                                ),
                                                h_dbl,
                                                b.app1(nat_le_succ_self, b.app1(c.nat_double, hi)),
                                            ],
                                        );
                                        let y1_le = b.apps(
                                            b.c0(nat_le_succ_mono),
                                            &[
                                                b.app1(c.nat_double, hy),
                                                b.app1(c.nat_double, hi),
                                                h_dbl,
                                            ],
                                        );
                                        b.case_two(cm_y, y0_le, y1_le, ly)
                                    };
                                    let raw = b.case_two(cm_x, b0, b1, la);
                                    let eq_y = b.cong(
                                        n,
                                        i,
                                        b.c0(c.int_nonneg),
                                        b.app2(bw.nat_bit_cons, ly, hy),
                                        y,
                                        b.app1(nat_reconstruct, y),
                                    );
                                    b.apps(
                                        b.c0(o.int_le_subst_left),
                                        &[
                                            b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly, hy)),
                                            b.app1(c.int_nonneg, y),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    bw.nat_bit_cons,
                                                    b.app2(bw.bool_or, la, ly),
                                                    hi,
                                                ),
                                            ),
                                            eq_y,
                                            raw,
                                        ],
                                    )
                                },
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

    // 28. Int-level range bounds:
    //     int_and_nonneg : Π(a y : Int). 0 <= a -> 0 <= y -> 0 <= int_and a y
    //     int_and_le_right : Π(a y : Int). 0 <= a -> 0 <= y -> int_and a y <= y
    //     int_or_ge_right : Π(a y : Int). 0 <= a -> 0 <= y -> y <= int_or a y
    //     int_or_ge_left : Π(a y : Int). 0 <= a -> 0 <= y -> a <= int_or a y
    let int_and_nonneg = push_def(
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
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, z, b.app2(bw.int_and, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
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
                                    b.app1(o.int_add_zero_left, nka),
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
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let res = b.app2(bw.nat_and, ka, ky);
                            let nres = b.app1(c.int_nonneg, res);
                            let base = b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    b.app2(
                                        c.int_le,
                                        z,
                                        b.app2(bw.int_and, b.var("t"), b.shift(nky, 0, 1)),
                                    )
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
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
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_and_le_right = push_def(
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
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, b.app2(bw.int_and, a, y), y),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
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
                                    b.app1(o.int_add_zero_left, nka),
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
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let base = b.apps(
                                b.c0(nat_and_fuel_le_right),
                                &[b.app2(c.nat_add, ka, ky), ka, ky],
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let nky1 = b.shift(nky, 0, 1);
                                    b.app2(c.int_le, b.app2(bw.int_and, b.var("t"), nky1), nky1)
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let t = b.var("t");
                                    b.app2(c.int_le, b.app2(bw.int_and, b.shift(a, 0, 1), t), t)
                                }),
                                nky,
                                y,
                                ey,
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_or_ge_right = push_def(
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
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, y, b.app2(bw.int_or, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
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
                                    b.app1(o.int_add_zero_left, nka),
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
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let base = b.apps(
                                b.c0(nat_or_fuel_ge_right),
                                &[
                                    b.app2(c.nat_add, ka, ky),
                                    ka,
                                    ky,
                                    b.app2(nat_le_add_right, ka, ky),
                                ],
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let nky1 = b.shift(nky, 0, 1);
                                    b.app2(c.int_le, nky1, b.app2(bw.int_or, b.var("t"), nky1))
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let t = b.var("t");
                                    b.app2(c.int_le, t, b.app2(bw.int_or, b.shift(a, 0, 1), t))
                                }),
                                nky,
                                y,
                                ey,
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_or_ge_left = push_def(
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
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, a, b.app2(bw.int_or, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let raw = b.apps(b.c0(int_or_ge_right), &[y, a, hy, ha]);
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    a,
                                    b.app2(bw.int_or, y, a),
                                    b.app2(bw.int_or, a, y),
                                    b.app2(int_or_comm, y, a),
                                    raw,
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 29. nat_half_lt_of_lt_double :
    //     Π(a : Nat) (y : Int). int_lt (NonNeg a) (int_double y) -> int_lt (NonNeg (nat_half a)) y
    //     Proof: NonNeg (nat_double (nat_half a)) <= NonNeg a < int_double y,
    //     write int_double y = NonNeg (nat_double (nat_half a)) + NonNeg (S k),
    //     if y <= NonNeg (nat_half a) then int_double y <= int_double (NonNeg (nat_half a)) < int_double y -> Empty!
    //     Wait: we can prove it directly without contradiction using `int_le` witness on `NonNeg (nat_half a)` vs `y`!
    //     Even cleaner: for `y = nat_pow2 k`, `y` is a `NonNeg`, so prove it on `Nat`:
    //     nat_half_lt_of_lt_double_nat : Π(a y : Nat). int_lt (NonNeg a) (NonNeg (nat_double y)) -> int_lt (NonNeg (nat_half a)) (NonNeg y)
    //     Proof by induction on `y`? Wait: if `int_add (NonNeg a) (NonNeg (S k)) = NonNeg (nat_double y)`,
    //     then `a + 1 + k = 2y`, and `2 * half a <= a`, so `2 * half a + 1 + k <= 2y`,
    //     Wait: `2 * half a + 2 <= 2y` because `2 * half a` and `2y` are BOTH EVEN!
    //     So `nat_lt_of_double_lt : Π(x y : Nat). int_lt (NonNeg (nat_double x)) (NonNeg (nat_double y)) -> int_lt (NonNeg x) (NonNeg y)`!
    //     Proof of `nat_lt_of_double_lt` by 8-line `nat_rec` on `x` (generalizing `y`):
    //       x = 0: y = 0 -> 0 < 0 (Empty!); y = S y' -> 0 < S y' (refl!).
    //       x = S x': y = 0 -> S (S (2x')) < 0 (Empty!); y = S y' -> peel two S's via `nat_le_pred_of_succ` twice -> IH x' y'!
    let nat_le_zero_empty = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.arrow(
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                        b.c0(c.int_zero),
                    ),
                    b.empty(),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                b.lam(
                    "h",
                    b.app2(c.int_le, b.app1(c.int_nonneg, sk), b.c0(c.int_zero)),
                    |b| {
                        let k = b.var("k");
                        let h = b.var("h");
                        let m = b.fst(h);
                        let eq = b.snd(h); // int_add (NonNeg (S k)) (NonNeg m) = int_zero
                        let e_add = b.app2(o.int_add_nonneg_add, b.app1(c.nat_succ, k), m);
                        let e_zero = b.trans(
                            i,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app2(c.nat_add, k, m))),
                            b.app2(
                                c.int_add,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                                b.app1(c.int_nonneg, m),
                            ),
                            b.c0(c.int_zero),
                            b.sym(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                                    b.app1(c.int_nonneg, m),
                                ),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app2(c.nat_add, k, m))),
                                e_add,
                            ),
                            eq,
                        );
                        b.apps(
                            b.c0(o.int_nonneg_succ_ne_zero),
                            &[b.app2(c.nat_add, k, m), e_zero],
                        )
                    },
                )
            })
        },
    )?;

    let nat_lt_of_double_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("x", n, |b| {
                b.pi("y", n, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, x))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, x)),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("x", n, |b| {
                b.pi("y", n, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, x))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, x)),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            });
            let z = {
                let mot_y = b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                });
                let y_z = b.lam(
                    "h",
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                        b.c0(c.int_zero),
                    ),
                    |b| b.var("h"),
                );
                let y_s = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ih_ty = b.apps(mot_y, &[k]);
                    b.lam("_ih", ih_ty, |b| {
                        let k = b.var("k");
                        let sk = b.app1(c.nat_succ, k);
                        b.lam(
                            "_h",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                                b.app1(c.int_nonneg, b.app1(c.nat_double, sk)),
                            ),
                            |b| {
                                let k = b.var("k");
                                let sk = b.app1(c.nat_succ, k);
                                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let n1 = b.app1(c.int_nonneg, one_n);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let eq = b.app2(o.int_add_nonneg_add, one_n, k);
                                b.ascribe(b.app2(c.int_le, n1, nsk), b.pair(k, eq))
                            },
                        )
                    })
                });
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.apps(nrec, &[mot_y, y_z, y_s, y])
                })
            };
            let s = b.lam("x", n, |b| {
                let x = b.var("x");
                let ih_ty = b.apps(motive, &[x]);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let sx = b.app1(c.nat_succ, x);
                    let mot_y = b.lam("y", n, |b| {
                        let sx1 = b.shift(sx, 0, 1);
                        let y = b.var("y");
                        b.arrow(
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, sx1))),
                                b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                            ),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, sx1)),
                                b.app1(c.int_nonneg, y),
                            ),
                        )
                    });
                    let y_z = b.lam(
                        "h",
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, sx))),
                            b.c0(c.int_zero),
                        ),
                        |b| {
                            let sx1 = b.shift(sx, 0, 1);
                            let h = b.var("h");
                            let emp =
                                b.apps(b.c0(nat_le_zero_empty), &[b.app1(c.nat_double, sx1), h]);
                            b.empty_elim(
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, sx1)),
                                    b.c0(c.int_zero),
                                ),
                                emp,
                            )
                        },
                    );
                    let y_s = b.lam("y", n, |b| {
                        let y = b.var("y");
                        let ih_y_ty = b.apps(b.shift(mot_y, 0, 1), &[y]);
                        b.lam("_ihy", ih_y_ty, |b| {
                            let sx2 = b.shift(sx, 0, 2);
                            let sy = b.app1(c.nat_succ, b.var("y"));
                            b.lam(
                                "h",
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app1(c.nat_double, sx2)),
                                    ),
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, sy)),
                                ),
                                |b| {
                                    let x3 = b.shift(x, 0, 3);
                                    let ih3 = b.shift(ih, 0, 3);
                                    let y = b.var("y");
                                    let h = b.var("h");
                                    let dx = b.app1(c.nat_double, x3);
                                    let dy = b.app1(c.nat_double, y);
                                    // h : S (S (S dx)) <= S (S dy) -> peel S twice
                                    let h1 = b.apps(
                                        b.c0(nat_le_pred_of_succ),
                                        &[
                                            b.app1(c.nat_succ, b.app1(c.nat_succ, dx)),
                                            b.app1(c.nat_succ, dy),
                                            h,
                                        ],
                                    );
                                    let h2 = b.apps(
                                        b.c0(nat_le_pred_of_succ),
                                        &[b.app1(c.nat_succ, dx), dy, h1],
                                    );
                                    let sub = b.apps(ih3, &[y, h2]);
                                    b.apps(
                                        b.c0(nat_le_succ_mono),
                                        &[b.app1(c.nat_succ, x3), y, sub],
                                    )
                                },
                            )
                        })
                    });
                    b.lam("y", n, |b| {
                        let y = b.var("y");
                        b.apps(
                            nrec,
                            &[
                                b.shift(mot_y, 0, 1),
                                b.shift(y_z, 0, 1),
                                b.shift(y_s, 0, 1),
                                y,
                            ],
                        )
                    })
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 30. nat_half_lt_of_lt_double :
    //     Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (nat_double y)) -> int_le (NonNeg (S (nat_half a))) (NonNeg y)
    let nat_half_lt_of_lt_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(bw.nat_half, a))),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam(
                        "h",
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let ha = b.app1(bw.nat_half, a);
                            let la = b.app1(bw.nat_lsb, a);
                            let dha = b.app1(c.nat_double, ha);
                            // NonNeg (nat_double ha) <= NonNeg (bit_cons la ha) = NonNeg a
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let ha1 = b.shift(ha, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, ha1)),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, t, ha1)),
                                )
                            });
                            let raw = b.case_two(
                                cm,
                                b.app1(o.int_le_refl, b.app1(c.int_nonneg, dha)),
                                b.app1(nat_le_succ_self, dha),
                                la,
                            );
                            let dha_le_a = b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(c.int_nonneg, dha),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la, ha)),
                                    b.app1(c.int_nonneg, a),
                                    b.cong(
                                        n,
                                        i,
                                        b.c0(c.int_nonneg),
                                        b.app2(bw.nat_bit_cons, la, ha),
                                        a,
                                        b.app1(nat_reconstruct, a),
                                    ),
                                    raw,
                                ],
                            );
                            let sdha_le_sa = b.apps(b.c0(nat_le_succ_mono), &[dha, a, dha_le_a]);
                            let sdha_le_dy = b.apps(
                                b.c0(o.int_le_trans),
                                &[
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, dha)),
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                                    sdha_le_sa,
                                    h,
                                ],
                            );
                            b.apps(b.c0(nat_lt_of_double_lt), &[ha, y, sdha_le_dy])
                        },
                    )
                })
            })
        },
    )?;

    // 31. nat_pow2_nat : Nat -> Nat (0 => 1, S k => nat_double (nat_pow2_nat k))
    //     and nonneg_nat_pow2_nat : Π(k : Nat). Id Int (NonNeg (nat_pow2_nat k)) (nat_pow2 k)
    let nat_pow2_nat = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, n)
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| n);
            let z = b.app1(c.nat_succ, b.c0(c.nat_zero));
            let s = b.lam("_k", n, |b| {
                b.lam("ih", n, |b| b.app1(c.nat_double, b.var("ih")))
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    let nonneg_nat_pow2_nat = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                    b.app1(p.nat_pow2, k),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                let k = b.var("k");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                    b.app1(p.nat_pow2, k),
                )
            });
            let z = b.refl(i, b.c0(c.int_one));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let lhs = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                let rhs = b.app1(p.nat_pow2, k);
                b.lam("ih", b.id(i, lhs, rhs), |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                        b.app1(p.nat_pow2, k),
                        ih,
                    )
                })
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    // 32. nat_or_lt_pow2 :
    //     Π(k a y : Nat).
    //       NonNeg (S a) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S y) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S (nat_or a y)) <= NonNeg (nat_pow2_nat k)
    let nat_or_lt_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, a)), pk),
                            b.arrow(
                                b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, y)), pk),
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    pk,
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
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, a)), pk),
                            b.arrow(
                                b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, y)), pk),
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    pk,
                                ),
                            ),
                        )
                    })
                })
            });
            // Base k = 0: S a <= 1 => a = 0, S y <= 1 => y = 0 => nat_or 0 0 = 0 => S 0 <= 1
            let z = b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let one = b.c0(c.int_one);
                    let ha_ty = b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a"))),
                        one,
                    );
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("y"))),
                            one,
                        );
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let nz = b.c0(c.nat_zero);
                            let a0 = b.apps(
                                b.c0(nat_eq_zero_of_le_zero),
                                &[a, b.apps(b.c0(nat_le_pred_of_succ), &[a, nz, ha])],
                            );
                            let y0 = b.apps(
                                b.c0(nat_eq_zero_of_le_zero),
                                &[y, b.apps(b.c0(nat_le_pred_of_succ), &[y, nz, hy])],
                            );
                            let e1 = b.cong(
                                n,
                                n,
                                b.lam("t", n, |b| b.app2(bw.nat_or, b.var("t"), b.shift(y, 0, 1))),
                                a,
                                nz,
                                a0,
                            );
                            let e2 = b.cong(
                                n,
                                n,
                                b.lam("t", n, |b| b.app2(bw.nat_or, nz, b.var("t"))),
                                y,
                                nz,
                                y0,
                            );
                            let e_or = b.trans(
                                n,
                                b.app2(bw.nat_or, a, y),
                                b.app2(bw.nat_or, nz, y),
                                nz,
                                e1,
                                e2,
                            );
                            let e_s = b.cong(
                                n,
                                i,
                                b.lam("t", n, |b| {
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("t")))
                                }),
                                b.app2(bw.nat_or, a, y),
                                nz,
                                e_or,
                            );
                            b.apps(
                                b.c0(o.int_le_subst_left),
                                &[
                                    one,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    one,
                                    b.sym(
                                        i,
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                        ),
                                        one,
                                        e_s,
                                    ),
                                    b.app1(o.int_le_refl, one),
                                ],
                            )
                        })
                    })
                })
            });
            // Step k = S k':
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.apps(motive, &[k]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let ha_ty = b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a"))),
                                b.app1(
                                    c.int_nonneg,
                                    b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                ),
                            );
                            b.lam("ha", ha_ty, |b| {
                                let hy_ty = b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("y"))),
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                    ),
                                );
                                b.lam("hy", hy_ty, |b| {
                                    let k = b.var("k");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let ha_le = b.var("ha");
                                    let hy_le = b.var("hy");
                                    let pk_n = b.app1(nat_pow2_nat, k);
                                    let dpk_n = b.app1(c.nat_double, pk_n);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let hi = b.app2(bw.nat_or, ha, hy);
                                    let h_ha =
                                        b.apps(b.c0(nat_half_lt_of_lt_double), &[a, pk_n, ha_le]);
                                    let h_hy =
                                        b.apps(b.c0(nat_half_lt_of_lt_double), &[y, pk_n, hy_le]);
                                    let h_hi = b.apps(ih, &[ha, hy, h_ha, h_hy]); // S hi <= pk_n
                                    // double (S hi) = S (S (double hi)) <= double pk_n
                                    let h_dbl = b.apps(
                                        b.c0(nat_le_double),
                                        &[b.app1(c.nat_succ, hi), pk_n, h_hi],
                                    );
                                    // For any bit b : Two, S (bit_cons b hi) <= S (S (double hi)) <= dpk_n
                                    let bit = b.app2(bw.bool_or, la, ly);
                                    let cm = b.lam("t", two, |b| {
                                        let t = b.var("t");
                                        let hi1 = b.shift(hi, 0, 1);
                                        let dpk1 = b.shift(dpk_n, 0, 1);
                                        b.app2(
                                            c.int_le,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, hi1)),
                                            ),
                                            b.app1(c.int_nonneg, dpk1),
                                        )
                                    });
                                    let b0 = b.apps(
                                        b.c0(o.int_le_trans),
                                        &[
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                            ),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(
                                                    c.nat_succ,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                                ),
                                            ),
                                            b.app1(c.int_nonneg, dpk_n),
                                            b.app1(
                                                nat_le_succ_self,
                                                b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                            ),
                                            h_dbl,
                                        ],
                                    );
                                    let raw = b.case_two(cm, b0, h_dbl, bit);
                                    let e_unfold = b.apps(
                                        b.c0(nat_bit_op_unfold),
                                        &[b.c0(bw.bool_or), b.refl(two, b.two_zero()), a, y],
                                    );
                                    let e_s = b.cong(
                                        n,
                                        i,
                                        b.lam("t", n, |b| {
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("t")))
                                        }),
                                        b.app2(bw.nat_bit_cons, bit, hi),
                                        b.app2(bw.nat_or, a, y),
                                        b.sym(
                                            n,
                                            b.app2(bw.nat_or, a, y),
                                            b.app2(bw.nat_bit_cons, bit, hi),
                                            e_unfold,
                                        ),
                                    );
                                    b.apps(
                                        b.c0(o.int_le_subst_left),
                                        &[
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(
                                                    c.nat_succ,
                                                    b.app2(bw.nat_bit_cons, bit, hi),
                                                ),
                                            ),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                            ),
                                            b.app1(c.int_nonneg, dpk_n),
                                            e_s,
                                            raw,
                                        ],
                                    )
                                })
                            })
                        })
                    })
                })
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    // 33. int_or_lt_pow2 :
    //     Π(k : Nat) (a y : Int).
    //       0 <= a -> int_lt a (nat_pow2 k) -> 0 <= y -> int_lt y (nat_pow2 k) -> int_lt (int_or a y) (nat_pow2 k)
    let int_or_lt_pow2 = push_def(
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
                            b.app2(c.int_le, z, a),
                            b.arrow(
                                b.app2(c.int_lt, a, pk),
                                b.arrow(
                                    b.app2(c.int_le, z, y),
                                    b.arrow(
                                        b.app2(c.int_lt, y, pk),
                                        b.app2(c.int_lt, b.app2(bw.int_or, a, y), pk),
                                    ),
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
            b.lam("k", n, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let ha_ty = b.app2(c.int_le, z, b.var("a"));
                        b.lam("ha", ha_ty, |b| {
                            let lta_ty =
                                b.app2(c.int_lt, b.var("a"), b.app1(p.nat_pow2, b.var("k")));
                            b.lam("lta", lta_ty, |b| {
                                let hy_ty = b.app2(c.int_le, z, b.var("y"));
                                b.lam("hy", hy_ty, |b| {
                                    let lty_ty = b.app2(
                                        c.int_lt,
                                        b.var("y"),
                                        b.app1(p.nat_pow2, b.var("k")),
                                    );
                                    b.lam("lty", lty_ty, |b| {
                                        let k = b.var("k");
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let ha = b.var("ha");
                                        let lta = b.var("lta");
                                        let hy = b.var("hy");
                                        let lty = b.var("lty");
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
                                                b.app1(o.int_add_zero_left, nka),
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
                                                b.app1(o.int_add_zero_left, nky),
                                            ),
                                            b.snd(hy),
                                        );
                                        let pk = b.app1(p.nat_pow2, k);
                                        let npk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                                        let epk = b.app1(nonneg_nat_pow2_nat, k);
                                        // Convert lta : a < pk -> NonNeg (S ka) <= npk
                                        let lta_n = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[a, nka, pk, b.sym(i, nka, a, ea), lta],
                                        );
                                        let lta_npk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[nka, pk, npk, b.sym(i, npk, pk, epk), lta_n],
                                        );
                                        let lea_s = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[nka, npk, lta_npk],
                                        );
                                        let lty_n = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[y, nky, pk, b.sym(i, nky, y, ey), lty],
                                        );
                                        let lty_npk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[nky, pk, npk, b.sym(i, npk, pk, epk), lty_n],
                                        );
                                        let ley_s = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[nky, npk, lty_npk],
                                        );
                                        // Note: int_add (NonNeg ka) int_one is definitionally NonNeg (S ka)!
                                        let le_or = b
                                            .apps(b.c0(nat_or_lt_pow2), &[k, ka, ky, lea_s, ley_s]);
                                        let n_or = b.app1(c.int_nonneg, b.app2(bw.nat_or, ka, ky));
                                        let lt_or_npk = b.apps(
                                            b.c0(o.int_add_one_le_to_lt),
                                            &[n_or, npk, le_or],
                                        );
                                        let lt_or_pk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[n_or, npk, pk, epk, lt_or_npk],
                                        );
                                        let s1 = b.transport(
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(
                                                    c.int_lt,
                                                    b.app2(
                                                        bw.int_or,
                                                        b.var("t"),
                                                        b.shift(nky, 0, 1),
                                                    ),
                                                    b.shift(pk, 0, 1),
                                                )
                                            }),
                                            nka,
                                            a,
                                            ea,
                                            lt_or_pk,
                                        );
                                        b.transport(
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(
                                                    c.int_lt,
                                                    b.app2(bw.int_or, b.shift(a, 0, 1), b.var("t")),
                                                    b.shift(pk, 0, 1),
                                                )
                                            }),
                                            nky,
                                            y,
                                            ey,
                                            s1,
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;
    Some(OrderPow2Laws {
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
    })
}
