// Emits non-negative range bounds for `int_and`/`int_or`, `nat_pow2_nat`, and
// `int_or_lt_pow2` (`OrderPow2Laws`).

use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::*;

pub(super) struct OrderPow2Laws {
    pub(super) nat_le_double: u32,
    pub(super) nat_and_fuel_le_right: u32,
    pub(super) int_and_nonneg: u32,
    pub(super) int_and_le_right: u32,
    pub(super) int_or_ge_right: u32,
    pub(super) int_or_ge_left: u32,
    pub(super) nat_half_lt_of_lt_double: u32,
    pub(super) nat_pow2_nat: u32, // Structural `2^k` on `Nat`, matching `NonNeg (nat_pow2_nat k) = int_pow2 (NonNeg k)`.
    pub(super) nonneg_nat_pow2_nat: u32,
    pub(super) int_or_lt_pow2: u32,
}

pub(super) fn emit_order_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    nat_bit_lemmas: &NatBitLemmas,
    comm_zero_laws: &CommZeroLaws,
) -> Option<OrderPow2Laws> {
    let NatBitLemmas {
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_right,
        nat_bit_op_unfold,
        ..
    } = *nat_bit_lemmas;
    let CommZeroLaws { int_or_comm, .. } = *comm_zero_laws;
    // 25. Order helpers for nat_bit_cons:
    //     nat_le_double : Π(a y : Nat). NonNeg a <= NonNeg y -> NonNeg (nat_double a) <= NonNeg (nat_double y)
    //     nat_le_bit_cons : Π(b1 b2 : Two) (a y : Nat).
    //       (if b1 <= b2: (0,0), (0,1), (1,1)) -> NonNeg a <= NonNeg y -> NonNeg (bit_cons b1 a) <= NonNeg (bit_cons b2 y)
    let nat_le_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_double, left_term)),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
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
                    builder.lam(
                        "h",
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let na = builder.app1(core.int_nonneg, left_term);
                            let ny = builder.app1(core.int_nonneg, right_term);
                            let da = builder.app1(core.int_double, na);
                            let dy = builder.app1(core.int_double, ny);
                            let raw = builder.apps(
                                builder.c0(order_laws.int_add_monotone_both),
                                &[na, ny, na, ny, hypothesis, hypothesis],
                            );
                            let e_l = builder.sym(
                                int_type,
                                da,
                                builder.app2(core.int_add, na, na),
                                builder.app1(order_laws.int_double_eq_add, na),
                            );
                            let e_r = builder.sym(
                                int_type,
                                dy,
                                builder.app2(core.int_add, ny, ny),
                                builder.app1(order_laws.int_double_eq_add, ny),
                            );
                            let s1 = builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[
                                    builder.app2(core.int_add, na, na),
                                    da,
                                    builder.app2(core.int_add, ny, ny),
                                    e_l,
                                    raw,
                                ],
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[da, builder.app2(core.int_add, ny, ny), dy, e_r, s1],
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
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[
                                        builder.c0(bitwise_ops.bool_and),
                                        fuel_term,
                                        left_term,
                                        right_term,
                                    ],
                                ),
                            ),
                            builder.app1(core.int_nonneg, right_term),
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
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[
                                        builder.c0(bitwise_ops.bool_and),
                                        fuel_term,
                                        left_term,
                                        right_term,
                                    ],
                                ),
                            ),
                            builder.app1(core.int_nonneg, right_term),
                        )
                    })
                })
            });
            let zero_case = builder.lam("_a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let right_term = builder.var("y");
                    let ny = builder.app1(core.int_nonneg, right_term);
                    builder.ascribe(
                        builder.app2(core.int_le, builder.c0(core.int_zero), ny),
                        builder.pair(right_term, builder.app1(order_laws.int_add_zero_left, ny)),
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
                            let high_bits = builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[builder.c0(bitwise_ops.bool_and), fuel_term, ha, hy],
                            );
                            let h_hi = builder.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg hy
                            let h_dbl =
                                builder.apps(builder.c0(nat_le_double), &[high_bits, hy, h_hi]);
                            // Prove NonNeg (bit_cons (bool_and la ly) hi) <= NonNeg (bit_cons ly hy)
                            let cm_x = builder.lam("tx", two, |builder| {
                                let tx = builder.var("tx");
                                let ly1 = builder.shift(ly, 0, 1);
                                let hi1 = builder.shift(high_bits, 0, 1);
                                let hy1 = builder.shift(hy, 0, 1);
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            builder.app2(bitwise_ops.bool_and, tx, ly1),
                                            hi1,
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(bitwise_ops.nat_bit_cons, ly1, hy1),
                                    ),
                                )
                            });
                            let b0 = {
                                let cm_y = builder.lam("ty", two, |builder| {
                                    let ty = builder.var("ty");
                                    let hi1 = builder.shift(high_bits, 0, 1);
                                    let hy1 = builder.shift(hy, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(core.nat_double, hi1),
                                        ),
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(bitwise_ops.nat_bit_cons, ty, hy1),
                                        ),
                                    )
                                });
                                let y1_le = builder.apps(
                                    builder.c0(order_laws.int_le_trans),
                                    &[
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(core.nat_double, high_bits),
                                        ),
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(core.nat_double, hy),
                                        ),
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(
                                                core.nat_succ,
                                                builder.app1(core.nat_double, hy),
                                            ),
                                        ),
                                        h_dbl,
                                        builder.app1(
                                            nat_le_succ_self,
                                            builder.app1(core.nat_double, hy),
                                        ),
                                    ],
                                );
                                builder.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let b1 = {
                                let cm_y = builder.lam("ty", two, |builder| {
                                    let ty = builder.var("ty");
                                    let hi1 = builder.shift(high_bits, 0, 1);
                                    let hy1 = builder.shift(hy, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(bitwise_ops.nat_bit_cons, ty, hi1),
                                        ),
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app2(bitwise_ops.nat_bit_cons, ty, hy1),
                                        ),
                                    )
                                });
                                let y1_le = builder.apps(
                                    builder.c0(nat_le_succ_mono),
                                    &[
                                        builder.app1(core.nat_double, high_bits),
                                        builder.app1(core.nat_double, hy),
                                        h_dbl,
                                    ],
                                );
                                builder.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let raw = builder.case_two(cm_x, b0, b1, la);
                            let eq_y = builder.cong(
                                nat_type,
                                int_type,
                                builder.c0(core.int_nonneg),
                                builder.app2(bitwise_ops.nat_bit_cons, ly, hy),
                                right_term,
                                builder.app1(nat_reconstruct, right_term),
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(
                                            bitwise_ops.nat_bit_cons,
                                            builder.app2(bitwise_ops.bool_and, la, ly),
                                            high_bits,
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(bitwise_ops.nat_bit_cons, ly, hy),
                                    ),
                                    builder.app1(core.int_nonneg, right_term),
                                    eq_y,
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

    // 27. nat_or_fuel_ge_right : Π(f a y : Nat). NonNeg y <= NonNeg f -> NonNeg y <= NonNeg (nat_bit_op bool_or f a y)
    let nat_or_fuel_ge_right = push_def(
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
                        builder.arrow(
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, right_term),
                                builder.app1(core.int_nonneg, fuel_term),
                            ),
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, right_term),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[
                                            builder.c0(bitwise_ops.bool_or),
                                            fuel_term,
                                            left_term,
                                            right_term,
                                        ],
                                    ),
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
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("f", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, right_term),
                                builder.app1(core.int_nonneg, fuel_term),
                            ),
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, right_term),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[
                                            builder.c0(bitwise_ops.bool_or),
                                            fuel_term,
                                            left_term,
                                            right_term,
                                        ],
                                    ),
                                ),
                            ),
                        )
                    })
                })
            });
            let zero_case = builder.lam("_a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let right_term = builder.var("y");
                    builder.lam(
                        "hy",
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, right_term),
                            builder.c0(core.int_zero),
                        ),
                        |builder| builder.var("hy"),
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
                            let right_term = builder.var("y");
                            builder.lam(
                                "hy_le",
                                builder.app2(
                                    core.int_le,
                                    builder.app1(core.int_nonneg, right_term),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, fuel_term),
                                    ),
                                ),
                                |builder| {
                                    let fuel_term = builder.var("f");
                                    let ih = builder.var("ih");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let hy_le = builder.var("hy_le");
                                    let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                                    let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                                    let ha = builder.app1(bitwise_ops.nat_half, left_term);
                                    let hy = builder.app1(bitwise_ops.nat_half, right_term);
                                    let high_bits = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[builder.c0(bitwise_ops.bool_or), fuel_term, ha, hy],
                                    );
                                    let h_hi = builder.apps(
                                        ih,
                                        &[
                                            ha,
                                            hy,
                                            builder.apps(
                                                builder.c0(nat_half_le_pred),
                                                &[right_term, fuel_term, hy_le],
                                            ),
                                        ],
                                    );
                                    let h_dbl = builder
                                        .apps(builder.c0(nat_le_double), &[hy, high_bits, h_hi]);
                                    let cm_x = builder.lam("tx", two, |builder| {
                                        let tx = builder.var("tx");
                                        let ly1 = builder.shift(ly, 0, 1);
                                        let hi1 = builder.shift(high_bits, 0, 1);
                                        let hy1 = builder.shift(hy, 0, 1);
                                        builder.app2(
                                            core.int_le,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(bitwise_ops.nat_bit_cons, ly1, hy1),
                                            ),
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(
                                                    bitwise_ops.nat_bit_cons,
                                                    builder.app2(bitwise_ops.bool_or, tx, ly1),
                                                    hi1,
                                                ),
                                            ),
                                        )
                                    });
                                    let b0 = {
                                        let cm_y = builder.lam("ty", two, |builder| {
                                            let ty = builder.var("ty");
                                            let hi1 = builder.shift(high_bits, 0, 1);
                                            let hy1 = builder.shift(hy, 0, 1);
                                            builder.app2(
                                                core.int_le,
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app2(bitwise_ops.nat_bit_cons, ty, hy1),
                                                ),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app2(bitwise_ops.nat_bit_cons, ty, hi1),
                                                ),
                                            )
                                        });
                                        let y1_le = builder.apps(
                                            builder.c0(nat_le_succ_mono),
                                            &[
                                                builder.app1(core.nat_double, hy),
                                                builder.app1(core.nat_double, high_bits),
                                                h_dbl,
                                            ],
                                        );
                                        builder.case_two(cm_y, h_dbl, y1_le, ly)
                                    };
                                    let b1 = {
                                        let cm_y = builder.lam("ty", two, |builder| {
                                            let ty = builder.var("ty");
                                            let hi1 = builder.shift(high_bits, 0, 1);
                                            let hy1 = builder.shift(hy, 0, 1);
                                            builder.app2(
                                                core.int_le,
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app2(bitwise_ops.nat_bit_cons, ty, hy1),
                                                ),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(
                                                        core.nat_succ,
                                                        builder.app1(core.nat_double, hi1),
                                                    ),
                                                ),
                                            )
                                        });
                                        let y0_le = builder.apps(
                                            builder.c0(order_laws.int_le_trans),
                                            &[
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(core.nat_double, hy),
                                                ),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(core.nat_double, high_bits),
                                                ),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(
                                                        core.nat_succ,
                                                        builder.app1(core.nat_double, high_bits),
                                                    ),
                                                ),
                                                h_dbl,
                                                builder.app1(
                                                    nat_le_succ_self,
                                                    builder.app1(core.nat_double, high_bits),
                                                ),
                                            ],
                                        );
                                        let y1_le = builder.apps(
                                            builder.c0(nat_le_succ_mono),
                                            &[
                                                builder.app1(core.nat_double, hy),
                                                builder.app1(core.nat_double, high_bits),
                                                h_dbl,
                                            ],
                                        );
                                        builder.case_two(cm_y, y0_le, y1_le, ly)
                                    };
                                    let raw = builder.case_two(cm_x, b0, b1, la);
                                    let eq_y = builder.cong(
                                        nat_type,
                                        int_type,
                                        builder.c0(core.int_nonneg),
                                        builder.app2(bitwise_ops.nat_bit_cons, ly, hy),
                                        right_term,
                                        builder.app1(nat_reconstruct, right_term),
                                    );
                                    builder.apps(
                                        builder.c0(order_laws.int_le_subst_left),
                                        &[
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(bitwise_ops.nat_bit_cons, ly, hy),
                                            ),
                                            builder.app1(core.int_nonneg, right_term),
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app2(
                                                    bitwise_ops.nat_bit_cons,
                                                    builder.app2(bitwise_ops.bool_or, la, ly),
                                                    high_bits,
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
            builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                builder.apps(nrec, &[motive, zero_case, succ_case, fuel_term])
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, left_term),
                        builder.arrow(
                            builder.app2(core.int_le, zero_int, right_term),
                            builder.app2(
                                core.int_le,
                                zero_int,
                                builder.app2(bitwise_ops.int_and, left_term, right_term),
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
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
                                    builder.app1(order_laws.int_add_zero_left, nka),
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
                                    builder.app1(order_laws.int_add_zero_left, nky),
                                ),
                                builder.snd(hy),
                            );
                            let result = builder.app2(bitwise_ops.nat_and, ka, ky);
                            let nres = builder.app1(core.int_nonneg, result);
                            let base = builder.ascribe(
                                builder.app2(core.int_le, zero_int, nres),
                                builder
                                    .pair(result, builder.app1(order_laws.int_add_zero_left, nres)),
                            );
                            let s1 = builder.transport(
                                int_type,
                                builder.lam("t", int_type, |builder| {
                                    builder.app2(
                                        core.int_le,
                                        zero_int,
                                        builder.app2(
                                            bitwise_ops.int_and,
                                            builder.var("t"),
                                            builder.shift(nky, 0, 1),
                                        ),
                                    )
                                }),
                                nka,
                                left_term,
                                ea,
                                base,
                            );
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, left_term),
                        builder.arrow(
                            builder.app2(core.int_le, zero_int, right_term),
                            builder.app2(
                                core.int_le,
                                builder.app2(bitwise_ops.int_and, left_term, right_term),
                                right_term,
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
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
                                    builder.app1(order_laws.int_add_zero_left, nka),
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
                                    builder.app1(order_laws.int_add_zero_left, nky),
                                ),
                                builder.snd(hy),
                            );
                            let base = builder.apps(
                                builder.c0(nat_and_fuel_le_right),
                                &[builder.app2(core.nat_add, ka, ky), ka, ky],
                            );
                            let s1 = builder.transport(
                                int_type,
                                builder.lam("t", int_type, |builder| {
                                    let nky1 = builder.shift(nky, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(bitwise_ops.int_and, builder.var("t"), nky1),
                                        nky1,
                                    )
                                }),
                                nka,
                                left_term,
                                ea,
                                base,
                            );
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, left_term),
                        builder.arrow(
                            builder.app2(core.int_le, zero_int, right_term),
                            builder.app2(
                                core.int_le,
                                right_term,
                                builder.app2(bitwise_ops.int_or, left_term, right_term),
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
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
                                    builder.app1(order_laws.int_add_zero_left, nka),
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
                                    builder.app1(order_laws.int_add_zero_left, nky),
                                ),
                                builder.snd(hy),
                            );
                            let base = builder.apps(
                                builder.c0(nat_or_fuel_ge_right),
                                &[
                                    builder.app2(core.nat_add, ka, ky),
                                    ka,
                                    ky,
                                    builder.app2(nat_le_add_right, ka, ky),
                                ],
                            );
                            let s1 = builder.transport(
                                int_type,
                                builder.lam("t", int_type, |builder| {
                                    let nky1 = builder.shift(nky, 0, 1);
                                    builder.app2(
                                        core.int_le,
                                        nky1,
                                        builder.app2(bitwise_ops.int_or, builder.var("t"), nky1),
                                    )
                                }),
                                nka,
                                left_term,
                                ea,
                                base,
                            );
                            builder.transport(
                                int_type,
                                builder.lam("t", int_type, |builder| {
                                    let target_term = builder.var("t");
                                    builder.app2(
                                        core.int_le,
                                        target_term,
                                        builder.app2(
                                            bitwise_ops.int_or,
                                            builder.shift(left_term, 0, 1),
                                            target_term,
                                        ),
                                    )
                                }),
                                nky,
                                right_term,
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
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, zero_int, left_term),
                        builder.arrow(
                            builder.app2(core.int_le, zero_int, right_term),
                            builder.app2(
                                core.int_le,
                                left_term,
                                builder.app2(bitwise_ops.int_or, left_term, right_term),
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let zero_int = builder.c0(core.int_zero);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
                            let raw = builder.apps(
                                builder.c0(int_or_ge_right),
                                &[right_term, left_term, hy, ha],
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    left_term,
                                    builder.app2(bitwise_ops.int_or, right_term, left_term),
                                    builder.app2(bitwise_ops.int_or, left_term, right_term),
                                    builder.app2(int_or_comm, right_term, left_term),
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
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                builder.arrow(
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, builder.app1(core.nat_succ, exponent_term)),
                        builder.c0(core.int_zero),
                    ),
                    builder.empty(),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                let sk = builder.app1(core.nat_succ, exponent_term);
                builder.lam(
                    "h",
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, sk),
                        builder.c0(core.int_zero),
                    ),
                    |builder| {
                        let exponent_term = builder.var("k");
                        let hypothesis = builder.var("h");
                        let motive = builder.fst(hypothesis);
                        let eq = builder.snd(hypothesis); // int_add (NonNeg (S k)) (NonNeg m) = int_zero
                        let e_add = builder.app2(
                            order_laws.int_add_nonneg_add,
                            builder.app1(core.nat_succ, exponent_term),
                            motive,
                        );
                        let e_zero = builder.trans(
                            int_type,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(
                                    core.nat_succ,
                                    builder.app2(core.nat_add, exponent_term, motive),
                                ),
                            ),
                            builder.app2(
                                core.int_add,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(core.nat_succ, exponent_term),
                                ),
                                builder.app1(core.int_nonneg, motive),
                            ),
                            builder.c0(core.int_zero),
                            builder.sym(
                                int_type,
                                builder.app2(
                                    core.int_add,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, exponent_term),
                                    ),
                                    builder.app1(core.int_nonneg, motive),
                                ),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(
                                        core.nat_succ,
                                        builder.app2(core.nat_add, exponent_term, motive),
                                    ),
                                ),
                                e_add,
                            ),
                            eq,
                        );
                        builder.apps(
                            builder.c0(order_laws.int_nonneg_succ_ne_zero),
                            &[builder.app2(core.nat_add, exponent_term, motive), e_zero],
                        )
                    },
                )
            })
        },
    )?;

    let nat_lt_of_double_lt = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("x", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder
                                    .app1(core.nat_succ, builder.app1(core.nat_double, value_term)),
                            ),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, value_term)),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("x", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder
                                    .app1(core.nat_succ, builder.app1(core.nat_double, value_term)),
                            ),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, value_term)),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                    )
                })
            });
            let zero_case = {
                let mot_y = builder.lam("y", nat_type, |builder| {
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                            ),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                            ),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                    )
                });
                let y_z = builder.lam(
                    "h",
                    builder.app2(
                        core.int_le,
                        builder.app1(
                            core.int_nonneg,
                            builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                        ),
                        builder.c0(core.int_zero),
                    ),
                    |builder| builder.var("h"),
                );
                let y_s = builder.lam("k", nat_type, |builder| {
                    let exponent_term = builder.var("k");
                    let ih_ty = builder.apps(mot_y, &[exponent_term]);
                    builder.lam("_ih", ih_ty, |builder| {
                        let exponent_term = builder.var("k");
                        let sk = builder.app1(core.nat_succ, exponent_term);
                        builder.lam(
                            "_h",
                            builder.app2(
                                core.int_le,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                                ),
                                builder.app1(core.int_nonneg, builder.app1(core.nat_double, sk)),
                            ),
                            |builder| {
                                let exponent_term = builder.var("k");
                                let sk = builder.app1(core.nat_succ, exponent_term);
                                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                                let n1 = builder.app1(core.int_nonneg, one_n);
                                let nsk = builder.app1(core.int_nonneg, sk);
                                let eq = builder.app2(
                                    order_laws.int_add_nonneg_add,
                                    one_n,
                                    exponent_term,
                                );
                                builder.ascribe(
                                    builder.app2(core.int_le, n1, nsk),
                                    builder.pair(exponent_term, eq),
                                )
                            },
                        )
                    })
                });
                builder.lam("y", nat_type, |builder| {
                    let right_term = builder.var("y");
                    builder.apps(nrec, &[mot_y, y_z, y_s, right_term])
                })
            };
            let succ_case = builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                let ih_ty = builder.apps(motive, &[value_term]);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let sx = builder.app1(core.nat_succ, value_term);
                    let mot_y = builder.lam("y", nat_type, |builder| {
                        let sx1 = builder.shift(sx, 0, 1);
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.app2(
                                core.int_le,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(core.nat_succ, builder.app1(core.nat_double, sx1)),
                                ),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(core.nat_double, right_term),
                                ),
                            ),
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, builder.app1(core.nat_succ, sx1)),
                                builder.app1(core.int_nonneg, right_term),
                            ),
                        )
                    });
                    let y_z = builder.lam(
                        "h",
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(core.nat_succ, builder.app1(core.nat_double, sx)),
                            ),
                            builder.c0(core.int_zero),
                        ),
                        |builder| {
                            let sx1 = builder.shift(sx, 0, 1);
                            let hypothesis = builder.var("h");
                            let emp = builder.apps(
                                builder.c0(nat_le_zero_empty),
                                &[builder.app1(core.nat_double, sx1), hypothesis],
                            );
                            builder.empty_elim(
                                builder.app2(
                                    core.int_le,
                                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, sx1)),
                                    builder.c0(core.int_zero),
                                ),
                                emp,
                            )
                        },
                    );
                    let y_s = builder.lam("y", nat_type, |builder| {
                        let right_term = builder.var("y");
                        let ih_y_ty = builder.apps(builder.shift(mot_y, 0, 1), &[right_term]);
                        builder.lam("_ihy", ih_y_ty, |builder| {
                            let sx2 = builder.shift(sx, 0, 2);
                            let sy = builder.app1(core.nat_succ, builder.var("y"));
                            builder.lam(
                                "h",
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(
                                            core.nat_succ,
                                            builder.app1(core.nat_double, sx2),
                                        ),
                                    ),
                                    builder
                                        .app1(core.int_nonneg, builder.app1(core.nat_double, sy)),
                                ),
                                |builder| {
                                    let x3 = builder.shift(value_term, 0, 3);
                                    let ih3 = builder.shift(ih, 0, 3);
                                    let right_term = builder.var("y");
                                    let hypothesis = builder.var("h");
                                    let dx = builder.app1(core.nat_double, x3);
                                    let dy = builder.app1(core.nat_double, right_term);
                                    // h : S (S (S dx)) <= S (S dy) -> peel S twice
                                    let h1 = builder.apps(
                                        builder.c0(nat_le_pred_of_succ),
                                        &[
                                            builder.app1(
                                                core.nat_succ,
                                                builder.app1(core.nat_succ, dx),
                                            ),
                                            builder.app1(core.nat_succ, dy),
                                            hypothesis,
                                        ],
                                    );
                                    let h2 = builder.apps(
                                        builder.c0(nat_le_pred_of_succ),
                                        &[builder.app1(core.nat_succ, dx), dy, h1],
                                    );
                                    let sub = builder.apps(ih3, &[right_term, h2]);
                                    builder.apps(
                                        builder.c0(nat_le_succ_mono),
                                        &[builder.app1(core.nat_succ, x3), right_term, sub],
                                    )
                                },
                            )
                        })
                    });
                    builder.lam("y", nat_type, |builder| {
                        let right_term = builder.var("y");
                        builder.apps(
                            nrec,
                            &[
                                builder.shift(mot_y, 0, 1),
                                builder.shift(y_z, 0, 1),
                                builder.shift(y_s, 0, 1),
                                right_term,
                            ],
                        )
                    })
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(nrec, &[motive, zero_case, succ_case, value_term])
            })
        },
    )?;

    // 30. nat_half_lt_of_lt_double :
    //     Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (nat_double y)) -> int_le (NonNeg (S (nat_half a))) (NonNeg y)
    let nat_half_lt_of_lt_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(
                                    core.nat_succ,
                                    builder.app1(bitwise_ops.nat_half, left_term),
                                ),
                            ),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                            builder
                                .app1(core.int_nonneg, builder.app1(core.nat_double, right_term)),
                        ),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let ha = builder.app1(bitwise_ops.nat_half, left_term);
                            let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                            let dha = builder.app1(core.nat_double, ha);
                            // NonNeg (nat_double ha) <= NonNeg (bit_cons la ha) = NonNeg a
                            let cm = builder.lam("t", two, |builder| {
                                let target_term = builder.var("t");
                                let ha1 = builder.shift(ha, 0, 1);
                                builder.app2(
                                    core.int_le,
                                    builder
                                        .app1(core.int_nonneg, builder.app1(core.nat_double, ha1)),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(bitwise_ops.nat_bit_cons, target_term, ha1),
                                    ),
                                )
                            });
                            let raw = builder.case_two(
                                cm,
                                builder.app1(
                                    order_laws.int_le_refl,
                                    builder.app1(core.int_nonneg, dha),
                                ),
                                builder.app1(nat_le_succ_self, dha),
                                la,
                            );
                            let dha_le_a = builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    builder.app1(core.int_nonneg, dha),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app2(bitwise_ops.nat_bit_cons, la, ha),
                                    ),
                                    builder.app1(core.int_nonneg, left_term),
                                    builder.cong(
                                        nat_type,
                                        int_type,
                                        builder.c0(core.int_nonneg),
                                        builder.app2(bitwise_ops.nat_bit_cons, la, ha),
                                        left_term,
                                        builder.app1(nat_reconstruct, left_term),
                                    ),
                                    raw,
                                ],
                            );
                            let sdha_le_sa = builder
                                .apps(builder.c0(nat_le_succ_mono), &[dha, left_term, dha_le_a]);
                            let sdha_le_dy = builder.apps(
                                builder.c0(order_laws.int_le_trans),
                                &[
                                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, dha)),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, left_term),
                                    ),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_double, right_term),
                                    ),
                                    sdha_le_sa,
                                    hypothesis,
                                ],
                            );
                            builder.apps(
                                builder.c0(nat_lt_of_double_lt),
                                &[ha, right_term, sdha_le_dy],
                            )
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
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.arrow(nat_type, nat_type)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("_", nat_type, |_| nat_type);
            let zero_proof = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
            let succ_case = builder.lam("_k", nat_type, |builder| {
                builder.lam("ih", nat_type, |builder| {
                    builder.app1(core.nat_double, builder.var("ih"))
                })
            });
            builder.lam("k", nat_type, |builder| {
                builder.apps(nrec, &[motive, zero_proof, succ_case, builder.var("k")])
            })
        },
    )?;

    let nonneg_nat_pow2_nat = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.pi("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                builder.id(
                    int_type,
                    builder.app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term)),
                    builder.app1(pow2_laws.nat_pow2, exponent_term),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                builder.id(
                    int_type,
                    builder.app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term)),
                    builder.app1(pow2_laws.nat_pow2, exponent_term),
                )
            });
            let zero_proof = builder.refl(int_type, builder.c0(core.int_one));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                let lhs = builder.app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term));
                let rhs = builder.app1(pow2_laws.nat_pow2, exponent_term);
                builder.lam("ih", builder.id(int_type, lhs, rhs), |builder| {
                    let exponent_term = builder.var("k");
                    let ih = builder.var("ih");
                    builder.cong(
                        int_type,
                        int_type,
                        builder.c0(core.int_double),
                        builder.app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term)),
                        builder.app1(pow2_laws.nat_pow2, exponent_term),
                        ih,
                    )
                })
            });
            builder.lam("k", nat_type, |builder| {
                builder.apps(nrec, &[motive, zero_proof, succ_case, builder.var("k")])
            })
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
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let exponent_term = builder.var("k");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let pk = builder
                            .app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term));
                        builder.arrow(
                            builder.app2(
                                core.int_le,
                                builder
                                    .app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                                pk,
                            ),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, right_term),
                                    ),
                                    pk,
                                ),
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(
                                            core.nat_succ,
                                            builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                        ),
                                    ),
                                    pk,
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
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("k", nat_type, |builder| {
                builder.pi("a", nat_type, |builder| {
                    builder.pi("y", nat_type, |builder| {
                        let exponent_term = builder.var("k");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let pk = builder
                            .app1(core.int_nonneg, builder.app1(nat_pow2_nat, exponent_term));
                        builder.arrow(
                            builder.app2(
                                core.int_le,
                                builder
                                    .app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                                pk,
                            ),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, right_term),
                                    ),
                                    pk,
                                ),
                                builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(
                                            core.nat_succ,
                                            builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                        ),
                                    ),
                                    pk,
                                ),
                            ),
                        )
                    })
                })
            });
            // Base k = 0: S a <= 1 => a = 0, S y <= 1 => y = 0 => nat_or 0 0 = 0 => S 0 <= 1
            let zero_case = builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let one = builder.c0(core.int_one);
                    let ha_ty = builder.app2(
                        core.int_le,
                        builder.app1(
                            core.int_nonneg,
                            builder.app1(core.nat_succ, builder.var("a")),
                        ),
                        one,
                    );
                    builder.lam("ha", ha_ty, |builder| {
                        let hy_ty = builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(core.nat_succ, builder.var("y")),
                            ),
                            one,
                        );
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
                            let nz = builder.c0(core.nat_zero);
                            let a0 = builder.apps(
                                builder.c0(nat_eq_zero_of_le_zero),
                                &[
                                    left_term,
                                    builder.apps(
                                        builder.c0(nat_le_pred_of_succ),
                                        &[left_term, nz, ha],
                                    ),
                                ],
                            );
                            let y0 = builder.apps(
                                builder.c0(nat_eq_zero_of_le_zero),
                                &[
                                    right_term,
                                    builder.apps(
                                        builder.c0(nat_le_pred_of_succ),
                                        &[right_term, nz, hy],
                                    ),
                                ],
                            );
                            let e1 = builder.cong(
                                nat_type,
                                nat_type,
                                builder.lam("t", nat_type, |builder| {
                                    builder.app2(
                                        bitwise_ops.nat_or,
                                        builder.var("t"),
                                        builder.shift(right_term, 0, 1),
                                    )
                                }),
                                left_term,
                                nz,
                                a0,
                            );
                            let e2 = builder.cong(
                                nat_type,
                                nat_type,
                                builder.lam("t", nat_type, |builder| {
                                    builder.app2(bitwise_ops.nat_or, nz, builder.var("t"))
                                }),
                                right_term,
                                nz,
                                y0,
                            );
                            let e_or = builder.trans(
                                nat_type,
                                builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                builder.app2(bitwise_ops.nat_or, nz, right_term),
                                nz,
                                e1,
                                e2,
                            );
                            let e_s = builder.cong(
                                nat_type,
                                int_type,
                                builder.lam("t", nat_type, |builder| {
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, builder.var("t")),
                                    )
                                }),
                                builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                nz,
                                e_or,
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[
                                    one,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(
                                            core.nat_succ,
                                            builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                        ),
                                    ),
                                    one,
                                    builder.sym(
                                        int_type,
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(
                                                core.nat_succ,
                                                builder.app2(
                                                    bitwise_ops.nat_or,
                                                    left_term,
                                                    right_term,
                                                ),
                                            ),
                                        ),
                                        one,
                                        e_s,
                                    ),
                                    builder.app1(order_laws.int_le_refl, one),
                                ],
                            )
                        })
                    })
                })
            });
            // Step k = S k':
            let succ_case = builder.lam("k", nat_type, |builder| {
                let exponent_term = builder.var("k");
                let ih_ty = builder.apps(motive, &[exponent_term]);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("a", nat_type, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let ha_ty = builder.app2(
                                core.int_le,
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(core.nat_succ, builder.var("a")),
                                ),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(
                                        core.nat_double,
                                        builder.app1(nat_pow2_nat, builder.var("k")),
                                    ),
                                ),
                            );
                            builder.lam("ha", ha_ty, |builder| {
                                let hy_ty = builder.app2(
                                    core.int_le,
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, builder.var("y")),
                                    ),
                                    builder.app1(
                                        core.int_nonneg,
                                        builder.app1(
                                            core.nat_double,
                                            builder.app1(nat_pow2_nat, builder.var("k")),
                                        ),
                                    ),
                                );
                                builder.lam("hy", hy_ty, |builder| {
                                    let exponent_term = builder.var("k");
                                    let ih = builder.var("ih");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let ha_le = builder.var("ha");
                                    let hy_le = builder.var("hy");
                                    let pk_n = builder.app1(nat_pow2_nat, exponent_term);
                                    let dpk_n = builder.app1(core.nat_double, pk_n);
                                    let ha = builder.app1(bitwise_ops.nat_half, left_term);
                                    let hy = builder.app1(bitwise_ops.nat_half, right_term);
                                    let la = builder.app1(bitwise_ops.nat_lsb, left_term);
                                    let ly = builder.app1(bitwise_ops.nat_lsb, right_term);
                                    let high_bits = builder.app2(bitwise_ops.nat_or, ha, hy);
                                    let h_ha = builder.apps(
                                        builder.c0(nat_half_lt_of_lt_double),
                                        &[left_term, pk_n, ha_le],
                                    );
                                    let h_hy = builder.apps(
                                        builder.c0(nat_half_lt_of_lt_double),
                                        &[right_term, pk_n, hy_le],
                                    );
                                    let h_hi = builder.apps(ih, &[ha, hy, h_ha, h_hy]); // S hi <= pk_n
                                    // double (S hi) = S (S (double hi)) <= double pk_n
                                    let h_dbl = builder.apps(
                                        builder.c0(nat_le_double),
                                        &[builder.app1(core.nat_succ, high_bits), pk_n, h_hi],
                                    );
                                    // For any bit b : Two, S (bit_cons b hi) <= S (S (double hi)) <= dpk_n
                                    let bit = builder.app2(bitwise_ops.bool_or, la, ly);
                                    let cm = builder.lam("t", two, |builder| {
                                        let target_term = builder.var("t");
                                        let hi1 = builder.shift(high_bits, 0, 1);
                                        let dpk1 = builder.shift(dpk_n, 0, 1);
                                        builder.app2(
                                            core.int_le,
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app2(
                                                        bitwise_ops.nat_bit_cons,
                                                        target_term,
                                                        hi1,
                                                    ),
                                                ),
                                            ),
                                            builder.app1(core.int_nonneg, dpk1),
                                        )
                                    });
                                    let b0 = builder.apps(
                                        builder.c0(order_laws.int_le_trans),
                                        &[
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app1(core.nat_double, high_bits),
                                                ),
                                            ),
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app1(
                                                        core.nat_succ,
                                                        builder.app1(core.nat_double, high_bits),
                                                    ),
                                                ),
                                            ),
                                            builder.app1(core.int_nonneg, dpk_n),
                                            builder.app1(
                                                nat_le_succ_self,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app1(core.nat_double, high_bits),
                                                ),
                                            ),
                                            h_dbl,
                                        ],
                                    );
                                    let raw = builder.case_two(cm, b0, h_dbl, bit);
                                    let e_unfold = builder.apps(
                                        builder.c0(nat_bit_op_unfold),
                                        &[
                                            builder.c0(bitwise_ops.bool_or),
                                            builder.refl(two, builder.two_zero()),
                                            left_term,
                                            right_term,
                                        ],
                                    );
                                    let e_s = builder.cong(
                                        nat_type,
                                        int_type,
                                        builder.lam("t", nat_type, |builder| {
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(core.nat_succ, builder.var("t")),
                                            )
                                        }),
                                        builder.app2(bitwise_ops.nat_bit_cons, bit, high_bits),
                                        builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                        builder.sym(
                                            nat_type,
                                            builder.app2(bitwise_ops.nat_or, left_term, right_term),
                                            builder.app2(bitwise_ops.nat_bit_cons, bit, high_bits),
                                            e_unfold,
                                        ),
                                    );
                                    builder.apps(
                                        builder.c0(order_laws.int_le_subst_left),
                                        &[
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app2(
                                                        bitwise_ops.nat_bit_cons,
                                                        bit,
                                                        high_bits,
                                                    ),
                                                ),
                                            ),
                                            builder.app1(
                                                core.int_nonneg,
                                                builder.app1(
                                                    core.nat_succ,
                                                    builder.app2(
                                                        bitwise_ops.nat_or,
                                                        left_term,
                                                        right_term,
                                                    ),
                                                ),
                                            ),
                                            builder.app1(core.int_nonneg, dpk_n),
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
            builder.lam("k", nat_type, |builder| {
                builder.apps(nrec, &[motive, zero_case, succ_case, builder.var("k")])
            })
        },
    )?;

    // 33. int_or_lt_pow2 :
    //     Π(k : Nat) (a y : Int).
    //       0 <= a -> int_lt a (nat_pow2 k) -> 0 <= y -> int_lt y (nat_pow2 k) -> int_lt (int_or a y) (nat_pow2 k)
    let int_or_lt_pow2 = push_def(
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
                            builder.app2(core.int_le, zero_int, left_term),
                            builder.arrow(
                                builder.app2(core.int_lt, left_term, pk),
                                builder.arrow(
                                    builder.app2(core.int_le, zero_int, right_term),
                                    builder.arrow(
                                        builder.app2(core.int_lt, right_term, pk),
                                        builder.app2(
                                            core.int_lt,
                                            builder.app2(bitwise_ops.int_or, left_term, right_term),
                                            pk,
                                        ),
                                    ),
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
            builder.lam("k", nat_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let ha_ty = builder.app2(core.int_le, zero_int, builder.var("a"));
                        builder.lam("ha", ha_ty, |builder| {
                            let lta_ty = builder.app2(
                                core.int_lt,
                                builder.var("a"),
                                builder.app1(pow2_laws.nat_pow2, builder.var("k")),
                            );
                            builder.lam("lta", lta_ty, |builder| {
                                let hy_ty = builder.app2(core.int_le, zero_int, builder.var("y"));
                                builder.lam("hy", hy_ty, |builder| {
                                    let lty_ty = builder.app2(
                                        core.int_lt,
                                        builder.var("y"),
                                        builder.app1(pow2_laws.nat_pow2, builder.var("k")),
                                    );
                                    builder.lam("lty", lty_ty, |builder| {
                                        let exponent_term = builder.var("k");
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let ha = builder.var("ha");
                                        let lta = builder.var("lta");
                                        let hy = builder.var("hy");
                                        let lty = builder.var("lty");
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
                                                builder.app1(order_laws.int_add_zero_left, nka),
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
                                                builder.app1(order_laws.int_add_zero_left, nky),
                                            ),
                                            builder.snd(hy),
                                        );
                                        let pk = builder.app1(pow2_laws.nat_pow2, exponent_term);
                                        let npk = builder.app1(
                                            core.int_nonneg,
                                            builder.app1(nat_pow2_nat, exponent_term),
                                        );
                                        let epk = builder.app1(nonneg_nat_pow2_nat, exponent_term);
                                        // Convert lta : a < pk -> NonNeg (S ka) <= npk
                                        let lta_n = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[
                                                left_term,
                                                nka,
                                                pk,
                                                builder.sym(int_type, nka, left_term, ea),
                                                lta,
                                            ],
                                        );
                                        let lta_npk = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[
                                                nka,
                                                pk,
                                                npk,
                                                builder.sym(int_type, npk, pk, epk),
                                                lta_n,
                                            ],
                                        );
                                        let lea_s = builder.apps(
                                            builder.c0(order_laws.int_lt_to_add_one_le),
                                            &[nka, npk, lta_npk],
                                        );
                                        let lty_n = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[
                                                right_term,
                                                nky,
                                                pk,
                                                builder.sym(int_type, nky, right_term, ey),
                                                lty,
                                            ],
                                        );
                                        let lty_npk = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[
                                                nky,
                                                pk,
                                                npk,
                                                builder.sym(int_type, npk, pk, epk),
                                                lty_n,
                                            ],
                                        );
                                        let ley_s = builder.apps(
                                            builder.c0(order_laws.int_lt_to_add_one_le),
                                            &[nky, npk, lty_npk],
                                        );
                                        // Note: int_add (NonNeg ka) int_one is definitionally NonNeg (S ka)!
                                        let le_or = builder.apps(
                                            builder.c0(nat_or_lt_pow2),
                                            &[exponent_term, ka, ky, lea_s, ley_s],
                                        );
                                        let n_or = builder.app1(
                                            core.int_nonneg,
                                            builder.app2(bitwise_ops.nat_or, ka, ky),
                                        );
                                        let lt_or_npk = builder.apps(
                                            builder.c0(order_laws.int_add_one_le_to_lt),
                                            &[n_or, npk, le_or],
                                        );
                                        let lt_or_pk = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[n_or, npk, pk, epk, lt_or_npk],
                                        );
                                        let s1 = builder.transport(
                                            int_type,
                                            builder.lam("t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_lt,
                                                    builder.app2(
                                                        bitwise_ops.int_or,
                                                        builder.var("t"),
                                                        builder.shift(nky, 0, 1),
                                                    ),
                                                    builder.shift(pk, 0, 1),
                                                )
                                            }),
                                            nka,
                                            left_term,
                                            ea,
                                            lt_or_pk,
                                        );
                                        builder.transport(
                                            int_type,
                                            builder.lam("t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_lt,
                                                    builder.app2(
                                                        bitwise_ops.int_or,
                                                        builder.shift(left_term, 0, 1),
                                                        builder.var("t"),
                                                    ),
                                                    builder.shift(pk, 0, 1),
                                                )
                                            }),
                                            nky,
                                            right_term,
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
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_right,
        int_or_ge_left,
        nat_half_lt_of_lt_double,
        nat_pow2_nat,
        nonneg_nat_pow2_nat,
        int_or_lt_pow2,
    })
}
