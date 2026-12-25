// Bridges binary order comparisons (`pos_cmp_acc`, `pos_lt`, `pos_le`) to `Int` order
// and emits `pos_div_rem`, `pos_isqrt_rem`, and their pure-binary uniqueness theorems.

use super::nat_div::NatDivOps;
use super::nat_isqrt::NatIsqrtOps;
use super::pos_homomorphisms::PosHomomorphisms;
use super::*;

pub(super) fn emit_pos_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
    nat_div_ops: &NatDivOps,
    nat_isqrt_ops: &NatIsqrtOps,
    pos_homomorphisms: &PosHomomorphisms,
) -> Option<BinaryDivSqrtOps> {
    let NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        nat_nonneg,
        nat_div_rem,
        nat_div_rem_unique,
        ..
    } = *nat_div_ops;
    let NatIsqrtOps {
        nat_isqrt_rem,
        nat_isqrt_rem_unique,
    } = *nat_isqrt_ops;
    let PosHomomorphisms {
        pos_to_nat,
        pos_to_nat_eq_int,
        pos_to_int_add,
        pos_to_int_mul,
        pos_to_int_pos,
    } = *pos_homomorphisms;
    let succ_double = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_double(builder, core, binary_add_laws, value_term)
    };
    let succ_odd = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_odd(builder, core, binary_add_laws, value_term)
    };
    // 21. pos_cmp_lt_sound :
    //     Π(x y : BinPos). Π(acc : Cmp3). Id Cmp3 (pos_cmp_acc x y acc) CLt ->
    //       match acc { CLt => pos_to_int x <= pos_to_int y, CEq | CGt => pos_to_int x < pos_to_int y }
    let cmp_lt_goal = |builder: &Builder<'_>,
                       accumulator: TermHandle,
                       value_term: TermHandle,
                       right_term: TermHandle| {
        let cm = builder.c0(ops.cmp3);
        let crec1 = builder.c_level(ops.cmp3_rec, 1);
        let px = builder.app1(bridge.pos_to_int, value_term);
        let py = builder.app1(bridge.pos_to_int, right_term);
        builder.apps(
            crec1,
            &[
                builder.lam("_", cm, |builder| builder.type_n(0)),
                builder.app2(core.int_le, px, py),
                builder.app2(core.int_lt, px, py),
                builder.app2(core.int_lt, px, py),
                accumulator,
            ],
        )
    };

    #[rustfmt::skip]
    let pos_cmp_lt_sound = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let cm = builder.c0(ops.cmp3);
            builder.pi("x", bin_pos_type, |builder| {
                builder.pi("y", bin_pos_type, |builder| {
                    builder.pi("acc", cm, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let accumulator = builder.var("acc");
                        builder.arrow(
                            builder.id(
                                cm,
                                builder.apps(builder.c0(ops.pos_cmp_acc), &[value_term, right_term, accumulator]),
                                builder.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(builder, accumulator, value_term, right_term),
                        )
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let cm = builder.c0(ops.cmp3);
            let prec = builder.c_level(ops.pos_rec, 0);
            let crec = builder.c_level(ops.cmp3_rec, 0);

            // Helper: `int_lt px py -> cmp_lt_goal acc x y` (works for ANY acc!)
            let lt_to_goal = |builder: &Builder<'_>,
                              accumulator: TermHandle,
                              value_term: TermHandle,
                              right_term: TermHandle,
                              hlt: TermHandle| {
                let px = builder.app1(bridge.pos_to_int, value_term);
                let py = builder.app1(bridge.pos_to_int, right_term);
                let mc = builder.lam("a_", cm, |builder| {
                    cmp_lt_goal(builder, builder.var("a_"), builder.shift(value_term, 0, 1), builder.shift(right_term, 0, 1))
                });
                let hle = builder.apps(builder.c0(order_laws.int_lt_to_le), &[px, py, hlt]);
                builder.apps(crec, &[mc, hle, hlt, hlt, accumulator])
            };
            // Helper: double_le : x <= y -> 2x <= 2y
            let double_le = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hypothesis: TermHandle| {
                let p1 = builder.apps(builder.c0(order_laws.int_add_monotone_both), &[value_term, right_term, value_term, right_term, hypothesis, hypothesis]);
                let p2 = builder.apps(
                    builder.c0(order_laws.int_le_subst_left),
                    &[
                        builder.app2(core.int_add, value_term, value_term),
                        builder.app1(core.int_double, value_term),
                        builder.app2(core.int_add, right_term, right_term),
                        builder.sym(
                            int_type,
                            builder.app1(core.int_double, value_term),
                            builder.app2(core.int_add, value_term, value_term),
                            builder.app1(order_laws.int_double_eq_add, value_term),
                        ),
                        p1,
                    ],
                );
                builder.apps(
                    builder.c0(order_laws.int_le_subst_right),
                    &[
                        builder.app1(core.int_double, value_term),
                        builder.app2(core.int_add, right_term, right_term),
                        builder.app1(core.int_double, right_term),
                        builder.sym(
                            int_type,
                            builder.app1(core.int_double, right_term),
                            builder.app2(core.int_add, right_term, right_term),
                            builder.app1(order_laws.int_double_eq_add, right_term),
                        ),
                        p2,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x + 1 < 2y  (stronger: implies BOTH 2x < 2y and 2x+1 < 2y and 2x+1 < 2y+1!)
            let odd_lt_double = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| {
                // x + 1 <= y => 2(x + 1) <= 2y, and 2(x + 1) = succ (odd x) = odd x + 1!
                let x1 = builder.app2(core.int_add, value_term, builder.c0(core.int_one));
                let p1 = double_le(builder, x1, right_term, hlt);
                builder.apps(
                    builder.c0(order_laws.int_le_subst_left),
                    &[
                        builder.app1(core.int_double, x1),
                        builder.app2(core.int_add, builder.app1(core.int_odd, value_term), builder.c0(core.int_one)),
                        builder.app1(core.int_double, right_term),
                        builder.sym(
                            int_type,
                            builder.app1(core.int_succ, builder.app1(core.int_odd, value_term)),
                            builder.app1(core.int_double, builder.app1(core.int_succ, value_term)),
                            succ_odd(builder, value_term),
                        ),
                        p1,
                    ],
                )
            };
            // Helper: double_lt_odd : x <= y -> 2x < 2y + 1
            let double_lt_odd = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hle: TermHandle| {
                // 2x <= 2y => 2x + 1 <= 2y + 1 = odd y!
                let p1 = builder.apps(
                    builder.c0(order_laws.int_add_monotone_both),
                    &[
                        builder.app1(core.int_double, value_term),
                        builder.app1(core.int_double, right_term),
                        builder.c0(core.int_one),
                        builder.c0(core.int_one),
                        double_le(builder, value_term, right_term, hle),
                        builder.app1(order_laws.int_le_refl, builder.c0(core.int_one)),
                    ],
                );
                builder.apps(
                    builder.c0(order_laws.int_le_subst_right),
                    &[
                        builder.app2(core.int_add, builder.app1(core.int_double, value_term), builder.c0(core.int_one)),
                        builder.app2(core.int_add, builder.app1(core.int_double, right_term), builder.c0(core.int_one)),
                        builder.app1(core.int_odd, right_term),
                        succ_double(builder, right_term),
                        p1,
                    ],
                )
            };
            // Helper: odd_le : x <= y -> 2x + 1 <= 2y + 1
            let odd_le = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hle: TermHandle| {
                let p1 = double_lt_odd(builder, value_term, right_term, hle);
                builder.apps(
                    builder.c0(order_laws.int_le_subst_left),
                    &[
                        builder.app2(core.int_add, builder.app1(core.int_double, value_term), builder.c0(core.int_one)),
                        builder.app1(core.int_odd, value_term),
                        builder.app1(core.int_odd, right_term),
                        succ_double(builder, value_term),
                        p1,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x < 2y
            let double_lt = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| {
                // 2x < 2x + 1 < 2y
                let p_ev = builder.app1(order_laws.int_even_before_odd, value_term);
                let p_od = odd_lt_double(builder, value_term, right_term, hlt);
                builder.apps(
                    builder.c0(order_laws.int_lt_trans),
                    &[
                        builder.app1(core.int_double, value_term),
                        builder.app1(core.int_odd, value_term),
                        builder.app1(core.int_double, right_term),
                        p_ev,
                        p_od,
                    ],
                )
            };
            // Helper: odd_lt : x < y -> 2x + 1 < 2y + 1
            let odd_lt = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| {
                let p_od = odd_lt_double(builder, value_term, right_term, hlt);
                let p_ev = builder.app1(order_laws.int_even_before_odd, right_term);
                builder.apps(
                    builder.c0(order_laws.int_lt_trans),
                    &[
                        builder.app1(core.int_odd, value_term),
                        builder.app1(core.int_double, right_term),
                        builder.app1(core.int_odd, right_term),
                        p_od,
                        p_ev,
                    ],
                )
            };

            let x_prop = |builder: &Builder<'_>, value_term: TermHandle| {
                builder.pi("y", bin_pos_type, |builder| {
                    builder.pi("acc", cm, |builder| {
                        let x2 = builder.shift(value_term, 0, 2);
                        let right_term = builder.var("y");
                        let accumulator = builder.var("acc");
                        builder.arrow(
                            builder.id(
                                cm,
                                builder.apps(builder.c0(ops.pos_cmp_acc), &[x2, right_term, accumulator]),
                                builder.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(builder, accumulator, x2, right_term),
                        )
                    })
                })
            };

            builder.lam("x", bin_pos_type, |builder| {
                let mx = builder.lam("x_", bin_pos_type, |builder| x_prop(builder, builder.var("x_")));
                // x = POne:
                let c1 = builder.lam("y", bin_pos_type, |builder| {
                    let my = builder.lam("y_", bin_pos_type, |builder| {
                        builder.pi("acc", cm, |builder| {
                            let right_term = builder.var("y_");
                            let accumulator = builder.var("acc");
                            builder.arrow(
                                builder.id(
                                    cm,
                                    builder.apps(builder.c0(ops.pos_cmp_acc), &[builder.c0(ops.pos_one), right_term, accumulator]),
                                    builder.c0(ops.cmp_lt),
                                ),
                                cmp_lt_goal(builder, accumulator, builder.c0(ops.pos_one), right_term),
                            )
                        })
                    });
                    let y1 = builder.lam("acc", cm, |builder| {
                        let ma = builder.lam("a_", cm, |builder| {
                            builder.arrow(
                                builder.id(cm, builder.var("a_"), builder.c0(ops.cmp_lt)),
                                cmp_lt_goal(builder, builder.var("a_"), builder.c0(ops.pos_one), builder.c0(ops.pos_one)),
                            )
                        });
                        let blt = builder.lam("_", builder.id(cm, builder.c0(ops.cmp_lt), builder.c0(ops.cmp_lt)), |builder| {
                            builder.app1(order_laws.int_le_refl, builder.c0(core.int_one))
                        });
                        let beq = builder.lam("h", builder.id(cm, builder.c0(ops.cmp_eq), builder.c0(ops.cmp_lt)), |builder| {
                            cmp3_disc(
                                builder,
                                ops,
                                1,
                                0,
                                builder.app2(core.int_lt, builder.c0(core.int_one), builder.c0(core.int_one)),
                                builder.var("h"),
                            )
                        });
                        let bgt = builder.lam("h", builder.id(cm, builder.c0(ops.cmp_gt), builder.c0(ops.cmp_lt)), |builder| {
                            cmp3_disc(
                                builder,
                                ops,
                                2,
                                0,
                                builder.app2(core.int_lt, builder.c0(core.int_one), builder.c0(core.int_one)),
                                builder.var("h"),
                            )
                        });
                        builder.apps(crec, &[ma, blt, beq, bgt, builder.var("acc")])
                    });
                    let y_gt1 = |builder: &Builder<'_>, odd: bool| {
                        let ctor = if odd { ops.pos_x1 } else { ops.pos_x0 };
                        builder.lam("b_", bin_pos_type, |builder| {
                            let ih_ty = builder.pi("acc", cm, |builder| {
                                let right_term = builder.var("b_");
                                let accumulator = builder.var("acc");
                                builder.arrow(
                                    builder.id(
                                        cm,
                                        builder.apps(builder.c0(ops.pos_cmp_acc), &[builder.c0(ops.pos_one), right_term, accumulator]),
                                        builder.c0(ops.cmp_lt),
                                    ),
                                    cmp_lt_goal(builder, accumulator, builder.c0(ops.pos_one), right_term),
                                )
                            });
                            builder.lam("_ihy", ih_ty, |builder| {
                                builder.lam("acc", cm, |builder| {
                                    builder.lam("_h", builder.id(cm, builder.c0(ops.cmp_lt), builder.c0(ops.cmp_lt)), |builder| {
                                        let bv = builder.var("b_");
                                        let pb = builder.app1(bridge.pos_to_int, bv);
                                        // 0 < pb => 1 <= pb => 2 <= 2*pb => 1 < 2*pb (and 1 < 2*pb + 1)
                                        let h1_le_b = builder.app1(pos_to_int_pos, bv);
                                        let h2_le_db = double_le(builder, builder.c0(core.int_one), pb, h1_le_b);
                                        let hlt_db = h2_le_db; // 1 + 1 == 2 == double 1 (Refl!)
                                        let hlt = if odd {
                                            builder.apps(
                                                builder.c0(order_laws.int_lt_trans),
                                                &[
                                                    builder.c0(core.int_one),
                                                    builder.app1(core.int_double, pb),
                                                    builder.app1(core.int_odd, pb),
                                                    hlt_db,
                                                    builder.app1(order_laws.int_even_before_odd, pb),
                                                ],
                                            )
                                        } else {
                                            hlt_db
                                        };
                                        lt_to_goal(
                                            builder,
                                            builder.var("acc"),
                                            builder.c0(ops.pos_one),
                                            builder.app1(ctor, bv),
                                            hlt,
                                        )
                                    })
                                })
                            })
                        })
                    };
                    builder.apps(prec, &[my, y1, y_gt1(builder, false), y_gt1(builder, true), builder.var("y")])
                });

                // x = PX0 a or PX1 a:
                let step_x = |builder: &Builder<'_>, x_odd: bool| {
                    let x_ctor = if x_odd { ops.pos_x1 } else { ops.pos_x0 };
                    builder.lam("a", bin_pos_type, |builder| {
                        builder.lam("ihx", x_prop(builder, builder.var("a")), |builder| {
                            builder.lam("y", bin_pos_type, |builder| {
                                let my = builder.lam("y_", bin_pos_type, |builder| {
                                    builder.pi("acc", cm, |builder| {
                                        let xa = builder.app1(x_ctor, builder.var("a"));
                                        let right_term = builder.var("y_");
                                        let accumulator = builder.var("acc");
                                        builder.arrow(
                                            builder.id(
                                                cm,
                                                builder.apps(builder.c0(ops.pos_cmp_acc), &[xa, right_term, accumulator]),
                                                builder.c0(ops.cmp_lt),
                                            ),
                                            cmp_lt_goal(builder, accumulator, xa, right_term),
                                        )
                                    })
                                });
                                // y = POne: pos_cmp_acc returns CGt -> impossible!
                                let y1 = builder.lam("acc", cm, |builder| {
                                    builder.lam("h", builder.id(cm, builder.c0(ops.cmp_gt), builder.c0(ops.cmp_lt)), |builder| {
                                        cmp3_disc(
                                            builder,
                                            ops,
                                            2,
                                            0,
                                            cmp_lt_goal(
                                                builder,
                                                builder.var("acc"),
                                                builder.app1(x_ctor, builder.var("a")),
                                                builder.c0(ops.pos_one),
                                            ),
                                            builder.var("h"),
                                        )
                                    })
                                });
                                let step_y = |builder: &Builder<'_>, y_odd: bool| {
                                    builder.lam("b_", bin_pos_type, |builder| {
                                        let ih_y = builder.pi("acc", cm, |builder| {
                                            let xa = builder.app1(x_ctor, builder.var("a"));
                                            let right_term = builder.var("b_");
                                            let accumulator = builder.var("acc");
                                            builder.arrow(
                                                builder.id(
                                                    cm,
                                                    builder.apps(builder.c0(ops.pos_cmp_acc), &[xa, right_term, accumulator]),
                                                    builder.c0(ops.cmp_lt),
                                                ),
                                                cmp_lt_goal(builder, accumulator, xa, right_term),
                                            )
                                        });
                                        builder.lam("_ihy", ih_y, |builder| {
                                            builder.lam("acc", cm, |builder| {
                                                let left_term = builder.var("a");
                                                let bv = builder.var("b_");
                                                let accumulator = builder.var("acc");
                                                let rec_acc = match (x_odd, y_odd) {
                                                    (false, false) | (true, true) => accumulator,
                                                    (false, true) => builder.c0(ops.cmp_lt),
                                                    (true, false) => builder.c0(ops.cmp_gt),
                                                };
                                                builder.lam(
                                                    "h",
                                                    builder.id(
                                                        cm,
                                                        builder.apps(
                                                            builder.c0(ops.pos_cmp_acc),
                                                            &[left_term, bv, rec_acc],
                                                        ),
                                                        builder.c0(ops.cmp_lt),
                                                    ),
                                                    |builder| {
                                                        let left_term = builder.var("a");
                                                        let bv = builder.var("b_");
                                                        let accumulator = builder.var("acc");
                                                        let pa = builder.app1(bridge.pos_to_int, left_term);
                                                        let pb = builder.app1(bridge.pos_to_int, bv);
                                                        match (x_odd, y_odd) {
                                                            (false, false) => {
                                                                let ih_res = builder.apps(
                                                                    builder.var("ihx"),
                                                                    &[bv, accumulator, builder.var("h")],
                                                                );
                                                                let ma = builder.lam("a_", cm, |builder| {
                                                                    let a1 = builder.var("a");
                                                                    let b1 = builder.var("b_");
                                                                    builder.arrow(
                                                                        cmp_lt_goal(
                                                                            builder,
                                                                            builder.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            builder,
                                                                            builder.var("a_"),
                                                                            builder.app1(ops.pos_x0, a1),
                                                                            builder.app1(ops.pos_x0, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = builder.lam(
                                                                    "p_",
                                                                    builder.app2(core.int_le, pa, pb),
                                                                    |builder| {
                                                                        double_le(
                                                                            builder,
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("a"),
                                                                            ),
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("b_"),
                                                                            ),
                                                                            builder.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = builder.lam(
                                                                    "p_",
                                                                    builder.app2(core.int_lt, pa, pb),
                                                                    |builder| {
                                                                        double_lt(
                                                                            builder,
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("a"),
                                                                            ),
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("b_"),
                                                                            ),
                                                                            builder.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                builder.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, accumulator,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (true, true) => {
                                                                let ih_res = builder.apps(
                                                                    builder.var("ihx"),
                                                                    &[bv, accumulator, builder.var("h")],
                                                                );
                                                                let ma = builder.lam("a_", cm, |builder| {
                                                                    let a1 = builder.var("a");
                                                                    let b1 = builder.var("b_");
                                                                    builder.arrow(
                                                                        cmp_lt_goal(
                                                                            builder,
                                                                            builder.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            builder,
                                                                            builder.var("a_"),
                                                                            builder.app1(ops.pos_x1, a1),
                                                                            builder.app1(ops.pos_x1, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = builder.lam(
                                                                    "p_",
                                                                    builder.app2(core.int_le, pa, pb),
                                                                    |builder| {
                                                                        odd_le(
                                                                            builder,
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("a"),
                                                                            ),
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("b_"),
                                                                            ),
                                                                            builder.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = builder.lam(
                                                                    "p_",
                                                                    builder.app2(core.int_lt, pa, pb),
                                                                    |builder| {
                                                                        odd_lt(
                                                                            builder,
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("a"),
                                                                            ),
                                                                            builder.app1(
                                                                                bridge.pos_to_int,
                                                                                builder.var("b_"),
                                                                            ),
                                                                            builder.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                builder.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, accumulator,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (false, true) => {
                                                                let hle = builder.apps(
                                                                    builder.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        builder.c0(ops.cmp_lt),
                                                                        builder.var("h"),
                                                                    ],
                                                                );
                                                                let hlt =
                                                                    double_lt_odd(builder, pa, pb, hle);
                                                                lt_to_goal(
                                                                    builder,
                                                                    accumulator,
                                                                    builder.app1(ops.pos_x0, left_term),
                                                                    builder.app1(ops.pos_x1, bv),
                                                                    hlt,
                                                                )
                                                            }
                                                            (true, false) => {
                                                                let hlt_ab = builder.apps(
                                                                    builder.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        builder.c0(ops.cmp_gt),
                                                                        builder.var("h"),
                                                                    ],
                                                                );
                                                                let hlt = odd_lt_double(
                                                                    builder, pa, pb, hlt_ab,
                                                                );
                                                                lt_to_goal(
                                                                    builder,
                                                                    accumulator,
                                                                    builder.app1(ops.pos_x1, left_term),
                                                                    builder.app1(ops.pos_x0, bv),
                                                                    hlt,
                                                                )
                                                            }
                                                        }
                                                    },
                                                )
                                            })
                                        })
                                    })
                                };
                                builder.apps(
                                    prec,
                                    &[my, y1, step_y(builder, false), step_y(builder, true), builder.var("y")],
                                )
                            })
                        })
                    })
                };

                builder.apps(
                    prec,
                    &[mx, c1, step_x(builder, false), step_x(builder, true), builder.var("x")],
                )
            })
        },
    )?;

    // 22. pos_lt_to_int_lt & pos_le_to_int_le
    #[rustfmt::skip]
    let pos_lt_to_int_lt = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let two = builder.two();
            builder.pi("x", bin_pos_type, |builder| {
                builder.pi("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(two, builder.app2(ops.pos_lt, value_term, right_term), builder.two_one()),
                        builder.app2(
                            core.int_lt,
                            builder.app1(bridge.pos_to_int, value_term),
                            builder.app1(bridge.pos_to_int, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let cm = builder.c0(ops.cmp3);
            let two = builder.two();
            let crec = builder.c_level(ops.cmp3_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.lam("h", builder.id(two, builder.app2(ops.pos_lt, value_term, right_term), builder.two_one()), |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let cmp_v = builder.apps(builder.c0(ops.pos_cmp_acc), &[value_term, right_term, builder.c0(ops.cmp_eq)]);
                        let mc = builder.lam("c_", cm, |builder| {
                            let c_ = builder.var("c_");
                            let x1 = builder.var("x");
                            let y1 = builder.var("y");
                            builder.arrow(
                                builder.id(cm, builder.shift(cmp_v, 0, 1), c_),
                                builder.arrow(
                                    builder.id(two, builder.app1(ops.cmp3_is_lt, c_), builder.two_one()),
                                    builder.app2(
                                        core.int_lt,
                                        builder.app1(bridge.pos_to_int, x1),
                                        builder.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = builder.lam("heq", builder.id(cm, cmp_v, builder.c0(ops.cmp_lt)), |builder| {
                            builder.lam("_", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                builder.apps(
                                    builder.c0(pos_cmp_lt_sound),
                                    &[builder.var("x"), builder.var("y"), builder.c0(ops.cmp_eq), builder.var("heq")],
                                )
                            })
                        });
                        let bad = |builder: &Builder<'_>, ctor: u32| {
                            builder.lam("_", builder.id(cm, cmp_v, builder.c0(ctor)), |builder| {
                                builder.lam("hz", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                    let goal = builder.app2(
                                        core.int_lt,
                                        builder.app1(bridge.pos_to_int, builder.var("x")),
                                        builder.app1(bridge.pos_to_int, builder.var("y")),
                                    );
                                    let mot = builder.lam("_tw", two, |builder| {
                                        let tw = builder.var("_tw");
                                        builder.lam("_tp", builder.id(two, builder.two_zero(), tw), |builder| {
                                            let dm = builder.lam("_b", two, |builder| builder.type_n(0));
                                            builder.case_two(
                                                dm,
                                                builder.id(two, builder.two_zero(), builder.two_zero()),
                                                builder.shift(goal, 0, 2),
                                                builder.var("_tw"),
                                            )
                                        })
                                    });
                                    builder.id_elim(
                                        mot,
                                        builder.refl(two, builder.two_zero()),
                                        builder.two_one(),
                                        builder.var("hz"),
                                    )
                                })
                            })
                        };
                        builder.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(builder, ops.cmp_eq),
                                bad(builder, ops.cmp_gt),
                                cmp_v,
                                builder.refl(cm, cmp_v),
                                builder.var("h"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let pos_le_to_int_le = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let two = builder.two();
            builder.pi("x", bin_pos_type, |builder| {
                builder.pi("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(two, builder.app2(ops.pos_le, value_term, right_term), builder.two_one()),
                        builder.app2(
                            core.int_le,
                            builder.app1(bridge.pos_to_int, value_term),
                            builder.app1(bridge.pos_to_int, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let cm = builder.c0(ops.cmp3);
            let two = builder.two();
            let crec = builder.c_level(ops.cmp3_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.lam("h", builder.id(two, builder.app2(ops.pos_le, value_term, right_term), builder.two_one()), |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let cmp_v = builder.apps(builder.c0(ops.pos_cmp_acc), &[value_term, right_term, builder.c0(ops.cmp_lt)]);
                        let mc = builder.lam("c_", cm, |builder| {
                            let c_ = builder.var("c_");
                            let x1 = builder.var("x");
                            let y1 = builder.var("y");
                            builder.arrow(
                                builder.id(cm, builder.shift(cmp_v, 0, 1), c_),
                                builder.arrow(
                                    builder.id(two, builder.app1(ops.cmp3_is_lt, c_), builder.two_one()),
                                    builder.app2(
                                        core.int_le,
                                        builder.app1(bridge.pos_to_int, x1),
                                        builder.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = builder.lam("heq", builder.id(cm, cmp_v, builder.c0(ops.cmp_lt)), |builder| {
                            builder.lam("_", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                builder.apps(
                                    builder.c0(pos_cmp_lt_sound),
                                    &[builder.var("x"), builder.var("y"), builder.c0(ops.cmp_lt), builder.var("heq")],
                                )
                            })
                        });
                        let bad = |builder: &Builder<'_>, ctor: u32| {
                            builder.lam("_", builder.id(cm, cmp_v, builder.c0(ctor)), |builder| {
                                builder.lam("hz", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                    let goal = builder.app2(
                                        core.int_le,
                                        builder.app1(bridge.pos_to_int, builder.var("x")),
                                        builder.app1(bridge.pos_to_int, builder.var("y")),
                                    );
                                    let mot = builder.lam("_tw", two, |builder| {
                                        let tw = builder.var("_tw");
                                        builder.lam("_tp", builder.id(two, builder.two_zero(), tw), |builder| {
                                            let dm = builder.lam("_b", two, |builder| builder.type_n(0));
                                            builder.case_two(
                                                dm,
                                                builder.id(two, builder.two_zero(), builder.two_zero()),
                                                builder.shift(goal, 0, 2),
                                                builder.var("_tw"),
                                            )
                                        })
                                    });
                                    builder.id_elim(
                                        mot,
                                        builder.refl(two, builder.two_zero()),
                                        builder.two_one(),
                                        builder.var("hz"),
                                    )
                                })
                            })
                        };
                        builder.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(builder, ops.cmp_eq),
                                bad(builder, ops.cmp_gt),
                                cmp_v,
                                builder.refl(cm, cmp_v),
                                builder.var("h"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 23. pos_div_rem & pos_div_rem_unique; pos_isqrt_rem & pos_isqrt_rem_unique!
    let np_to_bdr = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(nat_pair_ty), builder.c0(bin_div_rem_ty)),
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let bdr = builder.c0(bin_div_rem_ty);
            let nprec = builder.c_level(np_rec, 0);
            builder.lam("p_", nat_pair_type, |builder| {
                let motive = builder.lam("_", nat_pair_type, |_| bdr);
                let br = builder.lam("q", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        builder.app2(
                            bin_div_rem_mk,
                            builder.app1(
                                bridge.int_to_bin,
                                builder.app1(core.int_nonneg, builder.var("q")),
                            ),
                            builder.app1(
                                bridge.int_to_bin,
                                builder.app1(core.int_nonneg, builder.var("r")),
                            ),
                        )
                    })
                });
                builder.apps(nprec, &[motive, br, builder.var("p_")])
            })
        },
    )?;

    let pos_div_rem = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(ops.bin_pos),
                builder.arrow(builder.c0(ops.bin_pos), builder.c0(bin_div_rem_ty)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b_", bin_pos_type, |builder| {
                    builder.app1(
                        np_to_bdr,
                        builder.app2(
                            nat_div_rem,
                            builder.app1(pos_to_nat, builder.var("a")),
                            builder.app1(pos_to_nat, builder.var("b_")),
                        ),
                    )
                })
            })
        },
    )?;

    let pos_isqrt_rem = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ops.bin_pos), builder.c0(bin_div_rem_ty)),
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            builder.lam("a", bin_pos_type, |builder| {
                builder.app1(
                    np_to_bdr,
                    builder.app1(nat_isqrt_rem, builder.app1(pos_to_nat, builder.var("a"))),
                )
            })
        },
    )?;

    // Helper: `bin_to_int_eq_add_nonneg`: given `bin_add (BPos x) r = BPos a` and `r = BZero | BPos rp`,
    // produce `int_add (pos_to_int x) (bin_to_int r) = pos_to_int a`!
    // Even simpler: eliminate `r : BinInt` directly inside `pos_div_rem_unique` and `pos_isqrt_rem_unique`!
    #[rustfmt::skip]
    let pos_div_rem_unique = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let bi = builder.c0(ops.bin_int);
            let two = builder.two();
            let bdr = builder.c0(bin_div_rem_ty);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b_", bin_pos_type, |builder| {
                    builder.pi("q", bin_pos_type, |builder| {
                        builder.pi("r", bi, |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b_");
                            let quotient_term = builder.var("q");
                            let remainder_term = builder.var("r");
                            let qb = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, quotient_term, bv));
                            builder.arrow(
                                builder.id(
                                    bi,
                                    builder.app2(arith.bin_add, qb, remainder_term),
                                    builder.app1(ops.bin_pos_ctor, left_term),
                                ),
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(ops.bin_le, builder.c0(ops.bin_zero), remainder_term),
                                        builder.two_one(),
                                    ),
                                    builder.arrow(
                                        builder.id(
                                            two,
                                            builder.app2(ops.bin_lt, remainder_term, builder.app1(ops.bin_pos_ctor, bv)),
                                            builder.two_one(),
                                        ),
                                        builder.id(
                                            bdr,
                                            builder.app2(pos_div_rem, left_term, bv),
                                            builder.app2(bin_div_rem_mk, builder.app1(ops.bin_pos_ctor, quotient_term), remainder_term),
                                        ),
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let bi = builder.c0(ops.bin_int);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let two = builder.two();
            let bdr = builder.c0(bin_div_rem_ty);
            let brec = builder.c_level(ops.bin_int_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b_", bin_pos_type, |builder| {
                    builder.lam("q", bin_pos_type, |builder| {
                        builder.lam("r", bi, |builder| {
                            let mr = builder.lam("r_", bi, |builder| {
                                let left_term = builder.var("a");
                                let bv = builder.var("b_");
                                let quotient_term = builder.var("q");
                                let remainder_term = builder.var("r_");
                                let qb = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, quotient_term, bv));
                                builder.arrow(
                                    builder.id(
                                        bi,
                                        builder.app2(arith.bin_add, qb, remainder_term),
                                        builder.app1(ops.bin_pos_ctor, left_term),
                                    ),
                                    builder.arrow(
                                        builder.id(
                                            two,
                                            builder.app2(ops.bin_le, builder.c0(ops.bin_zero), remainder_term),
                                            builder.two_one(),
                                        ),
                                        builder.arrow(
                                            builder.id(
                                                two,
                                                builder.app2(ops.bin_lt, remainder_term, builder.app1(ops.bin_pos_ctor, bv)),
                                                builder.two_one(),
                                            ),
                                            builder.id(
                                                bdr,
                                                builder.app2(pos_div_rem, left_term, bv),
                                                builder.app2(
                                                    bin_div_rem_mk,
                                                    builder.app1(ops.bin_pos_ctor, quotient_term),
                                                    remainder_term,
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            });
                            // Case r = BZero:
                            let rz = {
                                let left_term = builder.var("a");
                                let bv = builder.var("b_");
                                let quotient_term = builder.var("q");
                                let qb = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, quotient_term, bv));
                                builder.lam("heq", builder.id(bi, qb, builder.app1(ops.bin_pos_ctor, left_term)), |builder| {
                                    builder.lam("_hge", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                        builder.lam("_hlt", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                            let left_term = builder.var("a");
                                            let bv = builder.var("b_");
                                            let quotient_term = builder.var("q");
                                            let an = builder.app1(pos_to_nat, left_term);
                                            let bn = builder.app1(pos_to_nat, bv);
                                            let qn = builder.app1(pos_to_nat, quotient_term);
                                            let na = builder.app1(core.int_nonneg, an);
                                            let nb = builder.app1(core.int_nonneg, bn);
                                            let nq = builder.app1(core.int_nonneg, qn);
                                            let pa = builder.app1(bridge.pos_to_int, left_term);
                                            let pb = builder.app1(bridge.pos_to_int, bv);
                                            let pq = builder.app1(bridge.pos_to_int, quotient_term);
                                            let e_mul_l = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("_w", int_type, |builder| {
                                                    builder.app2(
                                                        core.int_mul,
                                                        builder.var("_w"),
                                                        builder.shift(nb, 0, 1),
                                                    )
                                                }),
                                                nq,
                                                pq,
                                                builder.app1(pos_to_nat_eq_int, quotient_term),
                                            );
                                            let e_mul_r = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("_w", int_type, |builder| {
                                                    builder.app2(
                                                        core.int_mul,
                                                        builder.shift(pq, 0, 1),
                                                        builder.var("_w"),
                                                    )
                                                }),
                                                nb,
                                                pb,
                                                builder.app1(pos_to_nat_eq_int, bv),
                                            );
                                            let e_mul_bin = builder.sym(
                                                int_type,
                                                builder.app1(
                                                    bridge.pos_to_int,
                                                    builder.app2(arith.pos_mul, quotient_term, bv),
                                                ),
                                                builder.app2(core.int_mul, pq, pb),
                                                builder.app2(pos_to_int_mul, quotient_term, bv),
                                            );
                                            let e_heq = builder.cong(
                                                bi,
                                                int_type,
                                                builder.c0(bridge.bin_to_int),
                                                builder.app1(
                                                    ops.bin_pos_ctor,
                                                    builder.app2(arith.pos_mul, quotient_term, bv),
                                                ),
                                                builder.app1(ops.bin_pos_ctor, left_term),
                                                builder.var("heq"),
                                            );
                                            let eq_int = builder.trans_chain(
                                                int_type,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app2(core.int_mul, nq, nb),
                                                    builder.c0(core.int_zero),
                                                ),
                                                &[
                                                    (
                                                        builder.app2(core.int_mul, nq, nb),
                                                        builder.app1(
                                                            order_laws.int_add_zero_right,
                                                            builder.app2(core.int_mul, nq, nb),
                                                        ),
                                                    ),
                                                    (builder.app2(core.int_mul, pq, nb), e_mul_l),
                                                    (builder.app2(core.int_mul, pq, pb), e_mul_r),
                                                    (
                                                        builder.app1(
                                                            bridge.pos_to_int,
                                                            builder.app2(arith.pos_mul, quotient_term, bv),
                                                        ),
                                                        e_mul_bin,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        builder.sym(
                                                            int_type,
                                                            na,
                                                            pa,
                                                            builder.app1(pos_to_nat_eq_int, left_term),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let lt_b = builder.apps(
                                                builder.c0(order_laws.int_lt_subst_right),
                                                &[
                                                    builder.c0(core.int_zero),
                                                    pb,
                                                    nb,
                                                    builder.sym(int_type, nb, pb, builder.app1(pos_to_nat_eq_int, bv)),
                                                    builder.app1(pos_to_int_pos, bv),
                                                ],
                                            );
                                            let eq_np = builder.apps(
                                                builder.c0(nat_div_rem_unique),
                                                &[an, bn, qn, builder.c0(core.nat_zero), eq_int, lt_b],
                                            );
                                            let s1 = builder.cong(
                                                nat_pair_type,
                                                bdr,
                                                builder.c0(np_to_bdr),
                                                builder.app2(nat_div_rem, an, bn),
                                                builder.app2(np_mk, qn, builder.c0(core.nat_zero)),
                                                eq_np,
                                            );
                                            // int_to_bin (NonNeg qn) = int_to_bin (pos_to_int q) = BPos q
                                            let eq_q_bin = builder.trans(
                                                bi,
                                                builder.app1(bridge.int_to_bin, nq),
                                                builder.app1(bridge.int_to_bin, pq),
                                                builder.app1(ops.bin_pos_ctor, quotient_term),
                                                builder.cong(
                                                    int_type,
                                                    bi,
                                                    builder.c0(bridge.int_to_bin),
                                                    nq,
                                                    pq,
                                                    builder.app1(pos_to_nat_eq_int, quotient_term),
                                                ),
                                                builder.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    builder.app1(ops.bin_pos_ctor, quotient_term),
                                                ),
                                            );
                                            let s2 = builder.cong(
                                                bi,
                                                bdr,
                                                builder.lam("_w", bi, |builder| {
                                                    builder.app2(
                                                        bin_div_rem_mk,
                                                        builder.var("_w"),
                                                        builder.c0(ops.bin_zero),
                                                    )
                                                }),
                                                builder.app1(bridge.int_to_bin, nq),
                                                builder.app1(ops.bin_pos_ctor, quotient_term),
                                                eq_q_bin,
                                            );
                                            builder.trans(
                                                bdr,
                                                builder.app2(pos_div_rem, left_term, bv),
                                                builder.app2(
                                                    bin_div_rem_mk,
                                                    builder.app1(bridge.int_to_bin, nq),
                                                    builder.c0(ops.bin_zero),
                                                ),
                                                builder.app2(
                                                    bin_div_rem_mk,
                                                    builder.app1(ops.bin_pos_ctor, quotient_term),
                                                    builder.c0(ops.bin_zero),
                                                ),
                                                s1,
                                                s2,
                                            )
                                        })
                                    })
                                })
                            };
                            // Case r = BPos rp:
                            let rp_br = builder.lam("rp", bin_pos_type, |builder| {
                                let left_term = builder.var("a");
                                let bv = builder.var("b_");
                                let quotient_term = builder.var("q");
                                let rp = builder.var("rp");
                                let qb_r = builder.app1(
                                    ops.bin_pos_ctor,
                                    builder.app2(arith.pos_add, builder.app2(arith.pos_mul, quotient_term, bv), rp),
                                );
                                builder.lam("heq", builder.id(bi, qb_r, builder.app1(ops.bin_pos_ctor, left_term)), |builder| {
                                    builder.lam("_hge", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                        let rp = builder.var("rp");
                                        let bv = builder.var("b_");
                                        builder.lam(
                                            "hlt",
                                            builder.id(two, builder.app2(ops.pos_lt, rp, bv), builder.two_one()),
                                            |builder| {
                                                let left_term = builder.var("a");
                                                let bv = builder.var("b_");
                                                let quotient_term = builder.var("q");
                                                let rp = builder.var("rp");
                                                let an = builder.app1(pos_to_nat, left_term);
                                                let bn = builder.app1(pos_to_nat, bv);
                                                let qn = builder.app1(pos_to_nat, quotient_term);
                                                let rn = builder.app1(pos_to_nat, rp);
                                                let na = builder.app1(core.int_nonneg, an);
                                                let nb = builder.app1(core.int_nonneg, bn);
                                                let nq = builder.app1(core.int_nonneg, qn);
                                                let nr = builder.app1(core.int_nonneg, rn);
                                                let pa = builder.app1(bridge.pos_to_int, left_term);
                                                let pb = builder.app1(bridge.pos_to_int, bv);
                                                let pq = builder.app1(bridge.pos_to_int, quotient_term);
                                                let pr = builder.app1(bridge.pos_to_int, rp);
                                                let qb_p = builder.app2(arith.pos_mul, quotient_term, bv);
                                                let e_q = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    builder.lam("_w", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app2(
                                                                core.int_mul,
                                                                builder.var("_w"),
                                                                builder.shift(nb, 0, 1),
                                                            ),
                                                            builder.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nq,
                                                    pq,
                                                    builder.app1(pos_to_nat_eq_int, quotient_term),
                                                );
                                                let e_b = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    builder.lam("_w", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app2(
                                                                core.int_mul,
                                                                builder.shift(pq, 0, 1),
                                                                builder.var("_w"),
                                                            ),
                                                            builder.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nb,
                                                    pb,
                                                    builder.app1(pos_to_nat_eq_int, bv),
                                                );
                                                let e_r = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    builder.lam("_w", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app2(
                                                                core.int_mul,
                                                                builder.shift(pq, 0, 1),
                                                                builder.shift(pb, 0, 1),
                                                            ),
                                                            builder.var("_w"),
                                                        )
                                                    }),
                                                    nr,
                                                    pr,
                                                    builder.app1(pos_to_nat_eq_int, rp),
                                                );
                                                let e_mul = builder.cong(
                                                    int_type,
                                                    int_type,
                                                    builder.lam("_w", int_type, |builder| {
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.var("_w"),
                                                            builder.shift(pr, 0, 1),
                                                        )
                                                    }),
                                                    builder.app2(core.int_mul, pq, pb),
                                                    builder.app1(bridge.pos_to_int, qb_p),
                                                    builder.sym(
                                                        int_type,
                                                        builder.app1(bridge.pos_to_int, qb_p),
                                                        builder.app2(core.int_mul, pq, pb),
                                                        builder.app2(pos_to_int_mul, quotient_term, bv),
                                                    ),
                                                );
                                                let e_add = builder.sym(
                                                    int_type,
                                                    builder.app1(
                                                        bridge.pos_to_int,
                                                        builder.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(bridge.pos_to_int, qb_p),
                                                        pr,
                                                    ),
                                                    builder.app2(pos_to_int_add, qb_p, rp),
                                                );
                                                let e_heq = builder.cong(
                                                    bi,
                                                    int_type,
                                                    builder.c0(bridge.bin_to_int),
                                                    builder.app1(
                                                        ops.bin_pos_ctor,
                                                        builder.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    builder.app1(ops.bin_pos_ctor, left_term),
                                                    builder.var("heq"),
                                                );
                                                let eq_int = builder.trans_chain(
                                                    int_type,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app2(core.int_mul, nq, nb),
                                                        nr,
                                                    ),
                                                    &[
                                                        (
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_mul, pq, nb),
                                                                nr,
                                                            ),
                                                            e_q,
                                                        ),
                                                        (
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_mul, pq, pb),
                                                                nr,
                                                            ),
                                                            e_b,
                                                        ),
                                                        (
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_mul, pq, pb),
                                                                pr,
                                                            ),
                                                            e_r,
                                                        ),
                                                        (
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.app1(bridge.pos_to_int, qb_p),
                                                                pr,
                                                            ),
                                                            e_mul,
                                                        ),
                                                        (
                                                            builder.app1(
                                                                bridge.pos_to_int,
                                                                builder.app2(arith.pos_add, qb_p, rp),
                                                            ),
                                                            e_add,
                                                        ),
                                                        (pa, e_heq),
                                                        (
                                                            na,
                                                            builder.sym(
                                                                int_type,
                                                                na,
                                                                pa,
                                                                builder.app1(pos_to_nat_eq_int, left_term),
                                                            ),
                                                        ),
                                                    ],
                                                );
                                                let lt_pr = builder.apps(
                                                    builder.c0(pos_lt_to_int_lt),
                                                    &[rp, bv, builder.var("hlt")],
                                                );
                                                let lt_1 = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_left),
                                                    &[
                                                        pr,
                                                        nr,
                                                        pb,
                                                        builder.sym(
                                                            int_type,
                                                            nr,
                                                            pr,
                                                            builder.app1(pos_to_nat_eq_int, rp),
                                                        ),
                                                        lt_pr,
                                                    ],
                                                );
                                                let lt_nr = builder.apps(
                                                    builder.c0(order_laws.int_lt_subst_right),
                                                    &[
                                                        nr,
                                                        pb,
                                                        nb,
                                                        builder.sym(
                                                            int_type,
                                                            nb,
                                                            pb,
                                                            builder.app1(pos_to_nat_eq_int, bv),
                                                        ),
                                                        lt_1,
                                                    ],
                                                );
                                                let eq_np = builder.apps(
                                                    builder.c0(nat_div_rem_unique),
                                                    &[an, bn, qn, rn, eq_int, lt_nr],
                                                );
                                                let s1 = builder.cong(
                                                    nat_pair_type,
                                                    bdr,
                                                    builder.c0(np_to_bdr),
                                                    builder.app2(nat_div_rem, an, bn),
                                                    builder.app2(np_mk, qn, rn),
                                                    eq_np,
                                                );
                                                let eq_q_bin = builder.trans(
                                                    bi,
                                                    builder.app1(bridge.int_to_bin, nq),
                                                    builder.app1(bridge.int_to_bin, pq),
                                                    builder.app1(ops.bin_pos_ctor, quotient_term),
                                                    builder.cong(
                                                        int_type,
                                                        bi,
                                                        builder.c0(bridge.int_to_bin),
                                                        nq,
                                                        pq,
                                                        builder.app1(pos_to_nat_eq_int, quotient_term),
                                                    ),
                                                    builder.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        builder.app1(ops.bin_pos_ctor, quotient_term),
                                                    ),
                                                );
                                                let eq_r_bin = builder.trans(
                                                    bi,
                                                    builder.app1(bridge.int_to_bin, nr),
                                                    builder.app1(bridge.int_to_bin, pr),
                                                    builder.app1(ops.bin_pos_ctor, rp),
                                                    builder.cong(
                                                        int_type,
                                                        bi,
                                                        builder.c0(bridge.int_to_bin),
                                                        nr,
                                                        pr,
                                                        builder.app1(pos_to_nat_eq_int, rp),
                                                    ),
                                                    builder.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        builder.app1(ops.bin_pos_ctor, rp),
                                                    ),
                                                );
                                                let s2 = builder.cong(
                                                    bi,
                                                    bdr,
                                                    builder.lam("_w", bi, |builder| {
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.var("_w"),
                                                            builder.app1(
                                                                bridge.int_to_bin,
                                                                builder.shift(nr, 0, 1),
                                                            ),
                                                        )
                                                    }),
                                                    builder.app1(bridge.int_to_bin, nq),
                                                    builder.app1(ops.bin_pos_ctor, quotient_term),
                                                    eq_q_bin,
                                                );
                                                let s3 = builder.cong(
                                                    bi,
                                                    bdr,
                                                    builder.lam("_w", bi, |builder| {
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.app1(ops.bin_pos_ctor, builder.var("q")),
                                                            builder.var("_w"),
                                                        )
                                                    }),
                                                    builder.app1(bridge.int_to_bin, nr),
                                                    builder.app1(ops.bin_pos_ctor, rp),
                                                    eq_r_bin,
                                                );
                                                builder.trans_chain(
                                                    bdr,
                                                    builder.app2(pos_div_rem, left_term, bv),
                                                    &[
                                                        (
                                                            builder.app2(
                                                                bin_div_rem_mk,
                                                                builder.app1(bridge.int_to_bin, nq),
                                                                builder.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s1,
                                                        ),
                                                        (
                                                            builder.app2(
                                                                bin_div_rem_mk,
                                                                builder.app1(ops.bin_pos_ctor, quotient_term),
                                                                builder.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s2,
                                                        ),
                                                        (
                                                            builder.app2(
                                                                bin_div_rem_mk,
                                                                builder.app1(ops.bin_pos_ctor, quotient_term),
                                                                builder.app1(ops.bin_pos_ctor, rp),
                                                            ),
                                                            s3,
                                                        ),
                                                    ],
                                                )
                                            },
                                        )
                                    })
                                })
                            });
                            // Case r = BNeg rn: bin_le BZero (BNeg rn) = Zero = One -> impossible!
                            let rn_br = builder.lam("rn", bin_pos_type, |builder| {
                                let left_term = builder.var("a");
                                let bv = builder.var("b_");
                                let quotient_term = builder.var("q");
                                let rn = builder.var("rn");
                                let qb = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, quotient_term, bv));
                                builder.lam(
                                    "_heq",
                                    builder.id(
                                        bi,
                                        builder.app2(arith.bin_add, qb, builder.app1(ops.bin_neg_ctor, rn)),
                                        builder.app1(ops.bin_pos_ctor, left_term),
                                    ),
                                    |builder| {
                                        builder.lam("hz", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                            builder.lam(
                                                "_hlt",
                                                builder.id(two, builder.two_one(), builder.two_one()),
                                                |builder| {
                                                    let goal = builder.id(
                                                        bdr,
                                                        builder.app2(
                                                            pos_div_rem,
                                                            builder.var("a"),
                                                            builder.var("b_"),
                                                        ),
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.app1(ops.bin_pos_ctor, builder.var("q")),
                                                            builder.app1(ops.bin_neg_ctor, builder.var("rn")),
                                                        ),
                                                    );
                                                    let mot = builder.lam("_tw", two, |builder| {
                                                        let tw = builder.var("_tw");
                                                        builder.lam(
                                                            "_tp",
                                                            builder.id(two, builder.two_zero(), tw),
                                                            |builder| {
                                                                let dm = builder.lam("_b", two, |builder| {
                                                                    builder.type_n(0)
                                                                });
                                                                builder.case_two(
                                                                    dm,
                                                                    builder.id(
                                                                        two,
                                                                        builder.two_zero(),
                                                                        builder.two_zero(),
                                                                    ),
                                                                    builder.shift(goal, 0, 2),
                                                                    builder.var("_tw"),
                                                                )
                                                            },
                                                        )
                                                    });
                                                    builder.id_elim(
                                                        mot,
                                                        builder.refl(two, builder.two_zero()),
                                                        builder.two_one(),
                                                        builder.var("hz"),
                                                    )
                                                },
                                            )
                                        })
                                    },
                                )
                            });
                            builder.apps(brec, &[mr, rz, rp_br, rn_br, builder.var("r")])
                        })
                    })
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let pos_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let bi = builder.c0(ops.bin_int);
            let two = builder.two();
            let bdr = builder.c0(bin_div_rem_ty);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("s", bin_pos_type, |builder| {
                    builder.pi("r", bi, |builder| {
                        let left_term = builder.var("a");
                        let sqrt_term = builder.var("s");
                        let remainder_term = builder.var("r");
                        let s2 = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, sqrt_term, sqrt_term));
                        builder.arrow(
                            builder.id(
                                bi,
                                builder.app2(arith.bin_add, s2, remainder_term),
                                builder.app1(ops.bin_pos_ctor, left_term),
                            ),
                            builder.arrow(
                                builder.id(two, builder.app2(ops.bin_le, builder.c0(ops.bin_zero), remainder_term), builder.two_one()),
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(
                                            ops.bin_le,
                                            remainder_term,
                                            builder.app1(ops.bin_pos_ctor, builder.app1(ops.pos_x0, sqrt_term)),
                                        ),
                                        builder.two_one(),
                                    ),
                                    builder.id(
                                        bdr,
                                        builder.app1(pos_isqrt_rem, left_term),
                                        builder.app2(bin_div_rem_mk, builder.app1(ops.bin_pos_ctor, sqrt_term), remainder_term),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let bi = builder.c0(ops.bin_int);
            let int_type = builder.c0(core.int);
            let nat_pair_type = builder.c0(nat_pair_ty);
            let two = builder.two();
            let bdr = builder.c0(bin_div_rem_ty);
            let brec = builder.c_level(ops.bin_int_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("s", bin_pos_type, |builder| {
                    builder.lam("r", bi, |builder| {
                        let mr = builder.lam("r_", bi, |builder| {
                            let left_term = builder.var("a");
                            let sqrt_term = builder.var("s");
                            let remainder_term = builder.var("r_");
                            let s2 = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, sqrt_term, sqrt_term));
                            builder.arrow(
                                builder.id(
                                    bi,
                                    builder.app2(arith.bin_add, s2, remainder_term),
                                    builder.app1(ops.bin_pos_ctor, left_term),
                                ),
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(ops.bin_le, builder.c0(ops.bin_zero), remainder_term),
                                        builder.two_one(),
                                    ),
                                    builder.arrow(
                                        builder.id(
                                            two,
                                            builder.app2(
                                                ops.bin_le,
                                                remainder_term,
                                                builder.app1(ops.bin_pos_ctor, builder.app1(ops.pos_x0, sqrt_term)),
                                            ),
                                            builder.two_one(),
                                        ),
                                        builder.id(
                                            bdr,
                                            builder.app1(pos_isqrt_rem, left_term),
                                            builder.app2(bin_div_rem_mk, builder.app1(ops.bin_pos_ctor, sqrt_term), remainder_term),
                                        ),
                                    ),
                                ),
                            )
                        });
                        // Case r = BZero:
                        let rz = {
                            let left_term = builder.var("a");
                            let sqrt_term = builder.var("s");
                            let s2 = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, sqrt_term, sqrt_term));
                            builder.lam("heq", builder.id(bi, s2, builder.app1(ops.bin_pos_ctor, left_term)), |builder| {
                                builder.lam("_hge", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                    builder.lam("_hle", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                        let left_term = builder.var("a");
                                        let sqrt_term = builder.var("s");
                                        let an = builder.app1(pos_to_nat, left_term);
                                        let sn = builder.app1(pos_to_nat, sqrt_term);
                                        let na = builder.app1(core.int_nonneg, an);
                                        let ns = builder.app1(core.int_nonneg, sn);
                                        let pa = builder.app1(bridge.pos_to_int, left_term);
                                        let ps = builder.app1(bridge.pos_to_int, sqrt_term);
                                        let e_sq = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_w", int_type, |builder| {
                                                builder.app2(core.int_mul, builder.var("_w"), builder.var("_w"))
                                            }),
                                            ns,
                                            ps,
                                            builder.app1(pos_to_nat_eq_int, sqrt_term),
                                        );
                                        let e_mul_bin = builder.sym(
                                            int_type,
                                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, sqrt_term, sqrt_term)),
                                            builder.app2(core.int_mul, ps, ps),
                                            builder.app2(pos_to_int_mul, sqrt_term, sqrt_term),
                                        );
                                        let e_heq = builder.cong(
                                            bi,
                                            int_type,
                                            builder.c0(bridge.bin_to_int),
                                            builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, sqrt_term, sqrt_term)),
                                            builder.app1(ops.bin_pos_ctor, left_term),
                                            builder.var("heq"),
                                        );
                                        let eq_int = builder.trans_chain(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app2(core.int_mul, ns, ns),
                                                builder.c0(core.int_zero),
                                            ),
                                            &[
                                                (
                                                    builder.app2(core.int_mul, ns, ns),
                                                    builder.app1(
                                                        order_laws.int_add_zero_right,
                                                        builder.app2(core.int_mul, ns, ns),
                                                    ),
                                                ),
                                                (builder.app2(core.int_mul, ps, ps), e_sq),
                                                (
                                                    builder.app1(
                                                        bridge.pos_to_int,
                                                        builder.app2(arith.pos_mul, sqrt_term, sqrt_term),
                                                    ),
                                                    e_mul_bin,
                                                ),
                                                (pa, e_heq),
                                                (
                                                    na,
                                                    builder.sym(int_type, na, pa, builder.app1(pos_to_nat_eq_int, left_term)),
                                                ),
                                            ],
                                        );
                                        let le_2s = builder.app1(nat_nonneg, builder.app1(core.nat_double, sn));
                                        let eq_np = builder.apps(
                                            builder.c0(nat_isqrt_rem_unique),
                                            &[an, sn, builder.c0(core.nat_zero), eq_int, le_2s],
                                        );
                                        let s1 = builder.cong(
                                            nat_pair_type,
                                            bdr,
                                            builder.c0(np_to_bdr),
                                            builder.app1(nat_isqrt_rem, an),
                                            builder.app2(np_mk, sn, builder.c0(core.nat_zero)),
                                            eq_np,
                                        );
                                        let eq_s_bin = builder.trans(
                                            bi,
                                            builder.app1(bridge.int_to_bin, ns),
                                            builder.app1(bridge.int_to_bin, ps),
                                            builder.app1(ops.bin_pos_ctor, sqrt_term),
                                            builder.cong(
                                                int_type,
                                                bi,
                                                builder.c0(bridge.int_to_bin),
                                                ns,
                                                ps,
                                                builder.app1(pos_to_nat_eq_int, sqrt_term),
                                            ),
                                            builder.app1(
                                                bridge.int_to_bin_bin_to_int,
                                                builder.app1(ops.bin_pos_ctor, sqrt_term),
                                            ),
                                        );
                                        let s2 = builder.cong(
                                            bi,
                                            bdr,
                                            builder.lam("_w", bi, |builder| {
                                                builder.app2(
                                                    bin_div_rem_mk,
                                                    builder.var("_w"),
                                                    builder.c0(ops.bin_zero),
                                                )
                                            }),
                                            builder.app1(bridge.int_to_bin, ns),
                                            builder.app1(ops.bin_pos_ctor, sqrt_term),
                                            eq_s_bin,
                                        );
                                        builder.trans(
                                            bdr,
                                            builder.app1(pos_isqrt_rem, left_term),
                                            builder.app2(
                                                bin_div_rem_mk,
                                                builder.app1(bridge.int_to_bin, ns),
                                                builder.c0(ops.bin_zero),
                                            ),
                                            builder.app2(
                                                bin_div_rem_mk,
                                                builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                builder.c0(ops.bin_zero),
                                            ),
                                            s1,
                                            s2,
                                        )
                                    })
                                })
                            })
                        };
                        // Case r = BPos rp:
                        let rp_br = builder.lam("rp", bin_pos_type, |builder| {
                            let left_term = builder.var("a");
                            let sqrt_term = builder.var("s");
                            let rp = builder.var("rp");
                            let s2_r = builder.app1(
                                ops.bin_pos_ctor,
                                builder.app2(arith.pos_add, builder.app2(arith.pos_mul, sqrt_term, sqrt_term), rp),
                            );
                            builder.lam("heq", builder.id(bi, s2_r, builder.app1(ops.bin_pos_ctor, left_term)), |builder| {
                                builder.lam("_hge", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                    let rp = builder.var("rp");
                                    let sqrt_term = builder.var("s");
                                    builder.lam(
                                        "hle",
                                        builder.id(
                                            two,
                                            builder.app2(ops.pos_le, rp, builder.app1(ops.pos_x0, sqrt_term)),
                                            builder.two_one(),
                                        ),
                                        |builder| {
                                            let left_term = builder.var("a");
                                            let sqrt_term = builder.var("s");
                                            let rp = builder.var("rp");
                                            let an = builder.app1(pos_to_nat, left_term);
                                            let sn = builder.app1(pos_to_nat, sqrt_term);
                                            let rn = builder.app1(pos_to_nat, rp);
                                            let na = builder.app1(core.int_nonneg, an);
                                            let ns = builder.app1(core.int_nonneg, sn);
                                            let nr = builder.app1(core.int_nonneg, rn);
                                            let pa = builder.app1(bridge.pos_to_int, left_term);
                                            let ps = builder.app1(bridge.pos_to_int, sqrt_term);
                                            let pr = builder.app1(bridge.pos_to_int, rp);
                                            let s2_p = builder.app2(arith.pos_mul, sqrt_term, sqrt_term);
                                            let e_sq = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("_w", int_type, |builder| {
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app2(core.int_mul, builder.var("_w"), builder.var("_w")),
                                                        builder.shift(nr, 0, 1),
                                                    )
                                                }),
                                                ns,
                                                ps,
                                                builder.app1(pos_to_nat_eq_int, sqrt_term),
                                            );
                                            let e_r = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("_w", int_type, |builder| {
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app2(
                                                            core.int_mul,
                                                            builder.shift(ps, 0, 1),
                                                            builder.shift(ps, 0, 1),
                                                        ),
                                                        builder.var("_w"),
                                                    )
                                                }),
                                                nr,
                                                pr,
                                                builder.app1(pos_to_nat_eq_int, rp),
                                            );
                                            let e_mul = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("_w", int_type, |builder| {
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.var("_w"),
                                                        builder.shift(pr, 0, 1),
                                                    )
                                                }),
                                                builder.app2(core.int_mul, ps, ps),
                                                builder.app1(bridge.pos_to_int, s2_p),
                                                builder.sym(
                                                    int_type,
                                                    builder.app1(bridge.pos_to_int, s2_p),
                                                    builder.app2(core.int_mul, ps, ps),
                                                    builder.app2(pos_to_int_mul, sqrt_term, sqrt_term),
                                                ),
                                            );
                                            let e_add = builder.sym(
                                                int_type,
                                                builder.app1(
                                                    bridge.pos_to_int,
                                                    builder.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app1(bridge.pos_to_int, s2_p),
                                                    pr,
                                                ),
                                                builder.app2(pos_to_int_add, s2_p, rp),
                                            );
                                            let e_heq = builder.cong(
                                                bi,
                                                int_type,
                                                builder.c0(bridge.bin_to_int),
                                                builder.app1(
                                                    ops.bin_pos_ctor,
                                                    builder.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                builder.app1(ops.bin_pos_ctor, left_term),
                                                builder.var("heq"),
                                            );
                                            let eq_int = builder.trans_chain(
                                                int_type,
                                                builder.app2(core.int_add, builder.app2(core.int_mul, ns, ns), nr),
                                                &[
                                                    (
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app2(core.int_mul, ps, ps),
                                                            nr,
                                                        ),
                                                        e_sq,
                                                    ),
                                                    (
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app2(core.int_mul, ps, ps),
                                                            pr,
                                                        ),
                                                        e_r,
                                                    ),
                                                    (
                                                        builder.app2(
                                                            core.int_add,
                                                            builder.app1(bridge.pos_to_int, s2_p),
                                                            pr,
                                                        ),
                                                        e_mul,
                                                    ),
                                                    (
                                                        builder.app1(
                                                            bridge.pos_to_int,
                                                            builder.app2(arith.pos_add, s2_p, rp),
                                                        ),
                                                        e_add,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        builder.sym(
                                                            int_type,
                                                            na,
                                                            pa,
                                                            builder.app1(pos_to_nat_eq_int, left_term),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let le_pr = builder.apps(
                                                builder.c0(pos_le_to_int_le),
                                                &[rp, builder.app1(ops.pos_x0, sqrt_term), builder.var("hle")],
                                            );
                                            let le_1 = builder.apps(
                                                builder.c0(order_laws.int_le_subst_left),
                                                &[
                                                    pr,
                                                    nr,
                                                    builder.app1(core.int_double, ps),
                                                    builder.sym(int_type, nr, pr, builder.app1(pos_to_nat_eq_int, rp)),
                                                    le_pr,
                                                ],
                                            );
                                            let le_nr = builder.apps(
                                                builder.c0(order_laws.int_le_subst_right),
                                                &[
                                                    nr,
                                                    builder.app1(core.int_double, ps),
                                                    builder.app1(core.int_double, ns),
                                                    builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("_w", int_type, |builder| {
                                                            builder.app1(core.int_double, builder.var("_w"))
                                                        }),
                                                        ps,
                                                        ns,
                                                        builder.sym(
                                                            int_type,
                                                            ns,
                                                            ps,
                                                            builder.app1(pos_to_nat_eq_int, sqrt_term),
                                                        ),
                                                    ),
                                                    le_1,
                                                ],
                                            );
                                            let eq_np = builder.apps(
                                                builder.c0(nat_isqrt_rem_unique),
                                                &[an, sn, rn, eq_int, le_nr],
                                            );
                                            let s1 = builder.cong(
                                                nat_pair_type,
                                                bdr,
                                                builder.c0(np_to_bdr),
                                                builder.app1(nat_isqrt_rem, an),
                                                builder.app2(np_mk, sn, rn),
                                                eq_np,
                                            );
                                            let eq_s_bin = builder.trans(
                                                bi,
                                                builder.app1(bridge.int_to_bin, ns),
                                                builder.app1(bridge.int_to_bin, ps),
                                                builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                builder.cong(
                                                    int_type,
                                                    bi,
                                                    builder.c0(bridge.int_to_bin),
                                                    ns,
                                                    ps,
                                                    builder.app1(pos_to_nat_eq_int, sqrt_term),
                                                ),
                                                builder.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                ),
                                            );
                                            let eq_r_bin = builder.trans(
                                                bi,
                                                builder.app1(bridge.int_to_bin, nr),
                                                builder.app1(bridge.int_to_bin, pr),
                                                builder.app1(ops.bin_pos_ctor, rp),
                                                builder.cong(
                                                    int_type,
                                                    bi,
                                                    builder.c0(bridge.int_to_bin),
                                                    nr,
                                                    pr,
                                                    builder.app1(pos_to_nat_eq_int, rp),
                                                ),
                                                builder.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    builder.app1(ops.bin_pos_ctor, rp),
                                                ),
                                            );
                                            let s2 = builder.cong(
                                                bi,
                                                bdr,
                                                builder.lam("_w", bi, |builder| {
                                                    builder.app2(
                                                        bin_div_rem_mk,
                                                        builder.var("_w"),
                                                        builder.app1(
                                                            bridge.int_to_bin,
                                                            builder.shift(nr, 0, 1),
                                                        ),
                                                    )
                                                }),
                                                builder.app1(bridge.int_to_bin, ns),
                                                builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                eq_s_bin,
                                            );
                                            let s3 = builder.cong(
                                                bi,
                                                bdr,
                                                builder.lam("_w", bi, |builder| {
                                                    builder.app2(
                                                        bin_div_rem_mk,
                                                        builder.app1(ops.bin_pos_ctor, builder.var("s")),
                                                        builder.var("_w"),
                                                    )
                                                }),
                                                builder.app1(bridge.int_to_bin, nr),
                                                builder.app1(ops.bin_pos_ctor, rp),
                                                eq_r_bin,
                                            );
                                            builder.trans_chain(
                                                bdr,
                                                builder.app1(pos_isqrt_rem, left_term),
                                                &[
                                                    (
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.app1(bridge.int_to_bin, ns),
                                                            builder.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s1,
                                                    ),
                                                    (
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                            builder.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s2,
                                                    ),
                                                    (
                                                        builder.app2(
                                                            bin_div_rem_mk,
                                                            builder.app1(ops.bin_pos_ctor, sqrt_term),
                                                            builder.app1(ops.bin_pos_ctor, rp),
                                                        ),
                                                        s3,
                                                    ),
                                                ],
                                            )
                                        },
                                    )
                                })
                            })
                        });
                        // Case r = BNeg rn: impossible!
                        let rn_br = builder.lam("rn", bin_pos_type, |builder| {
                            let left_term = builder.var("a");
                            let sqrt_term = builder.var("s");
                            let rn = builder.var("rn");
                            let s2 = builder.app1(ops.bin_pos_ctor, builder.app2(arith.pos_mul, sqrt_term, sqrt_term));
                            builder.lam(
                                "_heq",
                                builder.id(
                                    bi,
                                    builder.app2(arith.bin_add, s2, builder.app1(ops.bin_neg_ctor, rn)),
                                    builder.app1(ops.bin_pos_ctor, left_term),
                                ),
                                |builder| {
                                    builder.lam("hz", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                        builder.lam("_hle", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                            let goal = builder.id(
                                                bdr,
                                                builder.app1(pos_isqrt_rem, builder.var("a")),
                                                builder.app2(
                                                    bin_div_rem_mk,
                                                    builder.app1(ops.bin_pos_ctor, builder.var("s")),
                                                    builder.app1(ops.bin_neg_ctor, builder.var("rn")),
                                                ),
                                            );
                                            let mot = builder.lam("_tw", two, |builder| {
                                                let tw = builder.var("_tw");
                                                builder.lam("_tp", builder.id(two, builder.two_zero(), tw), |builder| {
                                                    let dm = builder.lam("_b", two, |builder| builder.type_n(0));
                                                    builder.case_two(
                                                        dm,
                                                        builder.id(two, builder.two_zero(), builder.two_zero()),
                                                        builder.shift(goal, 0, 2),
                                                        builder.var("_tw"),
                                                    )
                                                })
                                            });
                                            builder.id_elim(
                                                mot,
                                                builder.refl(two, builder.two_zero()),
                                                builder.two_one(),
                                                builder.var("hz"),
                                            )
                                        })
                                    })
                                },
                            )
                        });
                        builder.apps(brec, &[mr, rz, rp_br, rn_br, builder.var("r")])
                    })
                })
            })
        },
    )?;

    Some(BinaryDivSqrtOps {
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        pos_div_rem,
        pos_div_rem_unique,
        pos_isqrt_rem,
        pos_isqrt_rem_unique,
    })
}
