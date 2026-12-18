// Bridges binary order comparisons (`pos_cmp_acc`, `pos_lt`, `pos_le`) to `Int` order
// and emits `pos_div_rem`, `pos_isqrt_rem`, and their pure-binary uniqueness theorems.

use super::nat_div::NatDivOps;
use super::nat_isqrt::NatIsqrtOps;
use super::pos_homomorphisms::PosHomomorphisms;
use super::*;

pub(super) fn emit_pos_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    ba: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
    nd: &NatDivOps,
    ni: &NatIsqrtOps,
    ph: &PosHomomorphisms,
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
    } = *nd;
    let NatIsqrtOps {
        nat_isqrt_rem,
        nat_isqrt_rem_unique,
    } = *ni;
    let PosHomomorphisms {
        pos_to_nat,
        pos_to_nat_eq_int,
        pos_to_int_add,
        pos_to_int_mul,
        pos_to_int_pos,
    } = *ph;
    let succ_double = |b: &Builder<'_>, x: TermHandle| super::succ_double(b, c, ba, x);
    let succ_odd = |b: &Builder<'_>, x: TermHandle| super::succ_odd(b, c, ba, x);
    // 21. pos_cmp_lt_sound :
    //     Π(x y : BinPos). Π(acc : Cmp3). Id Cmp3 (pos_cmp_acc x y acc) CLt ->
    //       match acc { CLt => pos_to_int x <= pos_to_int y, CEq | CGt => pos_to_int x < pos_to_int y }
    let cmp_lt_goal = |b: &Builder<'_>, acc: TermHandle, x: TermHandle, y: TermHandle| {
        let cm = b.c0(ops.cmp3);
        let crec1 = b.c_level(ops.cmp3_rec, 1);
        let px = b.app1(bridge.pos_to_int, x);
        let py = b.app1(bridge.pos_to_int, y);
        b.apps(
            crec1,
            &[
                b.lam("_", cm, |b| b.type_n(0)),
                b.app2(c.int_le, px, py),
                b.app2(c.int_lt, px, py),
                b.app2(c.int_lt, px, py),
                acc,
            ],
        )
    };

    let pos_cmp_lt_sound = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    b.pi("acc", cm, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let acc = b.var("acc");
                        b.arrow(
                            b.id(
                                cm,
                                b.apps(b.c0(ops.pos_cmp_acc), &[x, y, acc]),
                                b.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(b, acc, x, y),
                        )
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let cm = b.c0(ops.cmp3);
            let prec = b.c_level(ops.pos_rec, 0);
            let crec = b.c_level(ops.cmp3_rec, 0);

            // Helper: `int_lt px py -> cmp_lt_goal acc x y` (works for ANY acc!)
            let lt_to_goal = |b: &Builder<'_>,
                              acc: TermHandle,
                              x: TermHandle,
                              y: TermHandle,
                              hlt: TermHandle| {
                let px = b.app1(bridge.pos_to_int, x);
                let py = b.app1(bridge.pos_to_int, y);
                let mc = b.lam("a_", cm, |b| {
                    cmp_lt_goal(b, b.var("a_"), b.shift(x, 0, 1), b.shift(y, 0, 1))
                });
                let hle = b.apps(b.c0(o.int_lt_to_le), &[px, py, hlt]);
                b.apps(crec, &[mc, hle, hlt, hlt, acc])
            };
            // Helper: double_le : x <= y -> 2x <= 2y
            let double_le = |b: &Builder<'_>, x: TermHandle, y: TermHandle, h: TermHandle| {
                let p1 = b.apps(b.c0(o.int_add_monotone_both), &[x, y, x, y, h, h]);
                let p2 = b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app2(c.int_add, x, x),
                        b.app1(c.int_double, x),
                        b.app2(c.int_add, y, y),
                        b.sym(
                            i,
                            b.app1(c.int_double, x),
                            b.app2(c.int_add, x, x),
                            b.app1(o.int_double_eq_add, x),
                        ),
                        p1,
                    ],
                );
                b.apps(
                    b.c0(o.int_le_subst_right),
                    &[
                        b.app1(c.int_double, x),
                        b.app2(c.int_add, y, y),
                        b.app1(c.int_double, y),
                        b.sym(
                            i,
                            b.app1(c.int_double, y),
                            b.app2(c.int_add, y, y),
                            b.app1(o.int_double_eq_add, y),
                        ),
                        p2,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x + 1 < 2y  (stronger: implies BOTH 2x < 2y and 2x+1 < 2y and 2x+1 < 2y+1!)
            let odd_lt_double = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                // x + 1 <= y => 2(x + 1) <= 2y, and 2(x + 1) = succ (odd x) = odd x + 1!
                let x1 = b.app2(c.int_add, x, b.c0(c.int_one));
                let p1 = double_le(b, x1, y, hlt);
                b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app1(c.int_double, x1),
                        b.app2(c.int_add, b.app1(c.int_odd, x), b.c0(c.int_one)),
                        b.app1(c.int_double, y),
                        b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_odd, x)),
                            b.app1(c.int_double, b.app1(c.int_succ, x)),
                            succ_odd(b, x),
                        ),
                        p1,
                    ],
                )
            };
            // Helper: double_lt_odd : x <= y -> 2x < 2y + 1
            let double_lt_odd = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hle: TermHandle| {
                // 2x <= 2y => 2x + 1 <= 2y + 1 = odd y!
                let p1 = b.apps(
                    b.c0(o.int_add_monotone_both),
                    &[
                        b.app1(c.int_double, x),
                        b.app1(c.int_double, y),
                        b.c0(c.int_one),
                        b.c0(c.int_one),
                        double_le(b, x, y, hle),
                        b.app1(o.int_le_refl, b.c0(c.int_one)),
                    ],
                );
                b.apps(
                    b.c0(o.int_le_subst_right),
                    &[
                        b.app2(c.int_add, b.app1(c.int_double, x), b.c0(c.int_one)),
                        b.app2(c.int_add, b.app1(c.int_double, y), b.c0(c.int_one)),
                        b.app1(c.int_odd, y),
                        succ_double(b, y),
                        p1,
                    ],
                )
            };
            // Helper: odd_le : x <= y -> 2x + 1 <= 2y + 1
            let odd_le = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hle: TermHandle| {
                let p1 = double_lt_odd(b, x, y, hle);
                b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app2(c.int_add, b.app1(c.int_double, x), b.c0(c.int_one)),
                        b.app1(c.int_odd, x),
                        b.app1(c.int_odd, y),
                        succ_double(b, x),
                        p1,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x < 2y
            let double_lt = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                // 2x < 2x + 1 < 2y
                let p_ev = b.app1(o.int_even_before_odd, x);
                let p_od = odd_lt_double(b, x, y, hlt);
                b.apps(
                    b.c0(o.int_lt_trans),
                    &[
                        b.app1(c.int_double, x),
                        b.app1(c.int_odd, x),
                        b.app1(c.int_double, y),
                        p_ev,
                        p_od,
                    ],
                )
            };
            // Helper: odd_lt : x < y -> 2x + 1 < 2y + 1
            let odd_lt = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                let p_od = odd_lt_double(b, x, y, hlt);
                let p_ev = b.app1(o.int_even_before_odd, y);
                b.apps(
                    b.c0(o.int_lt_trans),
                    &[
                        b.app1(c.int_odd, x),
                        b.app1(c.int_double, y),
                        b.app1(c.int_odd, y),
                        p_od,
                        p_ev,
                    ],
                )
            };

            let x_prop = |b: &Builder<'_>, x: TermHandle| {
                b.pi("y", p, |b| {
                    b.pi("acc", cm, |b| {
                        let x2 = b.shift(x, 0, 2);
                        let y = b.var("y");
                        let acc = b.var("acc");
                        b.arrow(
                            b.id(
                                cm,
                                b.apps(b.c0(ops.pos_cmp_acc), &[x2, y, acc]),
                                b.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(b, acc, x2, y),
                        )
                    })
                })
            };

            b.lam("x", p, |b| {
                let mx = b.lam("x_", p, |b| x_prop(b, b.var("x_")));
                // x = POne:
                let c1 = b.lam("y", p, |b| {
                    let my = b.lam("y_", p, |b| {
                        b.pi("acc", cm, |b| {
                            let y = b.var("y_");
                            let acc = b.var("acc");
                            b.arrow(
                                b.id(
                                    cm,
                                    b.apps(b.c0(ops.pos_cmp_acc), &[b.c0(ops.pos_one), y, acc]),
                                    b.c0(ops.cmp_lt),
                                ),
                                cmp_lt_goal(b, acc, b.c0(ops.pos_one), y),
                            )
                        })
                    });
                    let y1 = b.lam("acc", cm, |b| {
                        let ma = b.lam("a_", cm, |b| {
                            b.arrow(
                                b.id(cm, b.var("a_"), b.c0(ops.cmp_lt)),
                                cmp_lt_goal(b, b.var("a_"), b.c0(ops.pos_one), b.c0(ops.pos_one)),
                            )
                        });
                        let blt = b.lam("_", b.id(cm, b.c0(ops.cmp_lt), b.c0(ops.cmp_lt)), |b| {
                            b.app1(o.int_le_refl, b.c0(c.int_one))
                        });
                        let beq = b.lam("h", b.id(cm, b.c0(ops.cmp_eq), b.c0(ops.cmp_lt)), |b| {
                            cmp3_disc(
                                b,
                                ops,
                                1,
                                0,
                                b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                b.var("h"),
                            )
                        });
                        let bgt = b.lam("h", b.id(cm, b.c0(ops.cmp_gt), b.c0(ops.cmp_lt)), |b| {
                            cmp3_disc(
                                b,
                                ops,
                                2,
                                0,
                                b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                b.var("h"),
                            )
                        });
                        b.apps(crec, &[ma, blt, beq, bgt, b.var("acc")])
                    });
                    let y_gt1 = |b: &Builder<'_>, odd: bool| {
                        let ctor = if odd { ops.pos_x1 } else { ops.pos_x0 };
                        b.lam("b_", p, |b| {
                            let ih_ty = b.pi("acc", cm, |b| {
                                let y = b.var("b_");
                                let acc = b.var("acc");
                                b.arrow(
                                    b.id(
                                        cm,
                                        b.apps(b.c0(ops.pos_cmp_acc), &[b.c0(ops.pos_one), y, acc]),
                                        b.c0(ops.cmp_lt),
                                    ),
                                    cmp_lt_goal(b, acc, b.c0(ops.pos_one), y),
                                )
                            });
                            b.lam("_ihy", ih_ty, |b| {
                                b.lam("acc", cm, |b| {
                                    b.lam("_h", b.id(cm, b.c0(ops.cmp_lt), b.c0(ops.cmp_lt)), |b| {
                                        let bv = b.var("b_");
                                        let pb = b.app1(bridge.pos_to_int, bv);
                                        // 0 < pb => 1 <= pb => 2 <= 2*pb => 1 < 2*pb (and 1 < 2*pb + 1)
                                        let h1_le_b = b.app1(pos_to_int_pos, bv);
                                        let h2_le_db = double_le(b, b.c0(c.int_one), pb, h1_le_b);
                                        let hlt_db = h2_le_db; // 1 + 1 == 2 == double 1 (Refl!)
                                        let hlt = if odd {
                                            b.apps(
                                                b.c0(o.int_lt_trans),
                                                &[
                                                    b.c0(c.int_one),
                                                    b.app1(c.int_double, pb),
                                                    b.app1(c.int_odd, pb),
                                                    hlt_db,
                                                    b.app1(o.int_even_before_odd, pb),
                                                ],
                                            )
                                        } else {
                                            hlt_db
                                        };
                                        lt_to_goal(
                                            b,
                                            b.var("acc"),
                                            b.c0(ops.pos_one),
                                            b.app1(ctor, bv),
                                            hlt,
                                        )
                                    })
                                })
                            })
                        })
                    };
                    b.apps(prec, &[my, y1, y_gt1(b, false), y_gt1(b, true), b.var("y")])
                });

                // x = PX0 a or PX1 a:
                let step_x = |b: &Builder<'_>, x_odd: bool| {
                    let x_ctor = if x_odd { ops.pos_x1 } else { ops.pos_x0 };
                    b.lam("a", p, |b| {
                        b.lam("ihx", x_prop(b, b.var("a")), |b| {
                            b.lam("y", p, |b| {
                                let my = b.lam("y_", p, |b| {
                                    b.pi("acc", cm, |b| {
                                        let xa = b.app1(x_ctor, b.var("a"));
                                        let y = b.var("y_");
                                        let acc = b.var("acc");
                                        b.arrow(
                                            b.id(
                                                cm,
                                                b.apps(b.c0(ops.pos_cmp_acc), &[xa, y, acc]),
                                                b.c0(ops.cmp_lt),
                                            ),
                                            cmp_lt_goal(b, acc, xa, y),
                                        )
                                    })
                                });
                                // y = POne: pos_cmp_acc returns CGt -> impossible!
                                let y1 = b.lam("acc", cm, |b| {
                                    b.lam("h", b.id(cm, b.c0(ops.cmp_gt), b.c0(ops.cmp_lt)), |b| {
                                        cmp3_disc(
                                            b,
                                            ops,
                                            2,
                                            0,
                                            cmp_lt_goal(
                                                b,
                                                b.var("acc"),
                                                b.app1(x_ctor, b.var("a")),
                                                b.c0(ops.pos_one),
                                            ),
                                            b.var("h"),
                                        )
                                    })
                                });
                                let step_y = |b: &Builder<'_>, y_odd: bool| {
                                    b.lam("b_", p, |b| {
                                        let ih_y = b.pi("acc", cm, |b| {
                                            let xa = b.app1(x_ctor, b.var("a"));
                                            let y = b.var("b_");
                                            let acc = b.var("acc");
                                            b.arrow(
                                                b.id(
                                                    cm,
                                                    b.apps(b.c0(ops.pos_cmp_acc), &[xa, y, acc]),
                                                    b.c0(ops.cmp_lt),
                                                ),
                                                cmp_lt_goal(b, acc, xa, y),
                                            )
                                        });
                                        b.lam("_ihy", ih_y, |b| {
                                            b.lam("acc", cm, |b| {
                                                let a = b.var("a");
                                                let bv = b.var("b_");
                                                let acc = b.var("acc");
                                                let rec_acc = match (x_odd, y_odd) {
                                                    (false, false) | (true, true) => acc,
                                                    (false, true) => b.c0(ops.cmp_lt),
                                                    (true, false) => b.c0(ops.cmp_gt),
                                                };
                                                b.lam(
                                                    "h",
                                                    b.id(
                                                        cm,
                                                        b.apps(
                                                            b.c0(ops.pos_cmp_acc),
                                                            &[a, bv, rec_acc],
                                                        ),
                                                        b.c0(ops.cmp_lt),
                                                    ),
                                                    |b| {
                                                        let a = b.var("a");
                                                        let bv = b.var("b_");
                                                        let acc = b.var("acc");
                                                        let pa = b.app1(bridge.pos_to_int, a);
                                                        let pb = b.app1(bridge.pos_to_int, bv);
                                                        match (x_odd, y_odd) {
                                                            (false, false) => {
                                                                let ih_res = b.apps(
                                                                    b.var("ihx"),
                                                                    &[bv, acc, b.var("h")],
                                                                );
                                                                let ma = b.lam("a_", cm, |b| {
                                                                    let a1 = b.var("a");
                                                                    let b1 = b.var("b_");
                                                                    b.arrow(
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            b.app1(ops.pos_x0, a1),
                                                                            b.app1(ops.pos_x0, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_le, pa, pb),
                                                                    |b| {
                                                                        double_le(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_lt, pa, pb),
                                                                    |b| {
                                                                        double_lt(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                b.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, acc,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (true, true) => {
                                                                let ih_res = b.apps(
                                                                    b.var("ihx"),
                                                                    &[bv, acc, b.var("h")],
                                                                );
                                                                let ma = b.lam("a_", cm, |b| {
                                                                    let a1 = b.var("a");
                                                                    let b1 = b.var("b_");
                                                                    b.arrow(
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            b.app1(ops.pos_x1, a1),
                                                                            b.app1(ops.pos_x1, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_le, pa, pb),
                                                                    |b| {
                                                                        odd_le(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_lt, pa, pb),
                                                                    |b| {
                                                                        odd_lt(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                b.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, acc,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (false, true) => {
                                                                let hle = b.apps(
                                                                    b.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        b.c0(ops.cmp_lt),
                                                                        b.var("h"),
                                                                    ],
                                                                );
                                                                let hlt =
                                                                    double_lt_odd(b, pa, pb, hle);
                                                                lt_to_goal(
                                                                    b,
                                                                    acc,
                                                                    b.app1(ops.pos_x0, a),
                                                                    b.app1(ops.pos_x1, bv),
                                                                    hlt,
                                                                )
                                                            }
                                                            (true, false) => {
                                                                let hlt_ab = b.apps(
                                                                    b.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        b.c0(ops.cmp_gt),
                                                                        b.var("h"),
                                                                    ],
                                                                );
                                                                let hlt = odd_lt_double(
                                                                    b, pa, pb, hlt_ab,
                                                                );
                                                                lt_to_goal(
                                                                    b,
                                                                    acc,
                                                                    b.app1(ops.pos_x1, a),
                                                                    b.app1(ops.pos_x0, bv),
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
                                b.apps(
                                    prec,
                                    &[my, y1, step_y(b, false), step_y(b, true), b.var("y")],
                                )
                            })
                        })
                    })
                };

                b.apps(
                    prec,
                    &[mx, c1, step_x(b, false), step_x(b, true), b.var("x")],
                )
            })
        },
    )?;

    // 22. pos_lt_to_int_lt & pos_le_to_int_le
    let pos_lt_to_int_lt = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let two = b.two();
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(ops.pos_lt, x, y), b.two_one()),
                        b.app2(
                            c.int_lt,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            let two = b.two();
            let crec = b.c_level(ops.cmp3_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.lam("h", b.id(two, b.app2(ops.pos_lt, x, y), b.two_one()), |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let cmp_v = b.apps(b.c0(ops.pos_cmp_acc), &[x, y, b.c0(ops.cmp_eq)]);
                        let mc = b.lam("c_", cm, |b| {
                            let c_ = b.var("c_");
                            let x1 = b.var("x");
                            let y1 = b.var("y");
                            b.arrow(
                                b.id(cm, b.shift(cmp_v, 0, 1), c_),
                                b.arrow(
                                    b.id(two, b.app1(ops.cmp3_is_lt, c_), b.two_one()),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(bridge.pos_to_int, x1),
                                        b.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = b.lam("heq", b.id(cm, cmp_v, b.c0(ops.cmp_lt)), |b| {
                            b.lam("_", b.id(two, b.two_one(), b.two_one()), |b| {
                                b.apps(
                                    b.c0(pos_cmp_lt_sound),
                                    &[b.var("x"), b.var("y"), b.c0(ops.cmp_eq), b.var("heq")],
                                )
                            })
                        });
                        let bad = |b: &Builder<'_>, ctor: u32| {
                            b.lam("_", b.id(cm, cmp_v, b.c0(ctor)), |b| {
                                b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let goal = b.app2(
                                        c.int_lt,
                                        b.app1(bridge.pos_to_int, b.var("x")),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    );
                                    let mot = b.lam("_tw", two, |b| {
                                        let tw = b.var("_tw");
                                        b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                            let dm = b.lam("_b", two, |b| b.type_n(0));
                                            b.case_two(
                                                dm,
                                                b.id(two, b.two_zero(), b.two_zero()),
                                                b.shift(goal, 0, 2),
                                                b.var("_tw"),
                                            )
                                        })
                                    });
                                    b.id_elim(
                                        mot,
                                        b.refl(two, b.two_zero()),
                                        b.two_one(),
                                        b.var("hz"),
                                    )
                                })
                            })
                        };
                        b.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(b, ops.cmp_eq),
                                bad(b, ops.cmp_gt),
                                cmp_v,
                                b.refl(cm, cmp_v),
                                b.var("h"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    let pos_le_to_int_le = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let two = b.two();
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(ops.pos_le, x, y), b.two_one()),
                        b.app2(
                            c.int_le,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            let two = b.two();
            let crec = b.c_level(ops.cmp3_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.lam("h", b.id(two, b.app2(ops.pos_le, x, y), b.two_one()), |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let cmp_v = b.apps(b.c0(ops.pos_cmp_acc), &[x, y, b.c0(ops.cmp_lt)]);
                        let mc = b.lam("c_", cm, |b| {
                            let c_ = b.var("c_");
                            let x1 = b.var("x");
                            let y1 = b.var("y");
                            b.arrow(
                                b.id(cm, b.shift(cmp_v, 0, 1), c_),
                                b.arrow(
                                    b.id(two, b.app1(ops.cmp3_is_lt, c_), b.two_one()),
                                    b.app2(
                                        c.int_le,
                                        b.app1(bridge.pos_to_int, x1),
                                        b.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = b.lam("heq", b.id(cm, cmp_v, b.c0(ops.cmp_lt)), |b| {
                            b.lam("_", b.id(two, b.two_one(), b.two_one()), |b| {
                                b.apps(
                                    b.c0(pos_cmp_lt_sound),
                                    &[b.var("x"), b.var("y"), b.c0(ops.cmp_lt), b.var("heq")],
                                )
                            })
                        });
                        let bad = |b: &Builder<'_>, ctor: u32| {
                            b.lam("_", b.id(cm, cmp_v, b.c0(ctor)), |b| {
                                b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let goal = b.app2(
                                        c.int_le,
                                        b.app1(bridge.pos_to_int, b.var("x")),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    );
                                    let mot = b.lam("_tw", two, |b| {
                                        let tw = b.var("_tw");
                                        b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                            let dm = b.lam("_b", two, |b| b.type_n(0));
                                            b.case_two(
                                                dm,
                                                b.id(two, b.two_zero(), b.two_zero()),
                                                b.shift(goal, 0, 2),
                                                b.var("_tw"),
                                            )
                                        })
                                    });
                                    b.id_elim(
                                        mot,
                                        b.refl(two, b.two_zero()),
                                        b.two_one(),
                                        b.var("hz"),
                                    )
                                })
                            })
                        };
                        b.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(b, ops.cmp_eq),
                                bad(b, ops.cmp_gt),
                                cmp_v,
                                b.refl(cm, cmp_v),
                                b.var("h"),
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
        |b| b.arrow(b.c0(nat_pair_ty), b.c0(bin_div_rem_ty)),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let bdr = b.c0(bin_div_rem_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("p_", np, |b| {
                let m = b.lam("_", np, |_| bdr);
                let br = b.lam("q", n, |b| {
                    b.lam("r", n, |b| {
                        b.app2(
                            bin_div_rem_mk,
                            b.app1(bridge.int_to_bin, b.app1(c.int_nonneg, b.var("q"))),
                            b.app1(bridge.int_to_bin, b.app1(c.int_nonneg, b.var("r"))),
                        )
                    })
                });
                b.apps(nprec, &[m, br, b.var("p_")])
            })
        },
    )?;

    let pos_div_rem = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ops.bin_pos),
                b.arrow(b.c0(ops.bin_pos), b.c0(bin_div_rem_ty)),
            )
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("a", p, |b| {
                b.lam("b_", p, |b| {
                    b.app1(
                        np_to_bdr,
                        b.app2(
                            nat_div_rem,
                            b.app1(pos_to_nat, b.var("a")),
                            b.app1(pos_to_nat, b.var("b_")),
                        ),
                    )
                })
            })
        },
    )?;

    let pos_isqrt_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ops.bin_pos), b.c0(bin_div_rem_ty)),
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("a", p, |b| {
                b.app1(
                    np_to_bdr,
                    b.app1(nat_isqrt_rem, b.app1(pos_to_nat, b.var("a"))),
                )
            })
        },
    )?;

    // Helper: `bin_to_int_eq_add_nonneg`: given `bin_add (BPos x) r = BPos a` and `r = BZero | BPos rp`,
    // produce `int_add (pos_to_int x) (bin_to_int r) = pos_to_int a`!
    // Even simpler: eliminate `r : BinInt` directly inside `pos_div_rem_unique` and `pos_isqrt_rem_unique`!
    let pos_div_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            b.pi("a", p, |b| {
                b.pi("b_", p, |b| {
                    b.pi("q", p, |b| {
                        b.pi("r", bi, |b| {
                            let a = b.var("a");
                            let bv = b.var("b_");
                            let q = b.var("q");
                            let r = b.var("r");
                            let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                            b.arrow(
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, qb, r),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                        b.two_one(),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(ops.bin_lt, r, b.app1(ops.bin_pos_ctor, bv)),
                                            b.two_one(),
                                        ),
                                        b.id(
                                            bdr,
                                            b.app2(pos_div_rem, a, bv),
                                            b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, q), r),
                                        ),
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            let brec = b.c_level(ops.bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("b_", p, |b| {
                    b.lam("q", p, |b| {
                        b.lam("r", bi, |b| {
                            let mr = b.lam("r_", bi, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let r = b.var("r_");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.arrow(
                                    b.id(
                                        bi,
                                        b.app2(arith.bin_add, qb, r),
                                        b.app1(ops.bin_pos_ctor, a),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                            b.two_one(),
                                        ),
                                        b.arrow(
                                            b.id(
                                                two,
                                                b.app2(ops.bin_lt, r, b.app1(ops.bin_pos_ctor, bv)),
                                                b.two_one(),
                                            ),
                                            b.id(
                                                bdr,
                                                b.app2(pos_div_rem, a, bv),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    r,
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            });
                            // Case r = BZero:
                            let rz = {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.lam("heq", b.id(bi, qb, b.app1(ops.bin_pos_ctor, a)), |b| {
                                    b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                        b.lam("_hlt", b.id(two, b.two_one(), b.two_one()), |b| {
                                            let a = b.var("a");
                                            let bv = b.var("b_");
                                            let q = b.var("q");
                                            let an = b.app1(pos_to_nat, a);
                                            let bn = b.app1(pos_to_nat, bv);
                                            let qn = b.app1(pos_to_nat, q);
                                            let na = b.app1(c.int_nonneg, an);
                                            let nb = b.app1(c.int_nonneg, bn);
                                            let nq = b.app1(c.int_nonneg, qn);
                                            let pa = b.app1(bridge.pos_to_int, a);
                                            let pb = b.app1(bridge.pos_to_int, bv);
                                            let pq = b.app1(bridge.pos_to_int, q);
                                            let e_mul_l = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_mul,
                                                        b.var("_w"),
                                                        b.shift(nb, 0, 1),
                                                    )
                                                }),
                                                nq,
                                                pq,
                                                b.app1(pos_to_nat_eq_int, q),
                                            );
                                            let e_mul_r = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_mul,
                                                        b.shift(pq, 0, 1),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                nb,
                                                pb,
                                                b.app1(pos_to_nat_eq_int, bv),
                                            );
                                            let e_mul_bin = b.sym(
                                                i,
                                                b.app1(
                                                    bridge.pos_to_int,
                                                    b.app2(arith.pos_mul, q, bv),
                                                ),
                                                b.app2(c.int_mul, pq, pb),
                                                b.app2(pos_to_int_mul, q, bv),
                                            );
                                            let e_heq = b.cong(
                                                bi,
                                                i,
                                                b.c0(bridge.bin_to_int),
                                                b.app1(
                                                    ops.bin_pos_ctor,
                                                    b.app2(arith.pos_mul, q, bv),
                                                ),
                                                b.app1(ops.bin_pos_ctor, a),
                                                b.var("heq"),
                                            );
                                            let eq_int = b.trans_chain(
                                                i,
                                                b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, nq, nb),
                                                    b.c0(c.int_zero),
                                                ),
                                                &[
                                                    (
                                                        b.app2(c.int_mul, nq, nb),
                                                        b.app1(
                                                            o.int_add_zero_right,
                                                            b.app2(c.int_mul, nq, nb),
                                                        ),
                                                    ),
                                                    (b.app2(c.int_mul, pq, nb), e_mul_l),
                                                    (b.app2(c.int_mul, pq, pb), e_mul_r),
                                                    (
                                                        b.app1(
                                                            bridge.pos_to_int,
                                                            b.app2(arith.pos_mul, q, bv),
                                                        ),
                                                        e_mul_bin,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        b.sym(
                                                            i,
                                                            na,
                                                            pa,
                                                            b.app1(pos_to_nat_eq_int, a),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let lt_b = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    b.c0(c.int_zero),
                                                    pb,
                                                    nb,
                                                    b.sym(i, nb, pb, b.app1(pos_to_nat_eq_int, bv)),
                                                    b.app1(pos_to_int_pos, bv),
                                                ],
                                            );
                                            let eq_np = b.apps(
                                                b.c0(nat_div_rem_unique),
                                                &[an, bn, qn, b.c0(c.nat_zero), eq_int, lt_b],
                                            );
                                            let s1 = b.cong(
                                                np,
                                                bdr,
                                                b.c0(np_to_bdr),
                                                b.app2(nat_div_rem, an, bn),
                                                b.app2(np_mk, qn, b.c0(c.nat_zero)),
                                                eq_np,
                                            );
                                            // int_to_bin (NonNeg qn) = int_to_bin (pos_to_int q) = BPos q
                                            let eq_q_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, nq),
                                                b.app1(bridge.int_to_bin, pq),
                                                b.app1(ops.bin_pos_ctor, q),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    nq,
                                                    pq,
                                                    b.app1(pos_to_nat_eq_int, q),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                ),
                                            );
                                            let s2 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.var("_w"),
                                                        b.c0(ops.bin_zero),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, nq),
                                                b.app1(ops.bin_pos_ctor, q),
                                                eq_q_bin,
                                            );
                                            b.trans(
                                                bdr,
                                                b.app2(pos_div_rem, a, bv),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.c0(ops.bin_zero),
                                                ),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    b.c0(ops.bin_zero),
                                                ),
                                                s1,
                                                s2,
                                            )
                                        })
                                    })
                                })
                            };
                            // Case r = BPos rp:
                            let rp_br = b.lam("rp", p, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let rp = b.var("rp");
                                let qb_r = b.app1(
                                    ops.bin_pos_ctor,
                                    b.app2(arith.pos_add, b.app2(arith.pos_mul, q, bv), rp),
                                );
                                b.lam("heq", b.id(bi, qb_r, b.app1(ops.bin_pos_ctor, a)), |b| {
                                    b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                        let rp = b.var("rp");
                                        let bv = b.var("b_");
                                        b.lam(
                                            "hlt",
                                            b.id(two, b.app2(ops.pos_lt, rp, bv), b.two_one()),
                                            |b| {
                                                let a = b.var("a");
                                                let bv = b.var("b_");
                                                let q = b.var("q");
                                                let rp = b.var("rp");
                                                let an = b.app1(pos_to_nat, a);
                                                let bn = b.app1(pos_to_nat, bv);
                                                let qn = b.app1(pos_to_nat, q);
                                                let rn = b.app1(pos_to_nat, rp);
                                                let na = b.app1(c.int_nonneg, an);
                                                let nb = b.app1(c.int_nonneg, bn);
                                                let nq = b.app1(c.int_nonneg, qn);
                                                let nr = b.app1(c.int_nonneg, rn);
                                                let pa = b.app1(bridge.pos_to_int, a);
                                                let pb = b.app1(bridge.pos_to_int, bv);
                                                let pq = b.app1(bridge.pos_to_int, q);
                                                let pr = b.app1(bridge.pos_to_int, rp);
                                                let qb_p = b.app2(arith.pos_mul, q, bv);
                                                let e_q = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("_w"),
                                                                b.shift(nb, 0, 1),
                                                            ),
                                                            b.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nq,
                                                    pq,
                                                    b.app1(pos_to_nat_eq_int, q),
                                                );
                                                let e_b = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.shift(pq, 0, 1),
                                                                b.var("_w"),
                                                            ),
                                                            b.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nb,
                                                    pb,
                                                    b.app1(pos_to_nat_eq_int, bv),
                                                );
                                                let e_r = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.shift(pq, 0, 1),
                                                                b.shift(pb, 0, 1),
                                                            ),
                                                            b.var("_w"),
                                                        )
                                                    }),
                                                    nr,
                                                    pr,
                                                    b.app1(pos_to_nat_eq_int, rp),
                                                );
                                                let e_mul = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.var("_w"),
                                                            b.shift(pr, 0, 1),
                                                        )
                                                    }),
                                                    b.app2(c.int_mul, pq, pb),
                                                    b.app1(bridge.pos_to_int, qb_p),
                                                    b.sym(
                                                        i,
                                                        b.app1(bridge.pos_to_int, qb_p),
                                                        b.app2(c.int_mul, pq, pb),
                                                        b.app2(pos_to_int_mul, q, bv),
                                                    ),
                                                );
                                                let e_add = b.sym(
                                                    i,
                                                    b.app1(
                                                        bridge.pos_to_int,
                                                        b.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(bridge.pos_to_int, qb_p),
                                                        pr,
                                                    ),
                                                    b.app2(pos_to_int_add, qb_p, rp),
                                                );
                                                let e_heq = b.cong(
                                                    bi,
                                                    i,
                                                    b.c0(bridge.bin_to_int),
                                                    b.app1(
                                                        ops.bin_pos_ctor,
                                                        b.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    b.app1(ops.bin_pos_ctor, a),
                                                    b.var("heq"),
                                                );
                                                let eq_int = b.trans_chain(
                                                    i,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_mul, nq, nb),
                                                        nr,
                                                    ),
                                                    &[
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, nb),
                                                                nr,
                                                            ),
                                                            e_q,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, pb),
                                                                nr,
                                                            ),
                                                            e_b,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, pb),
                                                                pr,
                                                            ),
                                                            e_r,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app1(bridge.pos_to_int, qb_p),
                                                                pr,
                                                            ),
                                                            e_mul,
                                                        ),
                                                        (
                                                            b.app1(
                                                                bridge.pos_to_int,
                                                                b.app2(arith.pos_add, qb_p, rp),
                                                            ),
                                                            e_add,
                                                        ),
                                                        (pa, e_heq),
                                                        (
                                                            na,
                                                            b.sym(
                                                                i,
                                                                na,
                                                                pa,
                                                                b.app1(pos_to_nat_eq_int, a),
                                                            ),
                                                        ),
                                                    ],
                                                );
                                                let lt_pr = b.apps(
                                                    b.c0(pos_lt_to_int_lt),
                                                    &[rp, bv, b.var("hlt")],
                                                );
                                                let lt_1 = b.apps(
                                                    b.c0(o.int_lt_subst_left),
                                                    &[
                                                        pr,
                                                        nr,
                                                        pb,
                                                        b.sym(
                                                            i,
                                                            nr,
                                                            pr,
                                                            b.app1(pos_to_nat_eq_int, rp),
                                                        ),
                                                        lt_pr,
                                                    ],
                                                );
                                                let lt_nr = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        nr,
                                                        pb,
                                                        nb,
                                                        b.sym(
                                                            i,
                                                            nb,
                                                            pb,
                                                            b.app1(pos_to_nat_eq_int, bv),
                                                        ),
                                                        lt_1,
                                                    ],
                                                );
                                                let eq_np = b.apps(
                                                    b.c0(nat_div_rem_unique),
                                                    &[an, bn, qn, rn, eq_int, lt_nr],
                                                );
                                                let s1 = b.cong(
                                                    np,
                                                    bdr,
                                                    b.c0(np_to_bdr),
                                                    b.app2(nat_div_rem, an, bn),
                                                    b.app2(np_mk, qn, rn),
                                                    eq_np,
                                                );
                                                let eq_q_bin = b.trans(
                                                    bi,
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.app1(bridge.int_to_bin, pq),
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    b.cong(
                                                        i,
                                                        bi,
                                                        b.c0(bridge.int_to_bin),
                                                        nq,
                                                        pq,
                                                        b.app1(pos_to_nat_eq_int, q),
                                                    ),
                                                    b.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        b.app1(ops.bin_pos_ctor, q),
                                                    ),
                                                );
                                                let eq_r_bin = b.trans(
                                                    bi,
                                                    b.app1(bridge.int_to_bin, nr),
                                                    b.app1(bridge.int_to_bin, pr),
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                    b.cong(
                                                        i,
                                                        bi,
                                                        b.c0(bridge.int_to_bin),
                                                        nr,
                                                        pr,
                                                        b.app1(pos_to_nat_eq_int, rp),
                                                    ),
                                                    b.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        b.app1(ops.bin_pos_ctor, rp),
                                                    ),
                                                );
                                                let s2 = b.cong(
                                                    bi,
                                                    bdr,
                                                    b.lam("_w", bi, |b| {
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.var("_w"),
                                                            b.app1(
                                                                bridge.int_to_bin,
                                                                b.shift(nr, 0, 1),
                                                            ),
                                                        )
                                                    }),
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    eq_q_bin,
                                                );
                                                let s3 = b.cong(
                                                    bi,
                                                    bdr,
                                                    b.lam("_w", bi, |b| {
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, b.var("q")),
                                                            b.var("_w"),
                                                        )
                                                    }),
                                                    b.app1(bridge.int_to_bin, nr),
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                    eq_r_bin,
                                                );
                                                b.trans_chain(
                                                    bdr,
                                                    b.app2(pos_div_rem, a, bv),
                                                    &[
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(bridge.int_to_bin, nq),
                                                                b.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s1,
                                                        ),
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(ops.bin_pos_ctor, q),
                                                                b.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s2,
                                                        ),
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(ops.bin_pos_ctor, q),
                                                                b.app1(ops.bin_pos_ctor, rp),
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
                            let rn_br = b.lam("rn", p, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let rn = b.var("rn");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.lam(
                                    "_heq",
                                    b.id(
                                        bi,
                                        b.app2(arith.bin_add, qb, b.app1(ops.bin_neg_ctor, rn)),
                                        b.app1(ops.bin_pos_ctor, a),
                                    ),
                                    |b| {
                                        b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                            b.lam(
                                                "_hlt",
                                                b.id(two, b.two_one(), b.two_one()),
                                                |b| {
                                                    let goal = b.id(
                                                        bdr,
                                                        b.app2(
                                                            pos_div_rem,
                                                            b.var("a"),
                                                            b.var("b_"),
                                                        ),
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, b.var("q")),
                                                            b.app1(ops.bin_neg_ctor, b.var("rn")),
                                                        ),
                                                    );
                                                    let mot = b.lam("_tw", two, |b| {
                                                        let tw = b.var("_tw");
                                                        b.lam(
                                                            "_tp",
                                                            b.id(two, b.two_zero(), tw),
                                                            |b| {
                                                                let dm = b.lam("_b", two, |b| {
                                                                    b.type_n(0)
                                                                });
                                                                b.case_two(
                                                                    dm,
                                                                    b.id(
                                                                        two,
                                                                        b.two_zero(),
                                                                        b.two_zero(),
                                                                    ),
                                                                    b.shift(goal, 0, 2),
                                                                    b.var("_tw"),
                                                                )
                                                            },
                                                        )
                                                    });
                                                    b.id_elim(
                                                        mot,
                                                        b.refl(two, b.two_zero()),
                                                        b.two_one(),
                                                        b.var("hz"),
                                                    )
                                                },
                                            )
                                        })
                                    },
                                )
                            });
                            b.apps(brec, &[mr, rz, rp_br, rn_br, b.var("r")])
                        })
                    })
                })
            })
        },
    )?;

    let pos_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            b.pi("a", p, |b| {
                b.pi("s", p, |b| {
                    b.pi("r", bi, |b| {
                        let a = b.var("a");
                        let s = b.var("s");
                        let r = b.var("r");
                        let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                        b.arrow(
                            b.id(
                                bi,
                                b.app2(arith.bin_add, s2, r),
                                b.app1(ops.bin_pos_ctor, a),
                            ),
                            b.arrow(
                                b.id(two, b.app2(ops.bin_le, b.c0(ops.bin_zero), r), b.two_one()),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(
                                            ops.bin_le,
                                            r,
                                            b.app1(ops.bin_pos_ctor, b.app1(ops.pos_x0, s)),
                                        ),
                                        b.two_one(),
                                    ),
                                    b.id(
                                        bdr,
                                        b.app1(pos_isqrt_rem, a),
                                        b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, s), r),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            let brec = b.c_level(ops.bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("s", p, |b| {
                    b.lam("r", bi, |b| {
                        let mr = b.lam("r_", bi, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let r = b.var("r_");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.arrow(
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, s2, r),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                        b.two_one(),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(
                                                ops.bin_le,
                                                r,
                                                b.app1(ops.bin_pos_ctor, b.app1(ops.pos_x0, s)),
                                            ),
                                            b.two_one(),
                                        ),
                                        b.id(
                                            bdr,
                                            b.app1(pos_isqrt_rem, a),
                                            b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, s), r),
                                        ),
                                    ),
                                ),
                            )
                        });
                        // Case r = BZero:
                        let rz = {
                            let a = b.var("a");
                            let s = b.var("s");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.lam("heq", b.id(bi, s2, b.app1(ops.bin_pos_ctor, a)), |b| {
                                b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                    b.lam("_hle", b.id(two, b.two_one(), b.two_one()), |b| {
                                        let a = b.var("a");
                                        let s = b.var("s");
                                        let an = b.app1(pos_to_nat, a);
                                        let sn = b.app1(pos_to_nat, s);
                                        let na = b.app1(c.int_nonneg, an);
                                        let ns = b.app1(c.int_nonneg, sn);
                                        let pa = b.app1(bridge.pos_to_int, a);
                                        let ps = b.app1(bridge.pos_to_int, s);
                                        let e_sq = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| {
                                                b.app2(c.int_mul, b.var("_w"), b.var("_w"))
                                            }),
                                            ns,
                                            ps,
                                            b.app1(pos_to_nat_eq_int, s),
                                        );
                                        let e_mul_bin = b.sym(
                                            i,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, s, s)),
                                            b.app2(c.int_mul, ps, ps),
                                            b.app2(pos_to_int_mul, s, s),
                                        );
                                        let e_heq = b.cong(
                                            bi,
                                            i,
                                            b.c0(bridge.bin_to_int),
                                            b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s)),
                                            b.app1(ops.bin_pos_ctor, a),
                                            b.var("heq"),
                                        );
                                        let eq_int = b.trans_chain(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_mul, ns, ns),
                                                b.c0(c.int_zero),
                                            ),
                                            &[
                                                (
                                                    b.app2(c.int_mul, ns, ns),
                                                    b.app1(
                                                        o.int_add_zero_right,
                                                        b.app2(c.int_mul, ns, ns),
                                                    ),
                                                ),
                                                (b.app2(c.int_mul, ps, ps), e_sq),
                                                (
                                                    b.app1(
                                                        bridge.pos_to_int,
                                                        b.app2(arith.pos_mul, s, s),
                                                    ),
                                                    e_mul_bin,
                                                ),
                                                (pa, e_heq),
                                                (
                                                    na,
                                                    b.sym(i, na, pa, b.app1(pos_to_nat_eq_int, a)),
                                                ),
                                            ],
                                        );
                                        let le_2s = b.app1(nat_nonneg, b.app1(c.nat_double, sn));
                                        let eq_np = b.apps(
                                            b.c0(nat_isqrt_rem_unique),
                                            &[an, sn, b.c0(c.nat_zero), eq_int, le_2s],
                                        );
                                        let s1 = b.cong(
                                            np,
                                            bdr,
                                            b.c0(np_to_bdr),
                                            b.app1(nat_isqrt_rem, an),
                                            b.app2(np_mk, sn, b.c0(c.nat_zero)),
                                            eq_np,
                                        );
                                        let eq_s_bin = b.trans(
                                            bi,
                                            b.app1(bridge.int_to_bin, ns),
                                            b.app1(bridge.int_to_bin, ps),
                                            b.app1(ops.bin_pos_ctor, s),
                                            b.cong(
                                                i,
                                                bi,
                                                b.c0(bridge.int_to_bin),
                                                ns,
                                                ps,
                                                b.app1(pos_to_nat_eq_int, s),
                                            ),
                                            b.app1(
                                                bridge.int_to_bin_bin_to_int,
                                                b.app1(ops.bin_pos_ctor, s),
                                            ),
                                        );
                                        let s2 = b.cong(
                                            bi,
                                            bdr,
                                            b.lam("_w", bi, |b| {
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.var("_w"),
                                                    b.c0(ops.bin_zero),
                                                )
                                            }),
                                            b.app1(bridge.int_to_bin, ns),
                                            b.app1(ops.bin_pos_ctor, s),
                                            eq_s_bin,
                                        );
                                        b.trans(
                                            bdr,
                                            b.app1(pos_isqrt_rem, a),
                                            b.app2(
                                                bin_div_rem_mk,
                                                b.app1(bridge.int_to_bin, ns),
                                                b.c0(ops.bin_zero),
                                            ),
                                            b.app2(
                                                bin_div_rem_mk,
                                                b.app1(ops.bin_pos_ctor, s),
                                                b.c0(ops.bin_zero),
                                            ),
                                            s1,
                                            s2,
                                        )
                                    })
                                })
                            })
                        };
                        // Case r = BPos rp:
                        let rp_br = b.lam("rp", p, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let rp = b.var("rp");
                            let s2_r = b.app1(
                                ops.bin_pos_ctor,
                                b.app2(arith.pos_add, b.app2(arith.pos_mul, s, s), rp),
                            );
                            b.lam("heq", b.id(bi, s2_r, b.app1(ops.bin_pos_ctor, a)), |b| {
                                b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                    let rp = b.var("rp");
                                    let s = b.var("s");
                                    b.lam(
                                        "hle",
                                        b.id(
                                            two,
                                            b.app2(ops.pos_le, rp, b.app1(ops.pos_x0, s)),
                                            b.two_one(),
                                        ),
                                        |b| {
                                            let a = b.var("a");
                                            let s = b.var("s");
                                            let rp = b.var("rp");
                                            let an = b.app1(pos_to_nat, a);
                                            let sn = b.app1(pos_to_nat, s);
                                            let rn = b.app1(pos_to_nat, rp);
                                            let na = b.app1(c.int_nonneg, an);
                                            let ns = b.app1(c.int_nonneg, sn);
                                            let nr = b.app1(c.int_nonneg, rn);
                                            let pa = b.app1(bridge.pos_to_int, a);
                                            let ps = b.app1(bridge.pos_to_int, s);
                                            let pr = b.app1(bridge.pos_to_int, rp);
                                            let s2_p = b.app2(arith.pos_mul, s, s);
                                            let e_sq = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_mul, b.var("_w"), b.var("_w")),
                                                        b.shift(nr, 0, 1),
                                                    )
                                                }),
                                                ns,
                                                ps,
                                                b.app1(pos_to_nat_eq_int, s),
                                            );
                                            let e_r = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(
                                                            c.int_mul,
                                                            b.shift(ps, 0, 1),
                                                            b.shift(ps, 0, 1),
                                                        ),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                nr,
                                                pr,
                                                b.app1(pos_to_nat_eq_int, rp),
                                            );
                                            let e_mul = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.var("_w"),
                                                        b.shift(pr, 0, 1),
                                                    )
                                                }),
                                                b.app2(c.int_mul, ps, ps),
                                                b.app1(bridge.pos_to_int, s2_p),
                                                b.sym(
                                                    i,
                                                    b.app1(bridge.pos_to_int, s2_p),
                                                    b.app2(c.int_mul, ps, ps),
                                                    b.app2(pos_to_int_mul, s, s),
                                                ),
                                            );
                                            let e_add = b.sym(
                                                i,
                                                b.app1(
                                                    bridge.pos_to_int,
                                                    b.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(bridge.pos_to_int, s2_p),
                                                    pr,
                                                ),
                                                b.app2(pos_to_int_add, s2_p, rp),
                                            );
                                            let e_heq = b.cong(
                                                bi,
                                                i,
                                                b.c0(bridge.bin_to_int),
                                                b.app1(
                                                    ops.bin_pos_ctor,
                                                    b.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                b.app1(ops.bin_pos_ctor, a),
                                                b.var("heq"),
                                            );
                                            let eq_int = b.trans_chain(
                                                i,
                                                b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr),
                                                &[
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, ps, ps),
                                                            nr,
                                                        ),
                                                        e_sq,
                                                    ),
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, ps, ps),
                                                            pr,
                                                        ),
                                                        e_r,
                                                    ),
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app1(bridge.pos_to_int, s2_p),
                                                            pr,
                                                        ),
                                                        e_mul,
                                                    ),
                                                    (
                                                        b.app1(
                                                            bridge.pos_to_int,
                                                            b.app2(arith.pos_add, s2_p, rp),
                                                        ),
                                                        e_add,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        b.sym(
                                                            i,
                                                            na,
                                                            pa,
                                                            b.app1(pos_to_nat_eq_int, a),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let le_pr = b.apps(
                                                b.c0(pos_le_to_int_le),
                                                &[rp, b.app1(ops.pos_x0, s), b.var("hle")],
                                            );
                                            let le_1 = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    pr,
                                                    nr,
                                                    b.app1(c.int_double, ps),
                                                    b.sym(i, nr, pr, b.app1(pos_to_nat_eq_int, rp)),
                                                    le_pr,
                                                ],
                                            );
                                            let le_nr = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    nr,
                                                    b.app1(c.int_double, ps),
                                                    b.app1(c.int_double, ns),
                                                    b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app1(c.int_double, b.var("_w"))
                                                        }),
                                                        ps,
                                                        ns,
                                                        b.sym(
                                                            i,
                                                            ns,
                                                            ps,
                                                            b.app1(pos_to_nat_eq_int, s),
                                                        ),
                                                    ),
                                                    le_1,
                                                ],
                                            );
                                            let eq_np = b.apps(
                                                b.c0(nat_isqrt_rem_unique),
                                                &[an, sn, rn, eq_int, le_nr],
                                            );
                                            let s1 = b.cong(
                                                np,
                                                bdr,
                                                b.c0(np_to_bdr),
                                                b.app1(nat_isqrt_rem, an),
                                                b.app2(np_mk, sn, rn),
                                                eq_np,
                                            );
                                            let eq_s_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, ns),
                                                b.app1(bridge.int_to_bin, ps),
                                                b.app1(ops.bin_pos_ctor, s),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    ns,
                                                    ps,
                                                    b.app1(pos_to_nat_eq_int, s),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, s),
                                                ),
                                            );
                                            let eq_r_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, nr),
                                                b.app1(bridge.int_to_bin, pr),
                                                b.app1(ops.bin_pos_ctor, rp),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    nr,
                                                    pr,
                                                    b.app1(pos_to_nat_eq_int, rp),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                ),
                                            );
                                            let s2 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.var("_w"),
                                                        b.app1(
                                                            bridge.int_to_bin,
                                                            b.shift(nr, 0, 1),
                                                        ),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, ns),
                                                b.app1(ops.bin_pos_ctor, s),
                                                eq_s_bin,
                                            );
                                            let s3 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.app1(ops.bin_pos_ctor, b.var("s")),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, nr),
                                                b.app1(ops.bin_pos_ctor, rp),
                                                eq_r_bin,
                                            );
                                            b.trans_chain(
                                                bdr,
                                                b.app1(pos_isqrt_rem, a),
                                                &[
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(bridge.int_to_bin, ns),
                                                            b.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s1,
                                                    ),
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, s),
                                                            b.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s2,
                                                    ),
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, s),
                                                            b.app1(ops.bin_pos_ctor, rp),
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
                        let rn_br = b.lam("rn", p, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let rn = b.var("rn");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.lam(
                                "_heq",
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, s2, b.app1(ops.bin_neg_ctor, rn)),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                |b| {
                                    b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                        b.lam("_hle", b.id(two, b.two_one(), b.two_one()), |b| {
                                            let goal = b.id(
                                                bdr,
                                                b.app1(pos_isqrt_rem, b.var("a")),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, b.var("s")),
                                                    b.app1(ops.bin_neg_ctor, b.var("rn")),
                                                ),
                                            );
                                            let mot = b.lam("_tw", two, |b| {
                                                let tw = b.var("_tw");
                                                b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                                    let dm = b.lam("_b", two, |b| b.type_n(0));
                                                    b.case_two(
                                                        dm,
                                                        b.id(two, b.two_zero(), b.two_zero()),
                                                        b.shift(goal, 0, 2),
                                                        b.var("_tw"),
                                                    )
                                                })
                                            });
                                            b.id_elim(
                                                mot,
                                                b.refl(two, b.two_zero()),
                                                b.two_one(),
                                                b.var("hz"),
                                            )
                                        })
                                    })
                                },
                            )
                        });
                        b.apps(brec, &[mr, rz, rp_br, rn_br, b.var("r")])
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
