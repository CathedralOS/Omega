// Emits `pos_to_nat` and the `BinPos -> Int` arithmetic homomorphisms (`succ`, `add`,
// `mul`, and positivity) needed to transport binary equations to unary `Int`.

use super::*;

pub(super) struct PosHomomorphisms {
    pub(super) pos_to_nat: u32, // Structural conversion `BinPos -> Nat` (`2*ih` / `S (2*ih)`).
    pub(super) pos_to_nat_eq_int: u32, // `NonNeg (pos_to_nat a) = pos_to_int a`.
    pub(super) pos_to_int_add: u32,
    pub(super) pos_to_int_mul: u32,
    pub(super) pos_to_int_pos: u32, // `0 < pos_to_int a` for all `a : BinPos`.
}

pub(super) fn emit_pos_homomorphisms(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<PosHomomorphisms> {
    // 17. Binary-to-Int homomorphisms (`pos_to_nat`, `pos_to_int_succ`, `pos_to_int_add`, `pos_to_int_mul`, `pos_lt_to_int_lt`, `pos_le_to_int_le`)
    let pos_to_nat = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ops.bin_pos), builder.c0(core.nat)),
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let nat_type = builder.c0(core.nat);
            let prec = builder.c_level(ops.pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("_", bin_pos_type, |_| nat_type);
                let c1 = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                let c0 = builder.lam("_r", bin_pos_type, |builder| {
                    builder.lam("ih", nat_type, |builder| {
                        builder.app1(core.nat_double, builder.var("ih"))
                    })
                });
                let cx1 = builder.lam("_r", bin_pos_type, |builder| {
                    builder.lam("ih", nat_type, |builder| {
                        builder.app1(
                            core.nat_succ,
                            builder.app1(core.nat_double, builder.var("ih")),
                        )
                    })
                });
                builder.apps(prec, &[motive, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    let pos_to_nat_eq_int = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            builder.pi("a", bin_pos_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    int_type,
                    builder.app1(core.int_nonneg, builder.app1(pos_to_nat, left_term)),
                    builder.app1(bridge.pos_to_int, left_term),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let prec = builder.c_level(ops.pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("a_", bin_pos_type, |builder| {
                    let left_term = builder.var("a_");
                    builder.id(
                        int_type,
                        builder.app1(core.int_nonneg, builder.app1(pos_to_nat, left_term)),
                        builder.app1(bridge.pos_to_int, left_term),
                    )
                });
                let c1 = builder.refl(int_type, builder.c0(core.int_one));
                let step = |builder: &Builder<'_>, operation: u32| {
                    builder.lam("r", bin_pos_type, |builder| {
                        let remainder_term = builder.var("r");
                        let ih_ty = builder.id(
                            int_type,
                            builder.app1(core.int_nonneg, builder.app1(pos_to_nat, remainder_term)),
                            builder.app1(bridge.pos_to_int, remainder_term),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let remainder_term = builder.var("r");
                            builder.cong(
                                int_type,
                                int_type,
                                builder.lam("_w", int_type, |builder| {
                                    builder.app1(operation, builder.var("_w"))
                                }),
                                builder.app1(
                                    core.int_nonneg,
                                    builder.app1(pos_to_nat, remainder_term),
                                ),
                                builder.app1(bridge.pos_to_int, remainder_term),
                                builder.var("ih"),
                            )
                        })
                    })
                };
                builder.apps(
                    prec,
                    &[
                        motive,
                        c1,
                        step(builder, core.int_double),
                        step(builder, core.int_odd),
                        builder.var("a"),
                    ],
                )
            })
        },
    )?;

    // Helpers instantiating `IntegerBinaryAddLaws` at exact expressions via `Refl`.
    let succ_double = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_double(builder, core, binary_add_laws, value_term)
    };
    let succ_odd = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_odd(builder, core, binary_add_laws, value_term)
    };
    let add_dd = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let dx = builder.app1(core.int_double, value_term);
        let dy = builder.app1(core.int_double, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let dxy = builder.app1(core.int_double, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_dd),
            &[
                dx,
                dy,
                dxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, dx),
                builder.refl(int_type, dy),
                builder.refl(int_type, dxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_do = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let dx = builder.app1(core.int_double, value_term);
        let oy = builder.app1(core.int_odd, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let oxy = builder.app1(core.int_odd, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_do),
            &[
                dx,
                oy,
                oxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, dx),
                builder.refl(int_type, oy),
                builder.refl(int_type, oxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_od = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let ox = builder.app1(core.int_odd, value_term);
        let dy = builder.app1(core.int_double, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let oxy = builder.app1(core.int_odd, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_od),
            &[
                ox,
                dy,
                oxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, ox),
                builder.refl(int_type, dy),
                builder.refl(int_type, oxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_oo = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let ox = builder.app1(core.int_odd, value_term);
        let oy = builder.app1(core.int_odd, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let sxy = builder.app1(core.int_succ, xy);
        let dsxy = builder.app1(core.int_double, sxy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_oo),
            &[
                ox,
                oy,
                dsxy,
                value_term,
                right_term,
                xy,
                sxy,
                builder.refl(int_type, ox),
                builder.refl(int_type, oy),
                builder.refl(int_type, dsxy),
                builder.refl(int_type, xy),
                builder.refl(int_type, sxy),
            ],
        )
    };

    let pos_to_int_succ = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            builder.pi("a", bin_pos_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    int_type,
                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                    builder.app1(core.int_succ, builder.app1(bridge.pos_to_int, left_term)),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let prec = builder.c_level(ops.pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("a_", bin_pos_type, |builder| {
                    let left_term = builder.var("a_");
                    builder.id(
                        int_type,
                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                        builder.app1(core.int_succ, builder.app1(bridge.pos_to_int, left_term)),
                    )
                });
                let c1 = builder.refl(
                    int_type,
                    builder.app1(core.int_succ, builder.c0(core.int_one)),
                );
                let c0 = builder.lam("r", bin_pos_type, |builder| {
                    let remainder_term = builder.var("r");
                    let ih_ty = builder.id(
                        int_type,
                        builder.app1(
                            bridge.pos_to_int,
                            builder.app1(arith.pos_succ, remainder_term),
                        ),
                        builder.app1(
                            core.int_succ,
                            builder.app1(bridge.pos_to_int, remainder_term),
                        ),
                    );
                    builder.lam("_ih", ih_ty, |builder| {
                        let pr = builder.app1(bridge.pos_to_int, builder.var("r"));
                        builder.sym(
                            int_type,
                            builder.app1(core.int_succ, builder.app1(core.int_double, pr)),
                            builder.app1(core.int_odd, pr),
                            succ_double(builder, pr),
                        )
                    })
                });
                let cx1 = builder.lam("r", bin_pos_type, |builder| {
                    let remainder_term = builder.var("r");
                    let ih_ty = builder.id(
                        int_type,
                        builder.app1(
                            bridge.pos_to_int,
                            builder.app1(arith.pos_succ, remainder_term),
                        ),
                        builder.app1(
                            core.int_succ,
                            builder.app1(bridge.pos_to_int, remainder_term),
                        ),
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let remainder_term = builder.var("r");
                        let pr = builder.app1(bridge.pos_to_int, remainder_term);
                        let e1 = builder.cong(
                            int_type,
                            int_type,
                            builder.lam("_w", int_type, |builder| {
                                builder.app1(core.int_double, builder.var("_w"))
                            }),
                            builder.app1(
                                bridge.pos_to_int,
                                builder.app1(arith.pos_succ, remainder_term),
                            ),
                            builder.app1(core.int_succ, pr),
                            builder.var("ih"),
                        );
                        let e2 = builder.sym(
                            int_type,
                            builder.app1(core.int_succ, builder.app1(core.int_odd, pr)),
                            builder.app1(core.int_double, builder.app1(core.int_succ, pr)),
                            succ_odd(builder, pr),
                        );
                        builder.trans(
                            int_type,
                            builder.app1(
                                core.int_double,
                                builder.app1(
                                    bridge.pos_to_int,
                                    builder.app1(arith.pos_succ, remainder_term),
                                ),
                            ),
                            builder.app1(core.int_double, builder.app1(core.int_succ, pr)),
                            builder.app1(core.int_succ, builder.app1(core.int_odd, pr)),
                            e1,
                            e2,
                        )
                    })
                });
                builder.apps(prec, &[motive, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // 18. pos_to_int_add_pair :
    //     Π(x : BinPos). (Π(y : BinPos). pos_to_int(pos_add x y) = pos_to_int x + pos_to_int y)
    //                  × (Π(y : BinPos). pos_to_int(pos_add_carry x y) = succ (pos_to_int x + pos_to_int y))
    #[rustfmt::skip]
    let pos_to_int_add_pair = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            builder.pi("x", bin_pos_type, |builder| {
                builder.sigma(
                    "_1",
                    builder.pi("y", bin_pos_type, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        builder.id(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, value_term, right_term)),
                            builder.app2(
                                core.int_add,
                                builder.app1(bridge.pos_to_int, value_term),
                                builder.app1(bridge.pos_to_int, right_term),
                            ),
                        )
                    }),
                    |builder| {
                        builder.pi("y", bin_pos_type, |builder| {
                            let value_term = builder.var("x");
                            let right_term = builder.var("y");
                            builder.id(
                                int_type,
                                builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add_carry, value_term, right_term)),
                                builder.app1(
                                    core.int_succ,
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, value_term),
                                        builder.app1(bridge.pos_to_int, right_term),
                                    ),
                                ),
                            )
                        })
                    },
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let prec = builder.c_level(ops.pos_rec, 0);
            let pair_prop = |builder: &Builder<'_>, value_term: TermHandle| {
                builder.sigma(
                    "_1",
                    builder.pi("y", bin_pos_type, |builder| {
                        let x1 = builder.shift(value_term, 0, 1);
                        let right_term = builder.var("y");
                        builder.id(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, x1, right_term)),
                            builder.app2(
                                core.int_add,
                                builder.app1(bridge.pos_to_int, x1),
                                builder.app1(bridge.pos_to_int, right_term),
                            ),
                        )
                    }),
                    |builder| {
                        builder.pi("y", bin_pos_type, |builder| {
                            let x2 = builder.shift(value_term, 0, 2);
                            let right_term = builder.var("y");
                            builder.id(
                                int_type,
                                builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add_carry, x2, right_term)),
                                builder.app1(
                                    core.int_succ,
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, x2),
                                        builder.app1(bridge.pos_to_int, right_term),
                                    ),
                                ),
                            )
                        })
                    },
                )
            };
            // Helper: int_add 1 z = int_succ z
            let add_one_l = |builder: &Builder<'_>, bin_int_term: TermHandle| {
                let one = builder.c0(core.int_one);
                builder.trans(
                    int_type,
                    builder.app2(core.int_add, one, bin_int_term),
                    builder.app2(core.int_add, bin_int_term, one),
                    builder.app1(core.int_succ, bin_int_term),
                    builder.app2(order_laws.int_add_comm, one, bin_int_term),
                    builder.refl(int_type, builder.app1(core.int_succ, bin_int_term)),
                )
            };
            // Helper: int_add z 1 = int_succ z (Refl!)
            let add_one_r_sym = |builder: &Builder<'_>, bin_int_term: TermHandle| builder.refl(int_type, builder.app1(core.int_succ, bin_int_term));

            builder.lam("x", bin_pos_type, |builder| {
                let mx = builder.lam("x_", bin_pos_type, |builder| pair_prop(builder, builder.var("x_")));
                // x = POne:
                //   add 1 y = pos_succ y
                //   carry 1 y = pos_succ (pos_succ y)
                let c1 = {
                    let p_add = builder.lam("y", bin_pos_type, |builder| {
                        let right_term = builder.var("y");
                        let py = builder.app1(bridge.pos_to_int, right_term);
                        builder.trans(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, right_term)),
                            builder.app1(core.int_succ, py),
                            builder.app2(core.int_add, builder.c0(core.int_one), py),
                            builder.app1(pos_to_int_succ, right_term),
                            builder.sym(
                                int_type,
                                builder.app2(core.int_add, builder.c0(core.int_one), py),
                                builder.app1(core.int_succ, py),
                                add_one_l(builder, py),
                            ),
                        )
                    });
                    let p_car = builder.lam("y", bin_pos_type, |builder| {
                        let my = builder.lam("y_", bin_pos_type, |builder| {
                            let right_term = builder.var("y_");
                            builder.id(
                                int_type,
                                builder.app1(
                                    bridge.pos_to_int,
                                    builder.app2(arith.pos_add_carry, builder.c0(ops.pos_one), right_term),
                                ),
                                builder.app1(
                                    core.int_succ,
                                    builder.app2(
                                        core.int_add,
                                        builder.c0(core.int_one),
                                        builder.app1(bridge.pos_to_int, right_term),
                                    ),
                                ),
                            )
                        });
                        let y1 = builder.refl(
                            int_type,
                            builder.app1(
                                core.int_succ,
                                builder.app2(core.int_add, builder.c0(core.int_one), builder.c0(core.int_one)),
                            ),
                        );
                        let y0 = builder.lam("b_", bin_pos_type, |builder| {
                            let ih_y = builder.id(
                                int_type,
                                builder.app1(
                                    bridge.pos_to_int,
                                    builder.app2(arith.pos_add_carry, builder.c0(ops.pos_one), builder.var("b_")),
                                ),
                                builder.app1(
                                    core.int_succ,
                                    builder.app2(
                                        core.int_add,
                                        builder.c0(core.int_one),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                ),
                            );
                            builder.lam("_ihy", ih_y, |builder| {
                                let bv = builder.var("b_");
                                let pb = builder.app1(bridge.pos_to_int, bv);
                                let dpb = builder.app1(core.int_double, pb);
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, bv)),
                                    builder.app1(core.int_succ, pb),
                                    builder.app1(pos_to_int_succ, bv),
                                );
                                let e2 = builder.sym(
                                    int_type,
                                    builder.app1(core.int_succ, builder.app1(core.int_odd, pb)),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pb)),
                                    succ_odd(builder, pb),
                                );
                                let e3 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_odd, pb),
                                    builder.app1(core.int_succ, dpb),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, dpb),
                                        builder.app1(core.int_odd, pb),
                                        succ_double(builder, pb),
                                    ),
                                );
                                let e4 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_succ, dpb),
                                    builder.app2(core.int_add, builder.c0(core.int_one), dpb),
                                    builder.sym(
                                        int_type,
                                        builder.app2(core.int_add, builder.c0(core.int_one), dpb),
                                        builder.app1(core.int_succ, dpb),
                                        add_one_l(builder, dpb),
                                    ),
                                );
                                builder.trans_chain(
                                    int_type,
                                    builder.app1(
                                        core.int_double,
                                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (builder.app1(core.int_double, builder.app1(core.int_succ, pb)), e1),
                                        (builder.app1(core.int_succ, builder.app1(core.int_odd, pb)), e2),
                                        (builder.app1(core.int_succ, builder.app1(core.int_succ, dpb)), e3),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app2(core.int_add, builder.c0(core.int_one), dpb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        let yx1 = builder.lam("b_", bin_pos_type, |builder| {
                            let ih_y = builder.id(
                                int_type,
                                builder.app1(
                                    bridge.pos_to_int,
                                    builder.app2(arith.pos_add_carry, builder.c0(ops.pos_one), builder.var("b_")),
                                ),
                                builder.app1(
                                    core.int_succ,
                                    builder.app2(
                                        core.int_add,
                                        builder.c0(core.int_one),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                ),
                            );
                            builder.lam("_ihy", ih_y, |builder| {
                                let bv = builder.var("b_");
                                let pb = builder.app1(bridge.pos_to_int, bv);
                                let opb = builder.app1(core.int_odd, pb);
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, bv)),
                                    builder.app1(core.int_succ, pb),
                                    builder.app1(pos_to_int_succ, bv),
                                );
                                let e2 = builder.sym(
                                    int_type,
                                    builder.app1(
                                        core.int_succ,
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pb)),
                                    ),
                                    builder.app1(core.int_odd, builder.app1(core.int_succ, pb)),
                                    succ_double(builder, builder.app1(core.int_succ, pb)),
                                );
                                let e3 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pb)),
                                    builder.app1(core.int_succ, opb),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, opb),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pb)),
                                        succ_odd(builder, pb),
                                    ),
                                );
                                let e4 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_succ, opb),
                                    builder.app2(core.int_add, builder.c0(core.int_one), opb),
                                    builder.sym(
                                        int_type,
                                        builder.app2(core.int_add, builder.c0(core.int_one), opb),
                                        builder.app1(core.int_succ, opb),
                                        add_one_l(builder, opb),
                                    ),
                                );
                                builder.trans_chain(
                                    int_type,
                                    builder.app1(
                                        core.int_odd,
                                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (builder.app1(core.int_odd, builder.app1(core.int_succ, pb)), e1),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app1(core.int_double, builder.app1(core.int_succ, pb)),
                                            ),
                                            e2,
                                        ),
                                        (builder.app1(core.int_succ, builder.app1(core.int_succ, opb)), e3),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app2(core.int_add, builder.c0(core.int_one), opb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        builder.apps(prec, &[my, y1, y0, yx1, builder.var("y")])
                    });
                    builder.ascribe(pair_prop(builder, builder.c0(ops.pos_one)), builder.pair(p_add, p_car))
                };

                // x = PX0 a:
                let c0 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("ih", pair_prop(builder, builder.var("a")), |builder| {
                        let p_add = builder.lam("y", bin_pos_type, |builder| {
                            let my = builder.lam("y_", bin_pos_type, |builder| {
                                let xa = builder.app1(ops.pos_x0, builder.var("a"));
                                let right_term = builder.var("y_");
                                builder.id(
                                    int_type,
                                    builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, xa, right_term)),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, xa),
                                        builder.app1(bridge.pos_to_int, right_term),
                                    ),
                                )
                            });
                            // y = POne: pos_to_int (PX1 a) = odd pa = succ (double pa) = double pa + 1
                            let y1 = {
                                let pa = builder.app1(bridge.pos_to_int, builder.var("a"));
                                let dpa = builder.app1(core.int_double, pa);
                                builder.trans(
                                    int_type,
                                    builder.app1(core.int_odd, pa),
                                    builder.app1(core.int_succ, dpa),
                                    builder.app2(core.int_add, dpa, builder.c0(core.int_one)),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, dpa),
                                        builder.app1(core.int_odd, pa),
                                        succ_double(builder, pa),
                                    ),
                                    add_one_r_sym(builder, dpa),
                                )
                            };
                            // y = PX0 b: double (pos_to_int (add a b)) = double (pa + pb) = double pa + double pb
                            let y0 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add,
                                            builder.app1(ops.pos_x0, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.app1(ops.pos_x0, builder.var("a"))),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                        builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        builder.app2(core.int_add, pa, pb),
                                        builder.apps(builder.fst(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        builder.app1(core.int_double, builder.app2(core.int_add, pa, pb)),
                                        add_dd(builder, pa, pb),
                                    );
                                    builder.trans(
                                        int_type,
                                        builder.app1(
                                            core.int_double,
                                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        ),
                                        builder.app1(core.int_double, builder.app2(core.int_add, pa, pb)),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: odd (pos_to_int (add a b)) = odd (pa + pb) = double pa + odd pb
                            let yx1 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add,
                                            builder.app1(ops.pos_x0, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.app1(ops.pos_x0, builder.var("a"))),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                        builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        builder.app2(core.int_add, pa, pb),
                                        builder.apps(builder.fst(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        builder.app1(core.int_odd, builder.app2(core.int_add, pa, pb)),
                                        add_do(builder, pa, pb),
                                    );
                                    builder.trans(
                                        int_type,
                                        builder.app1(
                                            core.int_odd,
                                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        ),
                                        builder.app1(core.int_odd, builder.app2(core.int_add, pa, pb)),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            builder.apps(prec, &[my, y1, y0, yx1, builder.var("y")])
                        });
                        let p_car = builder.lam("y", bin_pos_type, |builder| {
                            let my = builder.lam("y_", bin_pos_type, |builder| {
                                let xa = builder.app1(ops.pos_x0, builder.var("a"));
                                let right_term = builder.var("y_");
                                builder.id(
                                    int_type,
                                    builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add_carry, xa, right_term)),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(bridge.pos_to_int, xa),
                                            builder.app1(bridge.pos_to_int, right_term),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: double (pos_to_int (succ a)) = double (succ pa) = succ (odd pa) = succ (succ (double pa))
                            let y1 = {
                                let left_term = builder.var("a");
                                let pa = builder.app1(bridge.pos_to_int, left_term);
                                let dpa = builder.app1(core.int_double, pa);
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    builder.app1(core.int_succ, pa),
                                    builder.app1(pos_to_int_succ, left_term),
                                );
                                let e2 = builder.sym(
                                    int_type,
                                    builder.app1(core.int_succ, builder.app1(core.int_odd, pa)),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                    succ_odd(builder, pa),
                                );
                                let e3 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_odd, pa),
                                    builder.app1(core.int_succ, dpa),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, dpa),
                                        builder.app1(core.int_odd, pa),
                                        succ_double(builder, pa),
                                    ),
                                );
                                builder.trans_chain(
                                    int_type,
                                    builder.app1(
                                        core.int_double,
                                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    ),
                                    &[
                                        (builder.app1(core.int_double, builder.app1(core.int_succ, pa)), e1),
                                        (builder.app1(core.int_succ, builder.app1(core.int_odd, pa)), e2),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app2(core.int_add, dpa, builder.c0(core.int_one)),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = succ (double (pa + pb)) = succ (double pa + double pb)
                            let y0 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add_carry,
                                            builder.app1(ops.pos_x0, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app1(ops.pos_x0, builder.var("a")),
                                            ),
                                            builder.app1(bridge.pos_to_int, builder.var("b_")),
                                        ),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let pab = builder.app2(core.int_add, pa, pb);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                        builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        pab,
                                        builder.apps(builder.fst(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, builder.app1(core.int_double, pab)),
                                        builder.app1(core.int_odd, pab),
                                        succ_double(builder, pab),
                                    );
                                    let e3 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                        builder.app1(core.int_double, pab),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        builder.sym(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app1(core.int_double, pa),
                                                builder.app1(core.int_double, pb),
                                            ),
                                            builder.app1(core.int_double, pab),
                                            add_dd(builder, pa, pb),
                                        ),
                                    );
                                    builder.trans_chain(
                                        int_type,
                                        builder.app1(
                                            core.int_odd,
                                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        ),
                                        &[
                                            (builder.app1(core.int_odd, pab), e1),
                                            (builder.app1(core.int_succ, builder.app1(core.int_double, pab)), e2),
                                            (
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_double, pa),
                                                        builder.app1(core.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (double pa + odd pb)
                            let yx1 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add_carry,
                                            builder.app1(ops.pos_x0, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app1(ops.pos_x0, builder.var("a")),
                                            ),
                                            builder.app1(bridge.pos_to_int, builder.var("b_")),
                                        ),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let pab = builder.app2(core.int_add, pa, pb);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                        builder.app1(
                                            bridge.pos_to_int,
                                            builder.app2(arith.pos_add_carry, left_term, bv),
                                        ),
                                        builder.app1(core.int_succ, pab),
                                        builder.apps(builder.snd(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, builder.app1(core.int_odd, pab)),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        succ_odd(builder, pab),
                                    );
                                    let e3 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                        builder.app1(core.int_odd, pab),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_double, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        builder.sym(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app1(core.int_double, pa),
                                                builder.app1(core.int_odd, pb),
                                            ),
                                            builder.app1(core.int_odd, pab),
                                            add_do(builder, pa, pb),
                                        ),
                                    );
                                    builder.trans_chain(
                                        int_type,
                                        builder.app1(
                                            core.int_double,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app2(arith.pos_add_carry, left_term, bv),
                                            ),
                                        ),
                                        &[
                                            (builder.app1(core.int_double, builder.app1(core.int_succ, pab)), e1),
                                            (builder.app1(core.int_succ, builder.app1(core.int_odd, pab)), e2),
                                            (
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_double, pa),
                                                        builder.app1(core.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            builder.apps(prec, &[my, y1, y0, yx1, builder.var("y")])
                        });
                        builder.pair(p_add, p_car)
                    })
                });

                // x = PX1 a:
                let cx1 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("ih", pair_prop(builder, builder.var("a")), |builder| {
                        let p_add = builder.lam("y", bin_pos_type, |builder| {
                            let my = builder.lam("y_", bin_pos_type, |builder| {
                                let xa = builder.app1(ops.pos_x1, builder.var("a"));
                                let right_term = builder.var("y_");
                                builder.id(
                                    int_type,
                                    builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, xa, right_term)),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, xa),
                                        builder.app1(bridge.pos_to_int, right_term),
                                    ),
                                )
                            });
                            // y = POne: double (succ a) = double (succ pa) = succ (odd pa) = odd pa + 1
                            let y1 = {
                                let left_term = builder.var("a");
                                let pa = builder.app1(bridge.pos_to_int, left_term);
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    builder.app1(core.int_succ, pa),
                                    builder.app1(pos_to_int_succ, left_term),
                                );
                                let e2 = builder.sym(
                                    int_type,
                                    builder.app1(core.int_succ, builder.app1(core.int_odd, pa)),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                    succ_odd(builder, pa),
                                );
                                builder.trans(
                                    int_type,
                                    builder.app1(
                                        core.int_double,
                                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    ),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                    builder.app2(core.int_add, builder.app1(core.int_odd, pa), builder.c0(core.int_one)),
                                    e1,
                                    e2,
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = odd pa + double pb
                            let y0 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add,
                                            builder.app1(ops.pos_x1, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.app1(ops.pos_x1, builder.var("a"))),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                        builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        builder.app2(core.int_add, pa, pb),
                                        builder.apps(builder.fst(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        builder.app1(core.int_odd, builder.app2(core.int_add, pa, pb)),
                                        add_od(builder, pa, pb),
                                    );
                                    builder.trans(
                                        int_type,
                                        builder.app1(
                                            core.int_odd,
                                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add, left_term, bv)),
                                        ),
                                        builder.app1(core.int_odd, builder.app2(core.int_add, pa, pb)),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = odd pa + odd pb
                            let yx1 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add,
                                            builder.app1(ops.pos_x1, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.app1(ops.pos_x1, builder.var("a"))),
                                        builder.app1(bridge.pos_to_int, builder.var("b_")),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let pab = builder.app2(core.int_add, pa, pb);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                        builder.app1(
                                            bridge.pos_to_int,
                                            builder.app2(arith.pos_add_carry, left_term, bv),
                                        ),
                                        builder.app1(core.int_succ, pab),
                                        builder.apps(builder.snd(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        add_oo(builder, pa, pb),
                                    );
                                    builder.trans(
                                        int_type,
                                        builder.app1(
                                            core.int_double,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app2(arith.pos_add_carry, left_term, bv),
                                            ),
                                        ),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            builder.apps(prec, &[my, y1, y0, yx1, builder.var("y")])
                        });
                        let p_car = builder.lam("y", bin_pos_type, |builder| {
                            let my = builder.lam("y_", bin_pos_type, |builder| {
                                let xa = builder.app1(ops.pos_x1, builder.var("a"));
                                let right_term = builder.var("y_");
                                builder.id(
                                    int_type,
                                    builder.app1(bridge.pos_to_int, builder.app2(arith.pos_add_carry, xa, right_term)),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(bridge.pos_to_int, xa),
                                            builder.app1(bridge.pos_to_int, right_term),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: odd (succ a) = odd (succ pa) = succ (double (succ pa)) = succ (succ (odd pa))
                            let y1 = {
                                let left_term = builder.var("a");
                                let pa = builder.app1(bridge.pos_to_int, left_term);
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                    builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    builder.app1(core.int_succ, pa),
                                    builder.app1(pos_to_int_succ, left_term),
                                );
                                let e2 = builder.sym(
                                    int_type,
                                    builder.app1(
                                        core.int_succ,
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                    ),
                                    builder.app1(core.int_odd, builder.app1(core.int_succ, pa)),
                                    succ_double(builder, builder.app1(core.int_succ, pa)),
                                );
                                let e3 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                    builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                    builder.app1(core.int_succ, builder.app1(core.int_odd, pa)),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, builder.app1(core.int_odd, pa)),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                        succ_odd(builder, pa),
                                    ),
                                );
                                builder.trans_chain(
                                    int_type,
                                    builder.app1(
                                        core.int_odd,
                                        builder.app1(bridge.pos_to_int, builder.app1(arith.pos_succ, left_term)),
                                    ),
                                    &[
                                        (builder.app1(core.int_odd, builder.app1(core.int_succ, pa)), e1),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app1(core.int_double, builder.app1(core.int_succ, pa)),
                                            ),
                                            e2,
                                        ),
                                        (
                                            builder.app1(
                                                core.int_succ,
                                                builder.app2(
                                                    core.int_add,
                                                    builder.app1(core.int_odd, pa),
                                                    builder.c0(core.int_one),
                                                ),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (odd pa + double pb)
                            let y0 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add_carry,
                                            builder.app1(ops.pos_x1, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app1(ops.pos_x1, builder.var("a")),
                                            ),
                                            builder.app1(bridge.pos_to_int, builder.var("b_")),
                                        ),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let pab = builder.app2(core.int_add, pa, pb);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                        builder.app1(
                                            bridge.pos_to_int,
                                            builder.app2(arith.pos_add_carry, left_term, bv),
                                        ),
                                        builder.app1(core.int_succ, pab),
                                        builder.apps(builder.snd(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app1(core.int_succ, builder.app1(core.int_odd, pab)),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        succ_odd(builder, pab),
                                    );
                                    let e3 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                        builder.app1(core.int_odd, pab),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_double, pb),
                                        ),
                                        builder.sym(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app1(core.int_odd, pa),
                                                builder.app1(core.int_double, pb),
                                            ),
                                            builder.app1(core.int_odd, pab),
                                            add_od(builder, pa, pb),
                                        ),
                                    );
                                    builder.trans_chain(
                                        int_type,
                                        builder.app1(
                                            core.int_double,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app2(arith.pos_add_carry, left_term, bv),
                                            ),
                                        ),
                                        &[
                                            (builder.app1(core.int_double, builder.app1(core.int_succ, pab)), e1),
                                            (builder.app1(core.int_succ, builder.app1(core.int_odd, pab)), e2),
                                            (
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_odd, pa),
                                                        builder.app1(core.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: odd (carry a b) = odd (succ (pa + pb)) = succ (double (succ (pa + pb))) = succ (odd pa + odd pb)
                            let yx1 = builder.lam("b_", bin_pos_type, |builder| {
                                let ih_y = builder.id(
                                    int_type,
                                    builder.app1(
                                        bridge.pos_to_int,
                                        builder.app2(
                                            arith.pos_add_carry,
                                            builder.app1(ops.pos_x1, builder.var("a")),
                                            builder.var("b_"),
                                        ),
                                    ),
                                    builder.app1(
                                        core.int_succ,
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app1(ops.pos_x1, builder.var("a")),
                                            ),
                                            builder.app1(bridge.pos_to_int, builder.var("b_")),
                                        ),
                                    ),
                                );
                                builder.lam("_ihy", ih_y, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b_");
                                    let pa = builder.app1(bridge.pos_to_int, left_term);
                                    let pb = builder.app1(bridge.pos_to_int, bv);
                                    let pab = builder.app2(core.int_add, pa, pb);
                                    let e1 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_odd, builder.var("_w"))),
                                        builder.app1(
                                            bridge.pos_to_int,
                                            builder.app2(arith.pos_add_carry, left_term, bv),
                                        ),
                                        builder.app1(core.int_succ, pab),
                                        builder.apps(builder.snd(builder.var("ih")), &[bv]),
                                    );
                                    let e2 = builder.sym(
                                        int_type,
                                        builder.app1(
                                            core.int_succ,
                                            builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        ),
                                        builder.app1(core.int_odd, builder.app1(core.int_succ, pab)),
                                        succ_double(builder, builder.app1(core.int_succ, pab)),
                                    );
                                    let e3 = builder.cong(
                                        int_type,
                                        int_type,
                                        builder.lam("_w", int_type, |builder| builder.app1(core.int_succ, builder.var("_w"))),
                                        builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                        builder.app2(
                                            core.int_add,
                                            builder.app1(core.int_odd, pa),
                                            builder.app1(core.int_odd, pb),
                                        ),
                                        builder.sym(
                                            int_type,
                                            builder.app2(
                                                core.int_add,
                                                builder.app1(core.int_odd, pa),
                                                builder.app1(core.int_odd, pb),
                                            ),
                                            builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                            add_oo(builder, pa, pb),
                                        ),
                                    );
                                    builder.trans_chain(
                                        int_type,
                                        builder.app1(
                                            core.int_odd,
                                            builder.app1(
                                                bridge.pos_to_int,
                                                builder.app2(arith.pos_add_carry, left_term, bv),
                                            ),
                                        ),
                                        &[
                                            (builder.app1(core.int_odd, builder.app1(core.int_succ, pab)), e1),
                                            (
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app1(core.int_double, builder.app1(core.int_succ, pab)),
                                                ),
                                                e2,
                                            ),
                                            (
                                                builder.app1(
                                                    core.int_succ,
                                                    builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_odd, pa),
                                                        builder.app1(core.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            builder.apps(prec, &[my, y1, y0, yx1, builder.var("y")])
                        });
                        builder.pair(p_add, p_car)
                    })
                });

                builder.apps(prec, &[mx, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    let pos_to_int_add = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            builder.pi("x", bin_pos_type, |builder| {
                builder.pi("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app1(
                            bridge.pos_to_int,
                            builder.app2(arith.pos_add, value_term, right_term),
                        ),
                        builder.app2(
                            core.int_add,
                            builder.app1(bridge.pos_to_int, value_term),
                            builder.app1(bridge.pos_to_int, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.fst(builder.app1(pos_to_int_add_pair, builder.var("x")))
            })
        },
    )?;

    // 19. pos_to_int_mul : Π(x y : BinPos). pos_to_int (pos_mul x y) = pos_to_int x * pos_to_int y
    #[rustfmt::skip]
    let pos_to_int_mul = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            builder.pi("x", bin_pos_type, |builder| {
                builder.pi("y", bin_pos_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, value_term, right_term)),
                        builder.app2(
                            core.int_mul,
                            builder.app1(bridge.pos_to_int, value_term),
                            builder.app1(bridge.pos_to_int, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let prec = builder.c_level(ops.pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let mx = builder.lam("x_", bin_pos_type, |builder| {
                        let value_term = builder.var("x_");
                        let right_term = builder.var("y");
                        builder.id(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, value_term, right_term)),
                            builder.app2(
                                core.int_mul,
                                builder.app1(bridge.pos_to_int, value_term),
                                builder.app1(bridge.pos_to_int, right_term),
                            ),
                        )
                    });
                    let c1 = {
                        let py = builder.app1(bridge.pos_to_int, builder.var("y"));
                        builder.sym(
                            int_type,
                            builder.app2(core.int_mul, builder.c0(core.int_one), py),
                            py,
                            builder.app1(mul_laws.int_mul_one_left, py),
                        )
                    };
                    let c0 = builder.lam("a", bin_pos_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let ih_ty = builder.id(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, left_term, right_term)),
                            builder.app2(
                                core.int_mul,
                                builder.app1(bridge.pos_to_int, left_term),
                                builder.app1(bridge.pos_to_int, right_term),
                            ),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let pa = builder.app1(bridge.pos_to_int, left_term);
                            let py = builder.app1(bridge.pos_to_int, right_term);
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                builder.lam("_w", int_type, |builder| builder.app1(core.int_double, builder.var("_w"))),
                                builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, left_term, right_term)),
                                builder.app2(core.int_mul, pa, py),
                                builder.var("ih"),
                            );
                            let e2 = builder.sym(
                                int_type,
                                builder.app2(core.int_mul, builder.app1(core.int_double, pa), py),
                                builder.app1(core.int_double, builder.app2(core.int_mul, pa, py)),
                                builder.app2(mul_laws.int_double_mul, pa, py),
                            );
                            builder.trans(
                                int_type,
                                builder.app1(
                                    core.int_double,
                                    builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, left_term, right_term)),
                                ),
                                builder.app1(core.int_double, builder.app2(core.int_mul, pa, py)),
                                builder.app2(core.int_mul, builder.app1(core.int_double, pa), py),
                                e1,
                                e2,
                            )
                        })
                    });
                    let cx1 = builder.lam("a", bin_pos_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let ih_ty = builder.id(
                            int_type,
                            builder.app1(bridge.pos_to_int, builder.app2(arith.pos_mul, left_term, right_term)),
                            builder.app2(
                                core.int_mul,
                                builder.app1(bridge.pos_to_int, left_term),
                                builder.app1(bridge.pos_to_int, right_term),
                            ),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let pa = builder.app1(bridge.pos_to_int, left_term);
                            let py = builder.app1(bridge.pos_to_int, right_term);
                            let dpa = builder.app1(core.int_double, pa);
                            let ay = builder.app2(arith.pos_mul, left_term, right_term);
                            let e1 = builder.app2(pos_to_int_add, right_term, builder.app1(ops.pos_x0, ay));
                            let e2 = builder.cong(
                                int_type,
                                int_type,
                                builder.lam("_w", int_type, |builder| {
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.var("y")),
                                        builder.app1(core.int_double, builder.var("_w")),
                                    )
                                }),
                                builder.app1(bridge.pos_to_int, ay),
                                builder.app2(core.int_mul, pa, py),
                                builder.var("ih"),
                            );
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                builder.lam("_w", int_type, |builder| {
                                    builder.app2(
                                        core.int_add,
                                        builder.app1(bridge.pos_to_int, builder.var("y")),
                                        builder.var("_w"),
                                    )
                                }),
                                builder.app1(core.int_double, builder.app2(core.int_mul, pa, py)),
                                builder.app2(core.int_mul, dpa, py),
                                builder.sym(
                                    int_type,
                                    builder.app2(core.int_mul, dpa, py),
                                    builder.app1(core.int_double, builder.app2(core.int_mul, pa, py)),
                                    builder.app2(mul_laws.int_double_mul, pa, py),
                                ),
                            );
                            let e4 = builder.app2(order_laws.int_add_comm, py, builder.app2(core.int_mul, dpa, py));
                            let e5 = builder.sym(
                                int_type,
                                builder.app2(core.int_mul, builder.app1(core.int_succ, dpa), py),
                                builder.app2(core.int_add, builder.app2(core.int_mul, dpa, py), py),
                                builder.app2(mul_laws.int_mul_succ_left, dpa, py),
                            );
                            let e6 = builder.cong(
                                int_type,
                                int_type,
                                builder.lam("_w", int_type, |builder| {
                                    builder.app2(
                                        core.int_mul,
                                        builder.var("_w"),
                                        builder.app1(bridge.pos_to_int, builder.var("y")),
                                    )
                                }),
                                builder.app1(core.int_succ, dpa),
                                builder.app1(core.int_odd, pa),
                                succ_double(builder, pa),
                            );
                            builder.trans_chain(
                                int_type,
                                builder.app1(
                                    bridge.pos_to_int,
                                    builder.app2(arith.pos_add, right_term, builder.app1(ops.pos_x0, ay)),
                                ),
                                &[
                                    (
                                        builder.app2(
                                            core.int_add,
                                            py,
                                            builder.app1(core.int_double, builder.app1(bridge.pos_to_int, ay)),
                                        ),
                                        e1,
                                    ),
                                    (
                                        builder.app2(
                                            core.int_add,
                                            py,
                                            builder.app1(core.int_double, builder.app2(core.int_mul, pa, py)),
                                        ),
                                        e2,
                                    ),
                                    (builder.app2(core.int_add, py, builder.app2(core.int_mul, dpa, py)), e3),
                                    (builder.app2(core.int_add, builder.app2(core.int_mul, dpa, py), py), e4),
                                    (builder.app2(core.int_mul, builder.app1(core.int_succ, dpa), py), e5),
                                    (builder.app2(core.int_mul, builder.app1(core.int_odd, pa), py), e6),
                                ],
                            )
                        })
                    });
                    builder.apps(prec, &[mx, c1, c0, cx1, builder.var("x")])
                })
            })
        },
    )?;

    // 20. pos_to_int_pos : Π(a : BinPos). int_lt int_zero (pos_to_int a)
    let pos_to_int_pos = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.app2(
                    core.int_lt,
                    builder.c0(core.int_zero),
                    builder.app1(bridge.pos_to_int, builder.var("a")),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(ops.bin_pos);
            let int_type = builder.c0(core.int);
            let prec = builder.c_level(ops.pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("a_", bin_pos_type, |builder| {
                    builder.app2(
                        core.int_lt,
                        builder.c0(core.int_zero),
                        builder.app1(bridge.pos_to_int, builder.var("a_")),
                    )
                });
                let c1 = builder.app1(order_laws.int_le_refl, builder.c0(core.int_one));
                let c0 = builder.lam("r", bin_pos_type, |builder| {
                    let pr = builder.app1(bridge.pos_to_int, builder.var("r"));
                    builder.lam(
                        "ih",
                        builder.app2(core.int_lt, builder.c0(core.int_zero), pr),
                        |builder| {
                            let pr = builder.app1(bridge.pos_to_int, builder.var("r"));
                            let zero_int = builder.c0(core.int_zero);
                            let le0 = builder.apps(
                                builder.c0(order_laws.int_lt_to_le),
                                &[zero_int, pr, builder.var("ih")],
                            );
                            // 0 + 1 <= pr + 0 <= pr + pr = double pr
                            let p1 = builder.apps(
                                builder.c0(order_laws.int_add_monotone_both),
                                &[
                                    builder.c0(core.int_one),
                                    pr,
                                    zero_int,
                                    pr,
                                    builder.var("ih"),
                                    le0,
                                ],
                            );
                            let p2 = builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[
                                    builder.app2(core.int_add, builder.c0(core.int_one), zero_int),
                                    builder.c0(core.int_one),
                                    builder.app2(core.int_add, pr, pr),
                                    builder.app1(
                                        order_laws.int_add_zero_right,
                                        builder.c0(core.int_one),
                                    ),
                                    p1,
                                ],
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    builder.c0(core.int_one),
                                    builder.app2(core.int_add, pr, pr),
                                    builder.app1(core.int_double, pr),
                                    builder.sym(
                                        int_type,
                                        builder.app1(core.int_double, pr),
                                        builder.app2(core.int_add, pr, pr),
                                        builder.app1(order_laws.int_double_eq_add, pr),
                                    ),
                                    p2,
                                ],
                            )
                        },
                    )
                });
                let cx1 = builder.lam("r", bin_pos_type, |builder| {
                    let pr = builder.app1(bridge.pos_to_int, builder.var("r"));
                    builder.lam(
                        "ih",
                        builder.app2(core.int_lt, builder.c0(core.int_zero), pr),
                        |builder| {
                            let pr = builder.app1(bridge.pos_to_int, builder.var("r"));
                            let zero_int = builder.c0(core.int_zero);
                            let dpr = builder.app1(core.int_double, pr);
                            let le0 = builder.apps(
                                builder.c0(order_laws.int_lt_to_le),
                                &[zero_int, pr, builder.var("ih")],
                            );
                            let d_nn_raw = builder.apps(
                                builder.c0(order_laws.int_add_monotone_both),
                                &[zero_int, pr, zero_int, pr, le0, le0],
                            );
                            let d_nn = builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    zero_int,
                                    builder.app2(core.int_add, pr, pr),
                                    dpr,
                                    builder.sym(
                                        int_type,
                                        dpr,
                                        builder.app2(core.int_add, pr, pr),
                                        builder.app1(order_laws.int_double_eq_add, pr),
                                    ),
                                    d_nn_raw,
                                ],
                            );
                            let p1 = builder.apps(
                                builder.c0(order_laws.int_add_monotone_both),
                                &[
                                    zero_int,
                                    dpr,
                                    builder.c0(core.int_one),
                                    builder.c0(core.int_one),
                                    d_nn,
                                    builder.app1(order_laws.int_le_refl, builder.c0(core.int_one)),
                                ],
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    builder.app2(core.int_add, zero_int, builder.c0(core.int_one)),
                                    builder.app2(core.int_add, dpr, builder.c0(core.int_one)),
                                    builder.app1(core.int_odd, pr),
                                    succ_double(builder, pr),
                                    p1,
                                ],
                            )
                        },
                    )
                });
                builder.apps(prec, &[motive, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    Some(PosHomomorphisms {
        pos_to_nat,
        pos_to_nat_eq_int,
        pos_to_int_add,
        pos_to_int_mul,
        pos_to_int_pos,
    })
}
