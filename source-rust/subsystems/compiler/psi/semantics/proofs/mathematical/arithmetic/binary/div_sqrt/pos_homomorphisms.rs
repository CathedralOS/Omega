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
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    ba: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<PosHomomorphisms> {
    // 17. Binary-to-Int homomorphisms (`pos_to_nat`, `pos_to_int_succ`, `pos_to_int_add`, `pos_to_int_mul`, `pos_lt_to_int_lt`, `pos_le_to_int_le`)
    let pos_to_nat = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ops.bin_pos), b.c0(c.nat)),
        |b| {
            let p = b.c0(ops.bin_pos);
            let n = b.c0(c.nat);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("_", p, |_| n);
                let c1 = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let c0 = b.lam("_r", p, |b| {
                    b.lam("ih", n, |b| b.app1(c.nat_double, b.var("ih")))
                });
                let cx1 = b.lam("_r", p, |b| {
                    b.lam("ih", n, |b| {
                        b.app1(c.nat_succ, b.app1(c.nat_double, b.var("ih")))
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    let pos_to_nat_eq_int = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(pos_to_nat, a)),
                    b.app1(bridge.pos_to_int, a),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        i,
                        b.app1(c.int_nonneg, b.app1(pos_to_nat, a)),
                        b.app1(bridge.pos_to_int, a),
                    )
                });
                let c1 = b.refl(i, b.c0(c.int_one));
                let step = |b: &Builder<'_>, op: u32| {
                    b.lam("r", p, |b| {
                        let r = b.var("r");
                        let ih_ty = b.id(
                            i,
                            b.app1(c.int_nonneg, b.app1(pos_to_nat, r)),
                            b.app1(bridge.pos_to_int, r),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let r = b.var("r");
                            b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| b.app1(op, b.var("_w"))),
                                b.app1(c.int_nonneg, b.app1(pos_to_nat, r)),
                                b.app1(bridge.pos_to_int, r),
                                b.var("ih"),
                            )
                        })
                    })
                };
                b.apps(
                    prec,
                    &[m, c1, step(b, c.int_double), step(b, c.int_odd), b.var("a")],
                )
            })
        },
    )?;

    // Helpers instantiating `IntegerBinaryAddLaws` at exact expressions via `Refl`.
    let succ_double = |b: &Builder<'_>, x: TermHandle| super::succ_double(b, c, ba, x);
    let succ_odd = |b: &Builder<'_>, x: TermHandle| super::succ_odd(b, c, ba, x);
    let add_dd = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let dx = b.app1(c.int_double, x);
        let dy = b.app1(c.int_double, y);
        let xy = b.app2(c.int_add, x, y);
        let dxy = b.app1(c.int_double, xy);
        b.apps(
            b.c0(ba.int_add_dd),
            &[
                dx,
                dy,
                dxy,
                x,
                y,
                xy,
                b.refl(i, dx),
                b.refl(i, dy),
                b.refl(i, dxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_do = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let dx = b.app1(c.int_double, x);
        let oy = b.app1(c.int_odd, y);
        let xy = b.app2(c.int_add, x, y);
        let oxy = b.app1(c.int_odd, xy);
        b.apps(
            b.c0(ba.int_add_do),
            &[
                dx,
                oy,
                oxy,
                x,
                y,
                xy,
                b.refl(i, dx),
                b.refl(i, oy),
                b.refl(i, oxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_od = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let ox = b.app1(c.int_odd, x);
        let dy = b.app1(c.int_double, y);
        let xy = b.app2(c.int_add, x, y);
        let oxy = b.app1(c.int_odd, xy);
        b.apps(
            b.c0(ba.int_add_od),
            &[
                ox,
                dy,
                oxy,
                x,
                y,
                xy,
                b.refl(i, ox),
                b.refl(i, dy),
                b.refl(i, oxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_oo = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let ox = b.app1(c.int_odd, x);
        let oy = b.app1(c.int_odd, y);
        let xy = b.app2(c.int_add, x, y);
        let sxy = b.app1(c.int_succ, xy);
        let dsxy = b.app1(c.int_double, sxy);
        b.apps(
            b.c0(ba.int_add_oo),
            &[
                ox,
                oy,
                dsxy,
                x,
                y,
                xy,
                sxy,
                b.refl(i, ox),
                b.refl(i, oy),
                b.refl(i, dsxy),
                b.refl(i, xy),
                b.refl(i, sxy),
            ],
        )
    };

    let pos_to_int_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                    b.app1(c.int_succ, b.app1(bridge.pos_to_int, a)),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, a)),
                    )
                });
                let c1 = b.refl(i, b.app1(c.int_succ, b.c0(c.int_one)));
                let c0 = b.lam("r", p, |b| {
                    let r = b.var("r");
                    let ih_ty = b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, r)),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_double, pr)),
                            b.app1(c.int_odd, pr),
                            succ_double(b, pr),
                        )
                    })
                });
                let cx1 = b.lam("r", p, |b| {
                    let r = b.var("r");
                    let ih_ty = b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, r)),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let r = b.var("r");
                        let pr = b.app1(bridge.pos_to_int, r);
                        let e1 = b.cong(
                            i,
                            i,
                            b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                            b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                            b.app1(c.int_succ, pr),
                            b.var("ih"),
                        );
                        let e2 = b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_odd, pr)),
                            b.app1(c.int_double, b.app1(c.int_succ, pr)),
                            succ_odd(b, pr),
                        );
                        b.trans(
                            i,
                            b.app1(
                                c.int_double,
                                b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                            ),
                            b.app1(c.int_double, b.app1(c.int_succ, pr)),
                            b.app1(c.int_succ, b.app1(c.int_odd, pr)),
                            e1,
                            e2,
                        )
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 18. pos_to_int_add_pair :
    //     Π(x : BinPos). (Π(y : BinPos). pos_to_int(pos_add x y) = pos_to_int x + pos_to_int y)
    //                  × (Π(y : BinPos). pos_to_int(pos_add_carry x y) = succ (pos_to_int x + pos_to_int y))
    let pos_to_int_add_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.sigma(
                    "_1",
                    b.pi("y", p, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x, y)),
                            b.app2(
                                c.int_add,
                                b.app1(bridge.pos_to_int, x),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    }),
                    |b| {
                        b.pi("y", p, |b| {
                            let x = b.var("x");
                            let y = b.var("y");
                            b.id(
                                i,
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, x, y)),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, x),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        })
                    },
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            let pair_prop = |b: &Builder<'_>, x: TermHandle| {
                b.sigma(
                    "_1",
                    b.pi("y", p, |b| {
                        let x1 = b.shift(x, 0, 1);
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x1, y)),
                            b.app2(
                                c.int_add,
                                b.app1(bridge.pos_to_int, x1),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    }),
                    |b| {
                        b.pi("y", p, |b| {
                            let x2 = b.shift(x, 0, 2);
                            let y = b.var("y");
                            b.id(
                                i,
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, x2, y)),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, x2),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        })
                    },
                )
            };
            // Helper: int_add 1 z = int_succ z
            let add_one_l = |b: &Builder<'_>, z: TermHandle| {
                let one = b.c0(c.int_one);
                b.trans(
                    i,
                    b.app2(c.int_add, one, z),
                    b.app2(c.int_add, z, one),
                    b.app1(c.int_succ, z),
                    b.app2(o.int_add_comm, one, z),
                    b.refl(i, b.app1(c.int_succ, z)),
                )
            };
            // Helper: int_add z 1 = int_succ z (Refl!)
            let add_one_r_sym = |b: &Builder<'_>, z: TermHandle| b.refl(i, b.app1(c.int_succ, z));

            b.lam("x", p, |b| {
                let mx = b.lam("x_", p, |b| pair_prop(b, b.var("x_")));
                // x = POne:
                //   add 1 y = pos_succ y
                //   carry 1 y = pos_succ (pos_succ y)
                let c1 = {
                    let p_add = b.lam("y", p, |b| {
                        let y = b.var("y");
                        let py = b.app1(bridge.pos_to_int, y);
                        b.trans(
                            i,
                            b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, y)),
                            b.app1(c.int_succ, py),
                            b.app2(c.int_add, b.c0(c.int_one), py),
                            b.app1(pos_to_int_succ, y),
                            b.sym(
                                i,
                                b.app2(c.int_add, b.c0(c.int_one), py),
                                b.app1(c.int_succ, py),
                                add_one_l(b, py),
                            ),
                        )
                    });
                    let p_car = b.lam("y", p, |b| {
                        let my = b.lam("y_", p, |b| {
                            let y = b.var("y_");
                            b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), y),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        });
                        let y1 = b.refl(
                            i,
                            b.app1(
                                c.int_succ,
                                b.app2(c.int_add, b.c0(c.int_one), b.c0(c.int_one)),
                            ),
                        );
                        let y0 = b.lam("b_", p, |b| {
                            let ih_y = b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), b.var("b_")),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                ),
                            );
                            b.lam("_ihy", ih_y, |b| {
                                let bv = b.var("b_");
                                let pb = b.app1(bridge.pos_to_int, bv);
                                let dpb = b.app1(c.int_double, pb);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    b.app1(c.int_succ, pb),
                                    b.app1(pos_to_int_succ, bv),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pb)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    succ_odd(b, pb),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_odd, pb),
                                    b.app1(c.int_succ, dpb),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpb),
                                        b.app1(c.int_odd, pb),
                                        succ_double(b, pb),
                                    ),
                                );
                                let e4 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_succ, dpb),
                                    b.app2(c.int_add, b.c0(c.int_one), dpb),
                                    b.sym(
                                        i,
                                        b.app2(c.int_add, b.c0(c.int_one), dpb),
                                        b.app1(c.int_succ, dpb),
                                        add_one_l(b, dpb),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (b.app1(c.int_double, b.app1(c.int_succ, pb)), e1),
                                        (b.app1(c.int_succ, b.app1(c.int_odd, pb)), e2),
                                        (b.app1(c.int_succ, b.app1(c.int_succ, dpb)), e3),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, b.c0(c.int_one), dpb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        let yx1 = b.lam("b_", p, |b| {
                            let ih_y = b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), b.var("b_")),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                ),
                            );
                            b.lam("_ihy", ih_y, |b| {
                                let bv = b.var("b_");
                                let pb = b.app1(bridge.pos_to_int, bv);
                                let opb = b.app1(c.int_odd, pb);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    b.app1(c.int_succ, pb),
                                    b.app1(pos_to_int_succ, bv),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(
                                        c.int_succ,
                                        b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    ),
                                    b.app1(c.int_odd, b.app1(c.int_succ, pb)),
                                    succ_double(b, b.app1(c.int_succ, pb)),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    b.app1(c.int_succ, opb),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, opb),
                                        b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                        succ_odd(b, pb),
                                    ),
                                );
                                let e4 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_succ, opb),
                                    b.app2(c.int_add, b.c0(c.int_one), opb),
                                    b.sym(
                                        i,
                                        b.app2(c.int_add, b.c0(c.int_one), opb),
                                        b.app1(c.int_succ, opb),
                                        add_one_l(b, opb),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_odd,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (b.app1(c.int_odd, b.app1(c.int_succ, pb)), e1),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                            ),
                                            e2,
                                        ),
                                        (b.app1(c.int_succ, b.app1(c.int_succ, opb)), e3),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, b.c0(c.int_one), opb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                    });
                    b.ascribe(pair_prop(b, b.c0(ops.pos_one)), b.pair(p_add, p_car))
                };

                // x = PX0 a:
                let c0 = b.lam("a", p, |b| {
                    b.lam("ih", pair_prop(b, b.var("a")), |b| {
                        let p_add = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x0, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add, xa, y)),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, xa),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                )
                            });
                            // y = POne: pos_to_int (PX1 a) = odd pa = succ (double pa) = double pa + 1
                            let y1 = {
                                let pa = b.app1(bridge.pos_to_int, b.var("a"));
                                let dpa = b.app1(c.int_double, pa);
                                b.trans(
                                    i,
                                    b.app1(c.int_odd, pa),
                                    b.app1(c.int_succ, dpa),
                                    b.app2(c.int_add, dpa, b.c0(c.int_one)),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpa),
                                        b.app1(c.int_odd, pa),
                                        succ_double(b, pa),
                                    ),
                                    add_one_r_sym(b, dpa),
                                )
                            };
                            // y = PX0 b: double (pos_to_int (add a b)) = double (pa + pb) = double pa + double pb
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x0, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.app1(c.int_double, b.app2(c.int_add, pa, pb)),
                                        add_dd(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_double, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: odd (pos_to_int (add a b)) = odd (pa + pb) = double pa + odd pb
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x0, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        add_do(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        let p_car = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x0, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, xa, y)),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(bridge.pos_to_int, xa),
                                            b.app1(bridge.pos_to_int, y),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: double (pos_to_int (succ a)) = double (succ pa) = succ (odd pa) = succ (succ (double pa))
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let dpa = b.app1(c.int_double, pa);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    succ_odd(b, pa),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_odd, pa),
                                    b.app1(c.int_succ, dpa),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpa),
                                        b.app1(c.int_odd, pa),
                                        succ_double(b, pa),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    &[
                                        (b.app1(c.int_double, b.app1(c.int_succ, pa)), e1),
                                        (b.app1(c.int_succ, b.app1(c.int_odd, pa)), e2),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, dpa, b.c0(c.int_one)),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = succ (double (pa + pb)) = succ (double pa + double pb)
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x0, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        pab,
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_double, pab)),
                                        b.app1(c.int_odd, pab),
                                        succ_double(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_double, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_double, pa),
                                                b.app1(c.int_double, pb),
                                            ),
                                            b.app1(c.int_double, pab),
                                            add_dd(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        &[
                                            (b.app1(c.int_odd, pab), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_double, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, pa),
                                                        b.app1(c.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (double pa + odd pb)
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x0, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pab)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        succ_odd(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_odd, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_double, pa),
                                                b.app1(c.int_odd, pb),
                                            ),
                                            b.app1(c.int_odd, pab),
                                            add_do(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_double, b.app1(c.int_succ, pab)), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_odd, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, pa),
                                                        b.app1(c.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        b.pair(p_add, p_car)
                    })
                });

                // x = PX1 a:
                let cx1 = b.lam("a", p, |b| {
                    b.lam("ih", pair_prop(b, b.var("a")), |b| {
                        let p_add = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x1, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add, xa, y)),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, xa),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                )
                            });
                            // y = POne: double (succ a) = double (succ pa) = succ (odd pa) = odd pa + 1
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    succ_odd(b, pa),
                                );
                                b.trans(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    b.app2(c.int_add, b.app1(c.int_odd, pa), b.c0(c.int_one)),
                                    e1,
                                    e2,
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = odd pa + double pb
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x1, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        add_od(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = odd pa + odd pb
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x1, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        add_oo(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        let p_car = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x1, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, xa, y)),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(bridge.pos_to_int, xa),
                                            b.app1(bridge.pos_to_int, y),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: odd (succ a) = odd (succ pa) = succ (double (succ pa)) = succ (succ (odd pa))
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(
                                        c.int_succ,
                                        b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    ),
                                    b.app1(c.int_odd, b.app1(c.int_succ, pa)),
                                    succ_double(b, b.app1(c.int_succ, pa)),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                        succ_odd(b, pa),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_odd,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    &[
                                        (b.app1(c.int_odd, b.app1(c.int_succ, pa)), e1),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                            ),
                                            e2,
                                        ),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(c.int_odd, pa),
                                                    b.c0(c.int_one),
                                                ),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (odd pa + double pb)
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x1, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pab)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        succ_odd(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_odd, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_odd, pa),
                                                b.app1(c.int_double, pb),
                                            ),
                                            b.app1(c.int_odd, pab),
                                            add_od(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_double, b.app1(c.int_succ, pab)), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_odd, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_odd, pa),
                                                        b.app1(c.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: odd (carry a b) = odd (succ (pa + pb)) = succ (double (succ (pa + pb))) = succ (odd pa + odd pb)
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x1, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(
                                            c.int_succ,
                                            b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        ),
                                        b.app1(c.int_odd, b.app1(c.int_succ, pab)),
                                        succ_double(b, b.app1(c.int_succ, pab)),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_odd, pa),
                                                b.app1(c.int_odd, pb),
                                            ),
                                            b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                            add_oo(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_odd, b.app1(c.int_succ, pab)), e1),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                                ),
                                                e2,
                                            ),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_odd, pa),
                                                        b.app1(c.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        b.pair(p_add, p_car)
                    })
                });

                b.apps(prec, &[mx, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    let pos_to_int_add = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x, y)),
                        b.app2(
                            c.int_add,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_to_int_add_pair, b.var("x"))))
        },
    )?;

    // 19. pos_to_int_mul : Π(x y : BinPos). pos_to_int (pos_mul x y) = pos_to_int x * pos_to_int y
    let pos_to_int_mul = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, x, y)),
                        b.app2(
                            c.int_mul,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let mx = b.lam("x_", p, |b| {
                        let x = b.var("x_");
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, x, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, x),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    });
                    let c1 = {
                        let py = b.app1(bridge.pos_to_int, b.var("y"));
                        b.sym(
                            i,
                            b.app2(c.int_mul, b.c0(c.int_one), py),
                            py,
                            b.app1(m.int_mul_one_left, py),
                        )
                    };
                    let c0 = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ih_ty = b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, a),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let pa = b.app1(bridge.pos_to_int, a);
                            let py = b.app1(bridge.pos_to_int, y);
                            let e1 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                                b.app2(c.int_mul, pa, py),
                                b.var("ih"),
                            );
                            let e2 = b.sym(
                                i,
                                b.app2(c.int_mul, b.app1(c.int_double, pa), py),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(m.int_double_mul, pa, py),
                            );
                            b.trans(
                                i,
                                b.app1(
                                    c.int_double,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                                ),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(c.int_mul, b.app1(c.int_double, pa), py),
                                e1,
                                e2,
                            )
                        })
                    });
                    let cx1 = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ih_ty = b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, a),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let pa = b.app1(bridge.pos_to_int, a);
                            let py = b.app1(bridge.pos_to_int, y);
                            let dpa = b.app1(c.int_double, pa);
                            let ay = b.app2(arith.pos_mul, a, y);
                            let e1 = b.app2(pos_to_int_add, y, b.app1(ops.pos_x0, ay));
                            let e2 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                        b.app1(c.int_double, b.var("_w")),
                                    )
                                }),
                                b.app1(bridge.pos_to_int, ay),
                                b.app2(c.int_mul, pa, py),
                                b.var("ih"),
                            );
                            let e3 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                        b.var("_w"),
                                    )
                                }),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(c.int_mul, dpa, py),
                                b.sym(
                                    i,
                                    b.app2(c.int_mul, dpa, py),
                                    b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                    b.app2(m.int_double_mul, pa, py),
                                ),
                            );
                            let e4 = b.app2(o.int_add_comm, py, b.app2(c.int_mul, dpa, py));
                            let e5 = b.sym(
                                i,
                                b.app2(c.int_mul, b.app1(c.int_succ, dpa), py),
                                b.app2(c.int_add, b.app2(c.int_mul, dpa, py), py),
                                b.app2(m.int_mul_succ_left, dpa, py),
                            );
                            let e6 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_mul,
                                        b.var("_w"),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    )
                                }),
                                b.app1(c.int_succ, dpa),
                                b.app1(c.int_odd, pa),
                                succ_double(b, pa),
                            );
                            b.trans_chain(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add, y, b.app1(ops.pos_x0, ay)),
                                ),
                                &[
                                    (
                                        b.app2(
                                            c.int_add,
                                            py,
                                            b.app1(c.int_double, b.app1(bridge.pos_to_int, ay)),
                                        ),
                                        e1,
                                    ),
                                    (
                                        b.app2(
                                            c.int_add,
                                            py,
                                            b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                        ),
                                        e2,
                                    ),
                                    (b.app2(c.int_add, py, b.app2(c.int_mul, dpa, py)), e3),
                                    (b.app2(c.int_add, b.app2(c.int_mul, dpa, py), py), e4),
                                    (b.app2(c.int_mul, b.app1(c.int_succ, dpa), py), e5),
                                    (b.app2(c.int_mul, b.app1(c.int_odd, pa), py), e6),
                                ],
                            )
                        })
                    });
                    b.apps(prec, &[mx, c1, c0, cx1, b.var("x")])
                })
            })
        },
    )?;

    // 20. pos_to_int_pos : Π(a : BinPos). int_lt int_zero (pos_to_int a)
    let pos_to_int_pos = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            b.pi("a", p, |b| {
                b.app2(
                    c.int_lt,
                    b.c0(c.int_zero),
                    b.app1(bridge.pos_to_int, b.var("a")),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    b.app2(
                        c.int_lt,
                        b.c0(c.int_zero),
                        b.app1(bridge.pos_to_int, b.var("a_")),
                    )
                });
                let c1 = b.app1(o.int_le_refl, b.c0(c.int_one));
                let c0 = b.lam("r", p, |b| {
                    let pr = b.app1(bridge.pos_to_int, b.var("r"));
                    b.lam("ih", b.app2(c.int_lt, b.c0(c.int_zero), pr), |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        let z = b.c0(c.int_zero);
                        let le0 = b.apps(b.c0(o.int_lt_to_le), &[z, pr, b.var("ih")]);
                        // 0 + 1 <= pr + 0 <= pr + pr = double pr
                        let p1 = b.apps(
                            b.c0(o.int_add_monotone_both),
                            &[b.c0(c.int_one), pr, z, pr, b.var("ih"), le0],
                        );
                        let p2 = b.apps(
                            b.c0(o.int_le_subst_left),
                            &[
                                b.app2(c.int_add, b.c0(c.int_one), z),
                                b.c0(c.int_one),
                                b.app2(c.int_add, pr, pr),
                                b.app1(o.int_add_zero_right, b.c0(c.int_one)),
                                p1,
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                b.c0(c.int_one),
                                b.app2(c.int_add, pr, pr),
                                b.app1(c.int_double, pr),
                                b.sym(
                                    i,
                                    b.app1(c.int_double, pr),
                                    b.app2(c.int_add, pr, pr),
                                    b.app1(o.int_double_eq_add, pr),
                                ),
                                p2,
                            ],
                        )
                    })
                });
                let cx1 = b.lam("r", p, |b| {
                    let pr = b.app1(bridge.pos_to_int, b.var("r"));
                    b.lam("ih", b.app2(c.int_lt, b.c0(c.int_zero), pr), |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        let z = b.c0(c.int_zero);
                        let dpr = b.app1(c.int_double, pr);
                        let le0 = b.apps(b.c0(o.int_lt_to_le), &[z, pr, b.var("ih")]);
                        let d_nn_raw =
                            b.apps(b.c0(o.int_add_monotone_both), &[z, pr, z, pr, le0, le0]);
                        let d_nn = b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                z,
                                b.app2(c.int_add, pr, pr),
                                dpr,
                                b.sym(
                                    i,
                                    dpr,
                                    b.app2(c.int_add, pr, pr),
                                    b.app1(o.int_double_eq_add, pr),
                                ),
                                d_nn_raw,
                            ],
                        );
                        let p1 = b.apps(
                            b.c0(o.int_add_monotone_both),
                            &[
                                z,
                                dpr,
                                b.c0(c.int_one),
                                b.c0(c.int_one),
                                d_nn,
                                b.app1(o.int_le_refl, b.c0(c.int_one)),
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                b.app2(c.int_add, z, b.c0(c.int_one)),
                                b.app2(c.int_add, dpr, b.c0(c.int_one)),
                                b.app1(c.int_odd, pr),
                                succ_double(b, pr),
                                p1,
                            ],
                        )
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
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
