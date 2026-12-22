// Emits O(bits) binary arithmetic operations (`succ`, `pred`, paired-carry `add`,
// paired-borrow `sub`, `mul`, shifts, and `pos_sub_add_cancel`) for `BinPos` and `BinInt`.

use super::*;

/// Emit O(bits) binary arithmetic operations (`succ`, `pred`, `add`, `sub`, `mul`, shifts).
pub(in crate::arithmetic) fn emit_binary_arith_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    ops: BinaryOps,
) -> Option<BinaryArithOps> {
    let BinaryOps {
        bin_pos,
        pos_one,
        pos_x0,
        pos_x1,
        pos_rec,
        bin_int,
        bin_zero,
        bin_pos_ctor,
        bin_neg_ctor,
        bin_int_rec,
        ..
    } = ops;

    // 1. pos_succ : BinPos -> BinPos
    //    succ POne = PX0 POne; succ (PX0 p) = PX1 p; succ (PX1 p) = PX0 (succ p)
    let pos_succ = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_pos)),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| p);
                let c1 = b.app1(pos_x0, b.c0(pos_one));
                let c0 = b.lam("a", p, |b| b.lam("_ih", p, |b| b.app1(pos_x1, b.var("a"))));
                let cx1 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x0, b.var("ih"))));
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 2. pos_pred_double : BinPos -> BinPos  (computes 2*x - 1)
    //    pred_double POne = POne
    //    pred_double (PX0 a) = PX1 (pred_double a)
    //    pred_double (PX1 a) = PX1 (PX0 a)
    let pos_pred_double = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_pos)),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| p);
                let c1 = b.c0(pos_one);
                let c0 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x1, b.var("ih"))));
                let cx1 = b.lam("a", p, |b| {
                    b.lam("_ih", p, |b| b.app1(pos_x1, b.app1(pos_x0, b.var("a"))))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 3. pos_pred_int : BinPos -> BinInt  (computes x - 1)
    let pos_pred_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_int)),
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| bi);
                let c1 = b.c0(bin_zero);
                let c0 = b.lam("a", p, |b| {
                    b.lam("_ih", bi, |b| {
                        b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a")))
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    b.lam("_ih", bi, |b| {
                        b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a")))
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 4. pos_add_pair : BinPos -> Σ(_ : BinPos -> BinPos). (BinPos -> BinPos)
    //    Single structural pass returning `(λy. x + y, λy. x + y + 1)` — strictly O(bits)!
    let pos_add_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let f = b.arrow(p, p);
            let pair_ty = b.sigma("_", f, |_| f);
            b.arrow(p, pair_ty)
        },
        |b| {
            let p = b.c0(bin_pos);
            let f = b.arrow(p, p);
            let pair_ty = b.sigma("_", f, |_| f);
            let rec = b.c_level(pos_rec, 0);
            let m = b.lam("_", p, |_| pair_ty);
            let my = b.lam("_", p, |_| p);

            // x = POne: (pos_succ, λy. pos_succ (pos_succ y))
            let c1_add = b.lam("y", p, |b| b.app1(pos_succ, b.var("y")));
            let c1_carry = b.lam("y", p, |b| {
                b.apps(
                    rec,
                    &[
                        my,
                        b.app1(pos_x1, b.c0(pos_one)), // 1 + 1 + 1 = 3
                        b.lam("b", p, |b| {
                            b.lam("_ih", p, |b| b.app1(pos_x0, b.app1(pos_succ, b.var("b"))))
                        }),
                        b.lam("b", p, |b| {
                            b.lam("_ih", p, |b| b.app1(pos_x1, b.app1(pos_succ, b.var("b"))))
                        }),
                        b.var("y"),
                    ],
                )
            });
            let c1 = b.ascribe(pair_ty, b.pair(c1_add, c1_carry));

            // x = PX0 a:
            //   add:   y=1 => PX1 a; y=X0 b => X0 (add a b);   y=X1 b => X1 (add a b)
            //   carry: y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            let c0 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let add_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x1, b.var("a")),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let carry_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x0, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(add_a, carry_a))
                })
            });

            // x = PX1 a:
            //   add:   y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            //   carry: y=1 => X1 (succ a); y=X0 b => X0 (carry a b); y=X1 b => X1 (carry a b)
            let cx1 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let add_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x0, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let carry_a = b.lam("y", p, |b| {
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x1, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(add_a, carry_a))
                })
            });

            b.lam("x", p, |b| b.apps(rec, &[m, c1, c0, cx1, b.var("x")]))
        },
    )?;

    let pos_add = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_add_pair, b.var("x"))))
        },
    )?;
    let pos_add_carry = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.snd(b.app1(pos_add_pair, b.var("x"))))
        },
    )?;

    // 5. bin_double, bin_odd, bin_succ, bin_pred
    let bin_double = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.c0(bin_zero),
                        b.lam("a", p, |b| b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a")))),
                        b.lam("a", p, |b| b.app1(bin_neg_ctor, b.app1(pos_x0, b.var("a")))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_odd x = 2*x + 1:
    //   BZero => BPos POne
    //   BPos a => BPos (PX1 a)
    //   BNeg a => BNeg (pos_pred_double a)  (since 2*(-a) + 1 = -(2*a - 1)!)
    let bin_odd = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_pos_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| b.app1(bin_pos_ctor, b.app1(pos_x1, b.var("a")))),
                        b.lam("a", p, |b| {
                            b.app1(bin_neg_ctor, b.app1(pos_pred_double, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_odd_minus1 x = 2*x - 1:
    //   BZero => BNeg POne
    //   BPos a => BPos (pos_pred_double a)
    //   BNeg a => BNeg (PX1 a)
    let bin_odd_minus1 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_neg_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| {
                            b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a")))
                        }),
                        b.lam("a", p, |b| b.app1(bin_neg_ctor, b.app1(pos_x1, b.var("a")))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_succ = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_pos_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| {
                            b.app1(bin_pos_ctor, b.app1(pos_succ, b.var("a")))
                        }),
                        b.lam("a", p, |b| {
                            b.app1(ops.bin_neg, b.app1(pos_pred_int, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_pred = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_neg_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| b.app1(pos_pred_int, b.var("a"))),
                        b.lam("a", p, |b| {
                            b.app1(bin_neg_ctor, b.app1(pos_succ, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // 6. pos_sub_pair : BinPos -> Σ(_ : BinPos -> BinInt). (BinPos -> BinInt)
    //    Single structural pass returning `(λy. x - y, λy. x - y - 1)` — strictly O(bits)!
    let pos_sub_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let f = b.arrow(p, bi);
            let pair_ty = b.sigma("_", f, |_| f);
            b.arrow(p, pair_ty)
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let f = b.arrow(p, bi);
            let pair_ty = b.sigma("_", f, |_| f);
            let rec = b.c_level(pos_rec, 0);
            let m = b.lam("_", p, |_| pair_ty);
            let my = b.lam("_", p, |_| bi);

            // x = POne:
            //   sub 1 y   = -(y - 1)
            //   subm1 1 y = -y
            let c1_sub = b.lam("y", p, |b| {
                b.app1(ops.bin_neg, b.app1(pos_pred_int, b.var("y")))
            });
            let c1_subm1 = b.lam("y", p, |b| b.app1(bin_neg_ctor, b.var("y")));
            let c1 = b.ascribe(pair_ty, b.pair(c1_sub, c1_subm1));

            // x = PX0 a (2*a):
            //   sub:   y=1 => BPos (pred_double a); y=X0 b => double (sub a b);  y=X1 b => odd_m1 (sub a b)
            //   subm1: y=1 => BPos (pred_double a) - 1 = double(a - 1);
            //          y=X0 b => odd_m1 (sub a b);  y=X1 b => double (subm1 a b)
            let c0 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let sub_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let subm1_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        let subm1_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_double, b.app1(pos_pred_int, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(subm1_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(sub_a, subm1_a))
                })
            });

            // x = PX1 a (2*a + 1):
            //   sub:   y=1 => BPos (X0 a); y=X0 b => odd (sub a b); y=X1 b => double (sub a b)
            //   subm1: y=1 => BPos (pred_double a); y=X0 b => double (sub a b); y=X1 b => odd_m1 (sub a b)
            let cx1 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let sub_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let subm1_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(sub_a, subm1_a))
                })
            });

            b.lam("x", p, |b| b.apps(rec, &[m, c1, c0, cx1, b.var("x")]))
        },
    )?;

    let pos_sub_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_int))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_sub_pair, b.var("x"))))
        },
    )?;

    let pos_sub_pos = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let m = b.lam("_", bi, |_| p);
                    b.apps(
                        rec,
                        &[
                            m,
                            b.c0(pos_one),
                            b.lam("d", p, |b| b.var("d")),
                            b.lam("_", p, |b| b.c0(pos_one)),
                            b.app2(pos_sub_int, b.var("x"), b.var("y")),
                        ],
                    )
                })
            })
        },
    )?;

    // 7. bin_add, bin_sub : BinInt -> BinInt -> BinInt
    let bin_add = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            let mx = b.lam("_", bi, |_| b.arrow(bi, bi));
            let my = b.lam("_", bi, |_| bi);
            let cz = b.lam("y", bi, |b| b.var("y"));
            let cp = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.app1(bin_pos_ctor, b.var("a")),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_add, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| b.app2(pos_sub_int, b.var("a"), b.var("b"))),
                            b.var("y"),
                        ],
                    )
                })
            });
            let cn = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.app1(bin_neg_ctor, b.var("a")),
                            b.lam("b", p, |b| b.app2(pos_sub_int, b.var("b"), b.var("a"))),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_add, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            b.lam("x", bi, |b| b.apps(rec, &[mx, cz, cp, cn, b.var("x")]))
        },
    )?;

    let bin_sub = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            b.lam("x", bi, |b| {
                b.lam("y", bi, |b| {
                    b.app2(bin_add, b.var("x"), b.app1(ops.bin_neg, b.var("y")))
                })
            })
        },
    )?;

    // 8. pos_mul : BinPos -> BinPos -> BinPos
    let pos_mul = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let m = b.lam("_", p, |_| p);
                    let c1 = b.var("y");
                    let c0 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x0, b.var("ih"))));
                    let cx1 = b.lam("_a", p, |b| {
                        b.lam("ih", p, |b| {
                            b.app2(pos_add, b.var("y"), b.app1(pos_x0, b.var("ih")))
                        })
                    });
                    b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
                })
            })
        },
    )?;

    // 9. bin_mul : BinInt -> BinInt -> BinInt
    let bin_mul = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            let mx = b.lam("_", bi, |_| b.arrow(bi, bi));
            let my = b.lam("_", bi, |_| bi);
            let cz = b.lam("_y", bi, |b| b.c0(bin_zero));
            let cp = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.c0(bin_zero),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            let cn = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.c0(bin_zero),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            b.lam("x", bi, |b| b.apps(rec, &[mx, cz, cp, cn, b.var("x")]))
        },
    )?;

    // 10. pos_subm1 : BinPos -> BinPos -> BinInt  (projection of pos_sub_pair)
    let pos_subm1 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_int))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.snd(b.app1(pos_sub_pair, b.var("x"))))
        },
    )?;

    // 11. pos_pred_double_succ : Π(x : BinPos). Id BinPos (pos_pred_double (pos_succ x)) (PX1 x)
    let pos_pred_double_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("x", p, |b| {
                let x = b.var("x");
                b.id(
                    p,
                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                    b.app1(pos_x1, x),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    let x = b.var("x_");
                    b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, x)),
                        b.app1(pos_x1, x),
                    )
                });
                let c1 = b.refl(p, b.app1(pos_x1, b.c0(pos_one)));
                let c0 = b.lam("a", p, |b| {
                    let xa = b.app1(pos_x0, b.var("a"));
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, b.var("a"))),
                        b.app1(pos_x1, b.var("a")),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        b.refl(p, b.app1(pos_x1, b.shift(xa, 0, 1)))
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, a)),
                        b.app1(pos_x1, a),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                        b.cong(
                            p,
                            p,
                            f,
                            b.app1(pos_pred_double, b.app1(pos_succ, a)),
                            b.app1(pos_x1, a),
                            b.var("ih"),
                        )
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 12. pos_pred_int_succ : Π(x : BinPos). Id BinInt (pos_pred_int (pos_succ x)) (BPos x)
    let pos_pred_int_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(pos_pred_int, b.app1(pos_succ, x)),
                    b.app1(bin_pos_ctor, x),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(pos_pred_int, b.app1(pos_succ, x)),
                        b.app1(bin_pos_ctor, x),
                    )
                });
                pos_case(
                    b,
                    ops,
                    m,
                    b.var("x"),
                    |b| b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                    |b, a| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, a))),
                    |b, a| {
                        let f = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                        b.cong(
                            p,
                            bi,
                            f,
                            b.app1(pos_pred_double, b.app1(pos_succ, a)),
                            b.app1(pos_x1, a),
                            b.app1(pos_pred_double_succ, a),
                        )
                    },
                )
            })
        },
    )?;

    // 13. pos_sub_self : Π(x : BinPos). Id BinInt (pos_sub_int x x) BZero
    let pos_sub_self = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                b.id(
                    bi,
                    b.app2(pos_sub_int, b.var("x"), b.var("x")),
                    b.c0(bin_zero),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    b.id(
                        bi,
                        b.app2(pos_sub_int, b.var("x_"), b.var("x_")),
                        b.c0(bin_zero),
                    )
                });
                let c1 = b.refl(bi, b.c0(bin_zero));
                let step = |b: &Builder<'_>| {
                    b.lam("a", p, |b| {
                        let a = b.var("a");
                        let ih_ty = b.id(bi, b.app2(pos_sub_int, a, a), b.c0(bin_zero));
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let f = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                            b.cong(
                                bi,
                                bi,
                                f,
                                b.app2(pos_sub_int, a, a),
                                b.c0(bin_zero),
                                b.var("ih"),
                            )
                        })
                    })
                };
                b.apps(rec, &[m, c1, step(b), step(b), b.var("x")])
            })
        },
    )?;

    // 14. pos_sub_succ_self : Π(x : BinPos). Id BinInt (pos_sub_int (pos_succ x) x) (BPos POne)
    let pos_sub_succ_self = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                b.id(
                    bi,
                    b.app2(pos_sub_int, b.app1(pos_succ, b.var("x")), b.var("x")),
                    b.app1(bin_pos_ctor, b.c0(pos_one)),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            let one = b.app1(bin_pos_ctor, b.c0(pos_one));
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    b.id(
                        bi,
                        b.app2(pos_sub_int, b.app1(pos_succ, b.var("x_")), b.var("x_")),
                        one,
                    )
                });
                let c1 = b.refl(bi, one);
                let c0 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(bi, b.app2(pos_sub_int, b.app1(pos_succ, a), a), one);
                    b.lam("_ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                        b.cong(
                            bi,
                            bi,
                            f,
                            b.app2(pos_sub_int, a, a),
                            b.c0(bin_zero),
                            b.app1(pos_sub_self, a),
                        )
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(bi, b.app2(pos_sub_int, b.app1(pos_succ, a), a), one);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        b.cong(
                            bi,
                            bi,
                            f,
                            b.app2(pos_sub_int, b.app1(pos_succ, a), a),
                            one,
                            b.var("ih"),
                        )
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 15. pos_sub_add_triple :
    //     Π(a b : BinPos).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add a b) b) (BPos a)).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add_carry a b) b) (BPos (pos_succ a))).
    //         Id BinInt (pos_subm1 (pos_add_carry a b) b) (BPos a)
    let pos_sub_add_triple = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let e1 = b.id(
                        bi,
                        b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                    );
                    let e2 = b.id(
                        bi,
                        b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                        b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                    );
                    let e3 = b.id(
                        bi,
                        b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                    );
                    b.sigma("_1", e1, |b| {
                        b.sigma("_2", b.shift(e2, 0, 1), |b| b.shift(e3, 0, 2))
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            let triple_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                let e1 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                let e2 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                );
                let e3 = b.id(
                    bi,
                    b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                b.sigma("_1", e1, |b| {
                    b.sigma("_2", b.shift(e2, 0, 1), |b| b.shift(e3, 0, 2))
                })
            };
            let pack = |b: &Builder<'_>,
                        a: TermHandle,
                        bv: TermHandle,
                        p1: TermHandle,
                        p2: TermHandle,
                        p3: TermHandle| {
                let t = triple_ty(b, a, bv);
                let e2 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                );
                let e3 = b.id(
                    bi,
                    b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                let inner_ty = b.sigma("_2", e2, |b| b.shift(e3, 0, 1));
                b.ascribe(t, b.pair(p1, b.ascribe(inner_ty, b.pair(p2, p3))))
            };
            let odd_m1_from = |b: &Builder<'_>, lhs: TermHandle, a: TermHandle, eq: TermHandle| {
                let f = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                let s1 = b.cong(
                    bi,
                    bi,
                    f,
                    lhs,
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                    eq,
                );
                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                let s2 = b.cong(
                    p,
                    bi,
                    g,
                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                    b.app1(pos_x1, a),
                    b.app1(pos_pred_double_succ, a),
                );
                b.trans(
                    bi,
                    b.app1(bin_odd_minus1, lhs),
                    b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.app1(pos_succ, a))),
                    b.app1(bin_pos_ctor, b.app1(pos_x1, a)),
                    s1,
                    s2,
                )
            };

            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| triple_ty(b, b.var("a_"), b.var("b")))
            });

            // Base case a = POne:
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| triple_ty(b, b.c0(pos_one), b.var("b_")));
                let one = b.c0(pos_one);
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    // b = POne: all 3 are Refl!
                    |b| {
                        pack(
                            b,
                            one,
                            one,
                            b.refl(bi, b.app1(bin_pos_ctor, one)),
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, one))),
                            b.refl(bi, b.app1(bin_pos_ctor, one)),
                        )
                    },
                    // b = PX0 b':
                    //   e1: sub (succ (X0 b')) (X0 b') = BPos 1  (pos_sub_succ_self)
                    //   e2: sub (X0 (succ b')) (X0 b') = double (sub (succ b') b') = double (BPos 1) = BPos (X0 1)
                    //   e3: subm1 (X0 (succ b')) (X0 b') = odd_m1 (sub (succ b') b') = odd_m1 (BPos 1) = BPos 1
                    |b, b0| {
                        let xb = b.app1(pos_x0, b0);
                        let p1 = b.app1(pos_sub_succ_self, xb);
                        let h = b.app1(pos_sub_succ_self, b0);
                        let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                        let p2 = b.cong(
                            bi,
                            bi,
                            fd,
                            b.app2(pos_sub_int, b.app1(pos_succ, b0), b0),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        let fm = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        let p3 = b.cong(
                            bi,
                            bi,
                            fm,
                            b.app2(pos_sub_int, b.app1(pos_succ, b0), b0),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        pack(b, one, xb, p1, p2, p3)
                    },
                    // b = PX1 b':
                    //   e1: sub (succ (X1 b')) (X1 b') = BPos 1
                    //   e2: sub (X1 (succ b')) (X1 b') = double (sub (succ b') b') = BPos (X0 1)
                    //   e3: subm1 (X1 (succ b')) (X1 b') = odd_m1 (sub (succ b') b') = BPos 1
                    |b, b1| {
                        let xb = b.app1(pos_x1, b1);
                        let p1 = b.app1(pos_sub_succ_self, xb);
                        let h = b.app1(pos_sub_succ_self, b1);
                        let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                        let p2 = b.cong(
                            bi,
                            bi,
                            fd,
                            b.app2(pos_sub_int, b.app1(pos_succ, b1), b1),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        let fm = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        let p3 = b.cong(
                            bi,
                            bi,
                            fm,
                            b.app2(pos_sub_int, b.app1(pos_succ, b1), b1),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        pack(b, one, xb, p1, p2, p3)
                    },
                )
            });

            // Step a = PX0 a'
            let c0 = b.lam("a'", p, |b| {
                let ih_ty = b.pi("b", p, |b| triple_ty(b, b.var("a'"), b.var("b")));
                b.lam("ih", ih_ty, |b| {
                    b.lam("b", p, |b| {
                        let xa = b.app1(pos_x0, b.var("a'"));
                        let mb = b.lam("b_", p, |b| triple_ty(b, b.shift(xa, 0, 1), b.var("b_")));
                        pos_case(
                            b,
                            ops,
                            mb,
                            b.var("b"),
                            // b = POne
                            |b| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let p1 = b.refl(bi, b.app1(bin_pos_ctor, xa));
                                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                                let p2 = b.cong(
                                    p,
                                    bi,
                                    g,
                                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                                    b.app1(pos_x1, a),
                                    b.app1(pos_pred_double_succ, a),
                                );
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p3 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    b.app1(pos_pred_int, b.app1(pos_succ, a)),
                                    b.app1(bin_pos_ctor, a),
                                    b.app1(pos_pred_int_succ, a),
                                );
                                pack(b, xa, b.c0(pos_one), p1, p2, p3)
                            },
                            // b = PX0 b'
                            |b, b0| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let xb = b.app1(pos_x0, b0);
                                let ih_b = b.apps(b.var("ih"), &[b0]);
                                let e1 = b.fst(ih_b);
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b0), b0);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let fo = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                                let p1 = b.cong(bi, bi, fd, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = b.cong(bi, bi, fo, lhs1, b.app1(bin_pos_ctor, a), e1);
                                pack(b, xa, xb, p1, p2, p1)
                            },
                            // b = PX1 b'
                            |b, b1| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let xb = b.app1(pos_x1, b1);
                                let ih_b = b.apps(b.var("ih"), &[b1]);
                                let e1 = b.fst(ih_b);
                                let e2 = b.fst(b.snd(ih_b));
                                let e3 = b.snd(b.snd(ih_b));
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b1), b1);
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b1), b1);
                                let lhs3 = b.app2(pos_subm1, b.app2(pos_add_carry, a, b1), b1);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p1 = b.cong(bi, bi, fd, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = odd_m1_from(b, lhs2, a, e2);
                                let p3 = b.cong(bi, bi, fd, lhs3, b.app1(bin_pos_ctor, a), e3);
                                pack(b, xa, xb, p1, p2, p3)
                            },
                        )
                    })
                })
            });

            // Step a = PX1 a'
            let cx1 = b.lam("a'", p, |b| {
                let ih_ty = b.pi("b", p, |b| triple_ty(b, b.var("a'"), b.var("b")));
                b.lam("ih", ih_ty, |b| {
                    b.lam("b", p, |b| {
                        let xa = b.app1(pos_x1, b.var("a'"));
                        let mb = b.lam("b_", p, |b| triple_ty(b, b.shift(xa, 0, 1), b.var("b_")));
                        pos_case(
                            b,
                            ops,
                            mb,
                            b.var("b"),
                            // b = POne
                            |b| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                                let p1 = b.cong(
                                    p,
                                    bi,
                                    g,
                                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                                    xa,
                                    b.app1(pos_pred_double_succ, a),
                                );
                                let p2 = b.refl(
                                    bi,
                                    b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_succ, a))),
                                );
                                pack(b, xa, b.c0(pos_one), p1, p2, p1)
                            },
                            // b = PX0 b'
                            |b, b0| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let xb = b.app1(pos_x0, b0);
                                let ih_b = b.apps(b.var("ih"), &[b0]);
                                let e1 = b.fst(ih_b);
                                let e2 = b.fst(b.snd(ih_b));
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b0), b0);
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b0), b0);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let fo = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                                let p1 = b.cong(bi, bi, fo, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                                    e2,
                                );
                                let p3 = odd_m1_from(b, lhs2, a, e2);
                                pack(b, xa, xb, p1, p2, p3)
                            },
                            // b = PX1 b'
                            |b, b1| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let xb = b.app1(pos_x1, b1);
                                let ih_b = b.apps(b.var("ih"), &[b1]);
                                let e2 = b.fst(b.snd(ih_b));
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b1), b1);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p1 = odd_m1_from(b, lhs2, a, e2);
                                let p2 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                                    e2,
                                );
                                pack(b, xa, xb, p1, p2, p1)
                            },
                        )
                    })
                })
            });

            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 16. pos_sub_add_cancel : Π(a b : BinPos). Id BinPos (pos_sub_pos (pos_add a b) b) a
    let pos_sub_add_cancel = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.id(p, b.app2(pos_sub_pos, b.app2(pos_add, a, bv), bv), a)
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let bi_rec = b.c_level(bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let e1 = b.fst(b.app2(pos_sub_add_triple, a, bv));
                    let f = b.lam("_z", bi, |b| {
                        let m = b.lam("_", bi, |_| p);
                        b.apps(
                            bi_rec,
                            &[
                                m,
                                b.c0(pos_one),
                                b.lam("d", p, |b| b.var("d")),
                                b.lam("_", p, |b| b.c0(pos_one)),
                                b.var("_z"),
                            ],
                        )
                    });
                    b.cong(
                        bi,
                        p,
                        f,
                        b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                        e1,
                    )
                })
            })
        },
    )?;

    Some(BinaryArithOps {
        pos_succ,
        pos_pred_double,
        pos_pred_int,
        pos_add_pair,
        pos_add,
        pos_add_carry,
        pos_sub_pair,
        pos_sub_int,
        pos_sub_pos,
        pos_mul,
        bin_double,
        bin_odd,
        bin_succ,
        bin_pred,
        bin_add,
        bin_sub,
        bin_mul,
        pos_pred_double_succ,
        pos_sub_add_cancel,
    })
}
