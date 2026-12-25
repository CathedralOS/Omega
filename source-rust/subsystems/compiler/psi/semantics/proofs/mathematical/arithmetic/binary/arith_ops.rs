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
        |builder| builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("_", bin_pos_type, |_| bin_pos_type);
                let c1 = builder.app1(pos_x0, builder.c0(pos_one));
                let c0 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("_ih", bin_pos_type, |builder| {
                        builder.app1(pos_x1, builder.var("a"))
                    })
                });
                let cx1 = builder.lam("_a", bin_pos_type, |builder| {
                    builder.lam("ih", bin_pos_type, |builder| {
                        builder.app1(pos_x0, builder.var("ih"))
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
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
        |builder| builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("_", bin_pos_type, |_| bin_pos_type);
                let c1 = builder.c0(pos_one);
                let c0 = builder.lam("_a", bin_pos_type, |builder| {
                    builder.lam("ih", bin_pos_type, |builder| {
                        builder.app1(pos_x1, builder.var("ih"))
                    })
                });
                let cx1 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("_ih", bin_pos_type, |builder| {
                        builder.app1(pos_x1, builder.app1(pos_x0, builder.var("a")))
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    // 3. pos_pred_int : BinPos -> BinInt  (computes x - 1)
    let pos_pred_int = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_pos), builder.c0(bin_int)),
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("_", bin_pos_type, |_| bi);
                let c1 = builder.c0(bin_zero);
                let c0 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("_ih", bi, |builder| {
                        builder.app1(
                            bin_pos_ctor,
                            builder.app1(pos_pred_double, builder.var("a")),
                        )
                    })
                });
                let cx1 = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("_ih", bi, |builder| {
                        builder.app1(bin_pos_ctor, builder.app1(pos_x0, builder.var("a")))
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    // 4. pos_add_pair : BinPos -> Σ(_ : BinPos -> BinPos). (BinPos -> BinPos)
    //    Single structural pass returning `(λy. x + y, λy. x + y + 1)` — strictly O(bits)!
    let pos_add_pair = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let pos_endomorphism = builder.arrow(bin_pos_type, bin_pos_type);
            let pair_ty = builder.sigma("_", pos_endomorphism, |_| pos_endomorphism);
            builder.arrow(bin_pos_type, pair_ty)
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let pos_endomorphism = builder.arrow(bin_pos_type, bin_pos_type);
            let pair_ty = builder.sigma("_", pos_endomorphism, |_| pos_endomorphism);
            let rec = builder.c_level(pos_rec, 0);
            let motive = builder.lam("_", bin_pos_type, |_| pair_ty);
            let my = builder.lam("_", bin_pos_type, |_| bin_pos_type);

            // x = POne: (pos_succ, λy. pos_succ (pos_succ y))
            let c1_add = builder.lam("y", bin_pos_type, |builder| {
                builder.app1(pos_succ, builder.var("y"))
            });
            let c1_carry = builder.lam("y", bin_pos_type, |builder| {
                builder.apps(
                    rec,
                    &[
                        my,
                        builder.app1(pos_x1, builder.c0(pos_one)), // 1 + 1 + 1 = 3
                        builder.lam("b", bin_pos_type, |builder| {
                            builder.lam("_ih", bin_pos_type, |builder| {
                                builder.app1(pos_x0, builder.app1(pos_succ, builder.var("b")))
                            })
                        }),
                        builder.lam("b", bin_pos_type, |builder| {
                            builder.lam("_ih", bin_pos_type, |builder| {
                                builder.app1(pos_x1, builder.app1(pos_succ, builder.var("b")))
                            })
                        }),
                        builder.var("y"),
                    ],
                )
            });
            let c1 = builder.ascribe(pair_ty, builder.pair(c1_add, c1_carry));

            // x = PX0 a:
            //   add:   y=1 => PX1 a; y=X0 b => X0 (add a b);   y=X1 b => X1 (add a b)
            //   carry: y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            let c0 = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("ih", pair_ty, |builder| {
                    let add_a = builder.lam("y", bin_pos_type, |builder| {
                        let add_ih = builder.fst(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(pos_x1, builder.var("a")),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x0,
                                            builder.apps(
                                                builder.shift(add_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x1,
                                            builder.apps(
                                                builder.shift(add_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    let carry_a = builder.lam("y", bin_pos_type, |builder| {
                        let add_ih = builder.fst(builder.var("ih"));
                        let car_ih = builder.snd(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(pos_x0, builder.app1(pos_succ, builder.var("a"))),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x1,
                                            builder.apps(
                                                builder.shift(add_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x0,
                                            builder.apps(
                                                builder.shift(car_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    builder.ascribe(pair_ty, builder.pair(add_a, carry_a))
                })
            });

            // x = PX1 a:
            //   add:   y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            //   carry: y=1 => X1 (succ a); y=X0 b => X0 (carry a b); y=X1 b => X1 (carry a b)
            let cx1 = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("ih", pair_ty, |builder| {
                    let add_a = builder.lam("y", bin_pos_type, |builder| {
                        let add_ih = builder.fst(builder.var("ih"));
                        let car_ih = builder.snd(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(pos_x0, builder.app1(pos_succ, builder.var("a"))),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x1,
                                            builder.apps(
                                                builder.shift(add_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x0,
                                            builder.apps(
                                                builder.shift(car_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    let carry_a = builder.lam("y", bin_pos_type, |builder| {
                        let car_ih = builder.snd(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(pos_x1, builder.app1(pos_succ, builder.var("a"))),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x0,
                                            builder.apps(
                                                builder.shift(car_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bin_pos_type, |builder| {
                                        builder.app1(
                                            pos_x1,
                                            builder.apps(
                                                builder.shift(car_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    builder.ascribe(pair_ty, builder.pair(add_a, carry_a))
                })
            });

            builder.lam("x", bin_pos_type, |builder| {
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    let pos_add = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.fst(builder.app1(pos_add_pair, builder.var("x")))
            })
        },
    )?;
    let pos_add_carry = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.snd(builder.app1(pos_add_pair, builder.var("x")))
            })
        },
    )?;

    // 5. bin_double, bin_odd, bin_succ, bin_pred
    let bin_double = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.c0(bin_zero),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_pos_ctor, builder.app1(pos_x0, builder.var("a")))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_neg_ctor, builder.app1(pos_x0, builder.var("a")))
                        }),
                        builder.var("x"),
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
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.app1(bin_pos_ctor, builder.c0(pos_one)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_pos_ctor, builder.app1(pos_x1, builder.var("a")))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(
                                bin_neg_ctor,
                                builder.app1(pos_pred_double, builder.var("a")),
                            )
                        }),
                        builder.var("x"),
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
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.app1(bin_neg_ctor, builder.c0(pos_one)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(
                                bin_pos_ctor,
                                builder.app1(pos_pred_double, builder.var("a")),
                            )
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_neg_ctor, builder.app1(pos_x1, builder.var("a")))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_succ = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.app1(bin_pos_ctor, builder.c0(pos_one)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_pos_ctor, builder.app1(pos_succ, builder.var("a")))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(ops.bin_neg, builder.app1(pos_pred_int, builder.var("a")))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_pred = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.app1(bin_neg_ctor, builder.c0(pos_one)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(pos_pred_int, builder.var("a"))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(bin_neg_ctor, builder.app1(pos_succ, builder.var("a")))
                        }),
                        builder.var("x"),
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
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let pos_to_bin_int_fn = builder.arrow(bin_pos_type, bi);
            let pair_ty = builder.sigma("_", pos_to_bin_int_fn, |_| pos_to_bin_int_fn);
            builder.arrow(bin_pos_type, pair_ty)
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let pos_to_bin_int_fn = builder.arrow(bin_pos_type, bi);
            let pair_ty = builder.sigma("_", pos_to_bin_int_fn, |_| pos_to_bin_int_fn);
            let rec = builder.c_level(pos_rec, 0);
            let motive = builder.lam("_", bin_pos_type, |_| pair_ty);
            let my = builder.lam("_", bin_pos_type, |_| bi);

            // x = POne:
            //   sub 1 y   = -(y - 1)
            //   subm1 1 y = -y
            let c1_sub = builder.lam("y", bin_pos_type, |builder| {
                builder.app1(ops.bin_neg, builder.app1(pos_pred_int, builder.var("y")))
            });
            let c1_subm1 = builder.lam("y", bin_pos_type, |builder| {
                builder.app1(bin_neg_ctor, builder.var("y"))
            });
            let c1 = builder.ascribe(pair_ty, builder.pair(c1_sub, c1_subm1));

            // x = PX0 a (2*a):
            //   sub:   y=1 => BPos (pred_double a); y=X0 b => double (sub a b);  y=X1 b => odd_m1 (sub a b)
            //   subm1: y=1 => BPos (pred_double a) - 1 = double(a - 1);
            //          y=X0 b => odd_m1 (sub a b);  y=X1 b => double (subm1 a b)
            let c0 = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("ih", pair_ty, |builder| {
                    let sub_a = builder.lam("y", bin_pos_type, |builder| {
                        let sub_ih = builder.fst(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_pred_double, builder.var("a")),
                                ),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_double,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_odd_minus1,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    let subm1_a = builder.lam("y", bin_pos_type, |builder| {
                        let sub_ih = builder.fst(builder.var("ih"));
                        let subm1_ih = builder.snd(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder
                                    .app1(bin_double, builder.app1(pos_pred_int, builder.var("a"))),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_odd_minus1,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_double,
                                            builder.apps(
                                                builder.shift(subm1_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    builder.ascribe(pair_ty, builder.pair(sub_a, subm1_a))
                })
            });

            // x = PX1 a (2*a + 1):
            //   sub:   y=1 => BPos (X0 a); y=X0 b => odd (sub a b); y=X1 b => double (sub a b)
            //   subm1: y=1 => BPos (pred_double a); y=X0 b => double (sub a b); y=X1 b => odd_m1 (sub a b)
            let cx1 = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("ih", pair_ty, |builder| {
                    let sub_a = builder.lam("y", bin_pos_type, |builder| {
                        let sub_ih = builder.fst(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(bin_pos_ctor, builder.app1(pos_x0, builder.var("a"))),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_odd,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_double,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    let subm1_a = builder.lam("y", bin_pos_type, |builder| {
                        let sub_ih = builder.fst(builder.var("ih"));
                        builder.apps(
                            rec,
                            &[
                                my,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_pred_double, builder.var("a")),
                                ),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_double,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.lam("b", bin_pos_type, |builder| {
                                    builder.lam("_", bi, |builder| {
                                        builder.app1(
                                            bin_odd_minus1,
                                            builder.apps(
                                                builder.shift(sub_ih, 0, 2),
                                                &[builder.var("b")],
                                            ),
                                        )
                                    })
                                }),
                                builder.var("y"),
                            ],
                        )
                    });
                    builder.ascribe(pair_ty, builder.pair(sub_a, subm1_a))
                })
            });

            builder.lam("x", bin_pos_type, |builder| {
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    let pos_sub_int = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_int)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.fst(builder.app1(pos_sub_pair, builder.var("x")))
            })
        },
    )?;

    let pos_sub_pos = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let motive = builder.lam("_", bi, |_| bin_pos_type);
                    builder.apps(
                        rec,
                        &[
                            motive,
                            builder.c0(pos_one),
                            builder.lam("d", bin_pos_type, |builder| builder.var("d")),
                            builder.lam("_", bin_pos_type, |builder| builder.c0(pos_one)),
                            builder.app2(pos_sub_int, builder.var("x"), builder.var("y")),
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
        |builder| {
            builder.arrow(
                builder.c0(bin_int),
                builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
            )
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            let mx = builder.lam("_", bi, |_| builder.arrow(bi, bi));
            let my = builder.lam("_", bi, |_| bi);
            let cz = builder.lam("y", bi, |builder| builder.var("y"));
            let cp = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("y", bi, |builder| {
                    builder.apps(
                        rec,
                        &[
                            my,
                            builder.app1(bin_pos_ctor, builder.var("a")),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app2(pos_add, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app2(pos_sub_int, builder.var("a"), builder.var("b"))
                            }),
                            builder.var("y"),
                        ],
                    )
                })
            });
            let cn = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("y", bi, |builder| {
                    builder.apps(
                        rec,
                        &[
                            my,
                            builder.app1(bin_neg_ctor, builder.var("a")),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app2(pos_sub_int, builder.var("b"), builder.var("a"))
                            }),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app2(pos_add, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.var("y"),
                        ],
                    )
                })
            });
            builder.lam("x", bi, |builder| {
                builder.apps(rec, &[mx, cz, cp, cn, builder.var("x")])
            })
        },
    )?;

    let bin_sub = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_int),
                builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
            )
        },
        |builder| {
            let bi = builder.c0(bin_int);
            builder.lam("x", bi, |builder| {
                builder.lam("y", bi, |builder| {
                    builder.app2(
                        bin_add,
                        builder.var("x"),
                        builder.app1(ops.bin_neg, builder.var("y")),
                    )
                })
            })
        },
    )?;

    // 8. pos_mul : BinPos -> BinPos -> BinPos
    let pos_mul = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_pos)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let motive = builder.lam("_", bin_pos_type, |_| bin_pos_type);
                    let c1 = builder.var("y");
                    let c0 = builder.lam("_a", bin_pos_type, |builder| {
                        builder.lam("ih", bin_pos_type, |builder| {
                            builder.app1(pos_x0, builder.var("ih"))
                        })
                    });
                    let cx1 = builder.lam("_a", bin_pos_type, |builder| {
                        builder.lam("ih", bin_pos_type, |builder| {
                            builder.app2(
                                pos_add,
                                builder.var("y"),
                                builder.app1(pos_x0, builder.var("ih")),
                            )
                        })
                    });
                    builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
                })
            })
        },
    )?;

    // 9. bin_mul : BinInt -> BinInt -> BinInt
    let bin_mul = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_int),
                builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
            )
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            let mx = builder.lam("_", bi, |_| builder.arrow(bi, bi));
            let my = builder.lam("_", bi, |_| bi);
            let cz = builder.lam("_y", bi, |builder| builder.c0(bin_zero));
            let cp = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("y", bi, |builder| {
                    builder.apps(
                        rec,
                        &[
                            my,
                            builder.c0(bin_zero),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app2(pos_mul, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app2(pos_mul, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.var("y"),
                        ],
                    )
                })
            });
            let cn = builder.lam("a", bin_pos_type, |builder| {
                builder.lam("y", bi, |builder| {
                    builder.apps(
                        rec,
                        &[
                            my,
                            builder.c0(bin_zero),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app2(pos_mul, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.lam("b", bin_pos_type, |builder| {
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app2(pos_mul, builder.var("a"), builder.var("b")),
                                )
                            }),
                            builder.var("y"),
                        ],
                    )
                })
            });
            builder.lam("x", bi, |builder| {
                builder.apps(rec, &[mx, cz, cp, cn, builder.var("x")])
            })
        },
    )?;

    // 10. pos_subm1 : BinPos -> BinPos -> BinInt  (projection of pos_sub_pair)
    let pos_subm1 = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.c0(bin_int)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.snd(builder.app1(pos_sub_pair, builder.var("x")))
            })
        },
    )?;

    // 11. pos_pred_double_succ : Π(x : BinPos). Id BinPos (pos_pred_double (pos_succ x)) (PX1 x)
    let pos_pred_double_succ = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("x", bin_pos_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    bin_pos_type,
                    builder.app1(pos_pred_double, builder.app1(pos_succ, value_term)),
                    builder.app1(pos_x1, value_term),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("x_", bin_pos_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        bin_pos_type,
                        builder.app1(pos_pred_double, builder.app1(pos_succ, value_term)),
                        builder.app1(pos_x1, value_term),
                    )
                });
                let c1 = builder.refl(bin_pos_type, builder.app1(pos_x1, builder.c0(pos_one)));
                let c0 = builder.lam("a", bin_pos_type, |builder| {
                    let xa = builder.app1(pos_x0, builder.var("a"));
                    let ih_ty = builder.id(
                        bin_pos_type,
                        builder.app1(pos_pred_double, builder.app1(pos_succ, builder.var("a"))),
                        builder.app1(pos_x1, builder.var("a")),
                    );
                    builder.lam("_ih", ih_ty, |builder| {
                        builder.refl(bin_pos_type, builder.app1(pos_x1, builder.shift(xa, 0, 1)))
                    })
                });
                let cx1 = builder.lam("a", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let ih_ty = builder.id(
                        bin_pos_type,
                        builder.app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                        builder.app1(pos_x1, left_term),
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let branch_fn = builder.lam("_z", bin_pos_type, |builder| {
                            builder.app1(pos_x1, builder.var("_z"))
                        });
                        builder.cong(
                            bin_pos_type,
                            bin_pos_type,
                            branch_fn,
                            builder.app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                            builder.app1(pos_x1, left_term),
                            builder.var("ih"),
                        )
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    // 12. pos_pred_int_succ : Π(x : BinPos). Id BinInt (pos_pred_int (pos_succ x)) (BPos x)
    let pos_pred_int_succ = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.pi("x", bin_pos_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    bi,
                    builder.app1(pos_pred_int, builder.app1(pos_succ, value_term)),
                    builder.app1(bin_pos_ctor, value_term),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("x_", bin_pos_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        bi,
                        builder.app1(pos_pred_int, builder.app1(pos_succ, value_term)),
                        builder.app1(bin_pos_ctor, value_term),
                    )
                });
                pos_case(
                    builder,
                    ops,
                    motive,
                    builder.var("x"),
                    |builder| builder.refl(bi, builder.app1(bin_pos_ctor, builder.c0(pos_one))),
                    |builder, left_term| {
                        builder.refl(
                            bi,
                            builder.app1(bin_pos_ctor, builder.app1(pos_x0, left_term)),
                        )
                    },
                    |builder, left_term| {
                        let branch_fn = builder.lam("_z", bin_pos_type, |builder| {
                            builder.app1(bin_pos_ctor, builder.var("_z"))
                        });
                        builder.cong(
                            bin_pos_type,
                            bi,
                            branch_fn,
                            builder.app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                            builder.app1(pos_x1, left_term),
                            builder.app1(pos_pred_double_succ, left_term),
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
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.pi("x", bin_pos_type, |builder| {
                builder.id(
                    bi,
                    builder.app2(pos_sub_int, builder.var("x"), builder.var("x")),
                    builder.c0(bin_zero),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("x_", bin_pos_type, |builder| {
                    builder.id(
                        bi,
                        builder.app2(pos_sub_int, builder.var("x_"), builder.var("x_")),
                        builder.c0(bin_zero),
                    )
                });
                let c1 = builder.refl(bi, builder.c0(bin_zero));
                let step = |builder: &Builder<'_>| {
                    builder.lam("a", bin_pos_type, |builder| {
                        let left_term = builder.var("a");
                        let ih_ty = builder.id(
                            bi,
                            builder.app2(pos_sub_int, left_term, left_term),
                            builder.c0(bin_zero),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let branch_fn = builder.lam("_z", bi, |builder| {
                                builder.app1(bin_double, builder.var("_z"))
                            });
                            builder.cong(
                                bi,
                                bi,
                                branch_fn,
                                builder.app2(pos_sub_int, left_term, left_term),
                                builder.c0(bin_zero),
                                builder.var("ih"),
                            )
                        })
                    })
                };
                builder.apps(
                    rec,
                    &[motive, c1, step(builder), step(builder), builder.var("x")],
                )
            })
        },
    )?;

    // 14. pos_sub_succ_self : Π(x : BinPos). Id BinInt (pos_sub_int (pos_succ x) x) (BPos POne)
    let pos_sub_succ_self = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.pi("x", bin_pos_type, |builder| {
                builder.id(
                    bi,
                    builder.app2(
                        pos_sub_int,
                        builder.app1(pos_succ, builder.var("x")),
                        builder.var("x"),
                    ),
                    builder.app1(bin_pos_ctor, builder.c0(pos_one)),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(pos_rec, 0);
            let one = builder.app1(bin_pos_ctor, builder.c0(pos_one));
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("x_", bin_pos_type, |builder| {
                    builder.id(
                        bi,
                        builder.app2(
                            pos_sub_int,
                            builder.app1(pos_succ, builder.var("x_")),
                            builder.var("x_"),
                        ),
                        one,
                    )
                });
                let c1 = builder.refl(bi, one);
                let c0 = builder.lam("a", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let ih_ty = builder.id(
                        bi,
                        builder.app2(pos_sub_int, builder.app1(pos_succ, left_term), left_term),
                        one,
                    );
                    builder.lam("_ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let branch_fn = builder
                            .lam("_z", bi, |builder| builder.app1(bin_odd, builder.var("_z")));
                        builder.cong(
                            bi,
                            bi,
                            branch_fn,
                            builder.app2(pos_sub_int, left_term, left_term),
                            builder.c0(bin_zero),
                            builder.app1(pos_sub_self, left_term),
                        )
                    })
                });
                let cx1 = builder.lam("a", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let ih_ty = builder.id(
                        bi,
                        builder.app2(pos_sub_int, builder.app1(pos_succ, left_term), left_term),
                        one,
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let branch_fn = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_odd_minus1, builder.var("_z"))
                        });
                        builder.cong(
                            bi,
                            bi,
                            branch_fn,
                            builder.app2(pos_sub_int, builder.app1(pos_succ, left_term), left_term),
                            one,
                            builder.var("ih"),
                        )
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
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
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    let e1 = builder.id(
                        bi,
                        builder.app2(pos_sub_int, builder.app2(pos_add, left_term, bv), bv),
                        builder.app1(bin_pos_ctor, left_term),
                    );
                    let e2 = builder.id(
                        bi,
                        builder.app2(pos_sub_int, builder.app2(pos_add_carry, left_term, bv), bv),
                        builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                    );
                    let e3 = builder.id(
                        bi,
                        builder.app2(pos_subm1, builder.app2(pos_add_carry, left_term, bv), bv),
                        builder.app1(bin_pos_ctor, left_term),
                    );
                    builder.sigma("_1", e1, |builder| {
                        builder.sigma("_2", builder.shift(e2, 0, 1), |builder| {
                            builder.shift(e3, 0, 2)
                        })
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(pos_rec, 0);
            let triple_ty = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| {
                let e1 = builder.id(
                    bi,
                    builder.app2(pos_sub_int, builder.app2(pos_add, left_term, bv), bv),
                    builder.app1(bin_pos_ctor, left_term),
                );
                let e2 = builder.id(
                    bi,
                    builder.app2(pos_sub_int, builder.app2(pos_add_carry, left_term, bv), bv),
                    builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                );
                let e3 = builder.id(
                    bi,
                    builder.app2(pos_subm1, builder.app2(pos_add_carry, left_term, bv), bv),
                    builder.app1(bin_pos_ctor, left_term),
                );
                builder.sigma("_1", e1, |builder| {
                    builder.sigma("_2", builder.shift(e2, 0, 1), |builder| {
                        builder.shift(e3, 0, 2)
                    })
                })
            };
            let pack = |builder: &Builder<'_>,
                        left_term: TermHandle,
                        bv: TermHandle,
                        p1: TermHandle,
                        p2: TermHandle,
                        p3: TermHandle| {
                let triple_type = triple_ty(builder, left_term, bv);
                let e2 = builder.id(
                    bi,
                    builder.app2(pos_sub_int, builder.app2(pos_add_carry, left_term, bv), bv),
                    builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                );
                let e3 = builder.id(
                    bi,
                    builder.app2(pos_subm1, builder.app2(pos_add_carry, left_term, bv), bv),
                    builder.app1(bin_pos_ctor, left_term),
                );
                let inner_ty = builder.sigma("_2", e2, |builder| builder.shift(e3, 0, 1));
                builder.ascribe(
                    triple_type,
                    builder.pair(p1, builder.ascribe(inner_ty, builder.pair(p2, p3))),
                )
            };
            let odd_m1_from =
                |builder: &Builder<'_>, lhs: TermHandle, left_term: TermHandle, eq: TermHandle| {
                    let branch_fn = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_odd_minus1, builder.var("_z"))
                    });
                    let s1 = builder.cong(
                        bi,
                        bi,
                        branch_fn,
                        lhs,
                        builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                        eq,
                    );
                    let wrap_pos_fn = builder.lam("_z", bin_pos_type, |builder| {
                        builder.app1(bin_pos_ctor, builder.var("_z"))
                    });
                    let s2 = builder.cong(
                        bin_pos_type,
                        bi,
                        wrap_pos_fn,
                        builder.app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                        builder.app1(pos_x1, left_term),
                        builder.app1(pos_pred_double_succ, left_term),
                    );
                    builder.trans(
                        bi,
                        builder.app1(bin_odd_minus1, lhs),
                        builder.app1(
                            bin_pos_ctor,
                            builder.app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                        ),
                        builder.app1(bin_pos_ctor, builder.app1(pos_x1, left_term)),
                        s1,
                        s2,
                    )
                };

            let motive_a = builder.lam("a_", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    triple_ty(builder, builder.var("a_"), builder.var("b"))
                })
            });

            // Base case a = POne:
            let c1 = builder.lam("b", bin_pos_type, |builder| {
                let mb = builder.lam("b_", bin_pos_type, |builder| {
                    triple_ty(builder, builder.c0(pos_one), builder.var("b_"))
                });
                let one = builder.c0(pos_one);
                pos_case(
                    builder,
                    ops,
                    mb,
                    builder.var("b"),
                    // b = POne: all 3 are Refl!
                    |builder| {
                        pack(
                            builder,
                            one,
                            one,
                            builder.refl(bi, builder.app1(bin_pos_ctor, one)),
                            builder.refl(bi, builder.app1(bin_pos_ctor, builder.app1(pos_x0, one))),
                            builder.refl(bi, builder.app1(bin_pos_ctor, one)),
                        )
                    },
                    // b = PX0 b':
                    //   e1: sub (succ (X0 b')) (X0 b') = BPos 1  (pos_sub_succ_self)
                    //   e2: sub (X0 (succ b')) (X0 b') = double (sub (succ b') b') = double (BPos 1) = BPos (X0 1)
                    //   e3: subm1 (X0 (succ b')) (X0 b') = odd_m1 (sub (succ b') b') = odd_m1 (BPos 1) = BPos 1
                    |builder, b0| {
                        let xb = builder.app1(pos_x0, b0);
                        let p1 = builder.app1(pos_sub_succ_self, xb);
                        let sub_cancel_proof = builder.app1(pos_sub_succ_self, b0);
                        let fd = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_double, builder.var("_z"))
                        });
                        let p2 = builder.cong(
                            bi,
                            bi,
                            fd,
                            builder.app2(pos_sub_int, builder.app1(pos_succ, b0), b0),
                            builder.app1(bin_pos_ctor, one),
                            sub_cancel_proof,
                        );
                        let fm = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_odd_minus1, builder.var("_z"))
                        });
                        let p3 = builder.cong(
                            bi,
                            bi,
                            fm,
                            builder.app2(pos_sub_int, builder.app1(pos_succ, b0), b0),
                            builder.app1(bin_pos_ctor, one),
                            sub_cancel_proof,
                        );
                        pack(builder, one, xb, p1, p2, p3)
                    },
                    // b = PX1 b':
                    //   e1: sub (succ (X1 b')) (X1 b') = BPos 1
                    //   e2: sub (X1 (succ b')) (X1 b') = double (sub (succ b') b') = BPos (X0 1)
                    //   e3: subm1 (X1 (succ b')) (X1 b') = odd_m1 (sub (succ b') b') = BPos 1
                    |builder, b1| {
                        let xb = builder.app1(pos_x1, b1);
                        let p1 = builder.app1(pos_sub_succ_self, xb);
                        let sub_cancel_proof = builder.app1(pos_sub_succ_self, b1);
                        let fd = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_double, builder.var("_z"))
                        });
                        let p2 = builder.cong(
                            bi,
                            bi,
                            fd,
                            builder.app2(pos_sub_int, builder.app1(pos_succ, b1), b1),
                            builder.app1(bin_pos_ctor, one),
                            sub_cancel_proof,
                        );
                        let fm = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_odd_minus1, builder.var("_z"))
                        });
                        let p3 = builder.cong(
                            bi,
                            bi,
                            fm,
                            builder.app2(pos_sub_int, builder.app1(pos_succ, b1), b1),
                            builder.app1(bin_pos_ctor, one),
                            sub_cancel_proof,
                        );
                        pack(builder, one, xb, p1, p2, p3)
                    },
                )
            });

            // Step a = PX0 a'
            let c0 = builder.lam("a'", bin_pos_type, |builder| {
                let ih_ty = builder.pi("b", bin_pos_type, |builder| {
                    triple_ty(builder, builder.var("a'"), builder.var("b"))
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("b", bin_pos_type, |builder| {
                        let xa = builder.app1(pos_x0, builder.var("a'"));
                        let mb = builder.lam("b_", bin_pos_type, |builder| {
                            triple_ty(builder, builder.shift(xa, 0, 1), builder.var("b_"))
                        });
                        pos_case(
                            builder,
                            ops,
                            mb,
                            builder.var("b"),
                            // b = POne
                            |builder| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x0, left_term);
                                let p1 = builder.refl(bi, builder.app1(bin_pos_ctor, xa));
                                let wrap_pos_fn = builder.lam("_z", bin_pos_type, |builder| {
                                    builder.app1(bin_pos_ctor, builder.var("_z"))
                                });
                                let p2 = builder.cong(
                                    bin_pos_type,
                                    bi,
                                    wrap_pos_fn,
                                    builder
                                        .app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                                    builder.app1(pos_x1, left_term),
                                    builder.app1(pos_pred_double_succ, left_term),
                                );
                                let fd = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_double, builder.var("_z"))
                                });
                                let p3 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    builder.app1(pos_pred_int, builder.app1(pos_succ, left_term)),
                                    builder.app1(bin_pos_ctor, left_term),
                                    builder.app1(pos_pred_int_succ, left_term),
                                );
                                pack(builder, xa, builder.c0(pos_one), p1, p2, p3)
                            },
                            // b = PX0 b'
                            |builder, b0| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x0, left_term);
                                let xb = builder.app1(pos_x0, b0);
                                let ih_b = builder.apps(builder.var("ih"), &[b0]);
                                let e1 = builder.fst(ih_b);
                                let lhs1 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add, left_term, b0),
                                    b0,
                                );
                                let fd = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_double, builder.var("_z"))
                                });
                                let fo = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_odd, builder.var("_z"))
                                });
                                let p1 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs1,
                                    builder.app1(bin_pos_ctor, left_term),
                                    e1,
                                );
                                let p2 = builder.cong(
                                    bi,
                                    bi,
                                    fo,
                                    lhs1,
                                    builder.app1(bin_pos_ctor, left_term),
                                    e1,
                                );
                                pack(builder, xa, xb, p1, p2, p1)
                            },
                            // b = PX1 b'
                            |builder, b1| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x0, left_term);
                                let xb = builder.app1(pos_x1, b1);
                                let ih_b = builder.apps(builder.var("ih"), &[b1]);
                                let e1 = builder.fst(ih_b);
                                let e2 = builder.fst(builder.snd(ih_b));
                                let e3 = builder.snd(builder.snd(ih_b));
                                let lhs1 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add, left_term, b1),
                                    b1,
                                );
                                let lhs2 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add_carry, left_term, b1),
                                    b1,
                                );
                                let lhs3 = builder.app2(
                                    pos_subm1,
                                    builder.app2(pos_add_carry, left_term, b1),
                                    b1,
                                );
                                let fd = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_double, builder.var("_z"))
                                });
                                let p1 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs1,
                                    builder.app1(bin_pos_ctor, left_term),
                                    e1,
                                );
                                let p2 = odd_m1_from(builder, lhs2, left_term, e2);
                                let p3 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs3,
                                    builder.app1(bin_pos_ctor, left_term),
                                    e3,
                                );
                                pack(builder, xa, xb, p1, p2, p3)
                            },
                        )
                    })
                })
            });

            // Step a = PX1 a'
            let cx1 = builder.lam("a'", bin_pos_type, |builder| {
                let ih_ty = builder.pi("b", bin_pos_type, |builder| {
                    triple_ty(builder, builder.var("a'"), builder.var("b"))
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("b", bin_pos_type, |builder| {
                        let xa = builder.app1(pos_x1, builder.var("a'"));
                        let mb = builder.lam("b_", bin_pos_type, |builder| {
                            triple_ty(builder, builder.shift(xa, 0, 1), builder.var("b_"))
                        });
                        pos_case(
                            builder,
                            ops,
                            mb,
                            builder.var("b"),
                            // b = POne
                            |builder| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x1, left_term);
                                let wrap_pos_fn = builder.lam("_z", bin_pos_type, |builder| {
                                    builder.app1(bin_pos_ctor, builder.var("_z"))
                                });
                                let p1 = builder.cong(
                                    bin_pos_type,
                                    bi,
                                    wrap_pos_fn,
                                    builder
                                        .app1(pos_pred_double, builder.app1(pos_succ, left_term)),
                                    xa,
                                    builder.app1(pos_pred_double_succ, left_term),
                                );
                                let p2 = builder.refl(
                                    bi,
                                    builder.app1(
                                        bin_pos_ctor,
                                        builder.app1(pos_x0, builder.app1(pos_succ, left_term)),
                                    ),
                                );
                                pack(builder, xa, builder.c0(pos_one), p1, p2, p1)
                            },
                            // b = PX0 b'
                            |builder, b0| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x1, left_term);
                                let xb = builder.app1(pos_x0, b0);
                                let ih_b = builder.apps(builder.var("ih"), &[b0]);
                                let e1 = builder.fst(ih_b);
                                let e2 = builder.fst(builder.snd(ih_b));
                                let lhs1 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add, left_term, b0),
                                    b0,
                                );
                                let lhs2 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add_carry, left_term, b0),
                                    b0,
                                );
                                let fd = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_double, builder.var("_z"))
                                });
                                let fo = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_odd, builder.var("_z"))
                                });
                                let p1 = builder.cong(
                                    bi,
                                    bi,
                                    fo,
                                    lhs1,
                                    builder.app1(bin_pos_ctor, left_term),
                                    e1,
                                );
                                let p2 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                                    e2,
                                );
                                let p3 = odd_m1_from(builder, lhs2, left_term, e2);
                                pack(builder, xa, xb, p1, p2, p3)
                            },
                            // b = PX1 b'
                            |builder, b1| {
                                let left_term = builder.var("a'");
                                let xa = builder.app1(pos_x1, left_term);
                                let xb = builder.app1(pos_x1, b1);
                                let ih_b = builder.apps(builder.var("ih"), &[b1]);
                                let e2 = builder.fst(builder.snd(ih_b));
                                let lhs2 = builder.app2(
                                    pos_sub_int,
                                    builder.app2(pos_add_carry, left_term, b1),
                                    b1,
                                );
                                let fd = builder.lam("_z", bi, |builder| {
                                    builder.app1(bin_double, builder.var("_z"))
                                });
                                let p1 = odd_m1_from(builder, lhs2, left_term, e2);
                                let p2 = builder.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    builder.app1(bin_pos_ctor, builder.app1(pos_succ, left_term)),
                                    e2,
                                );
                                pack(builder, xa, xb, p1, p2, p1)
                            },
                        )
                    })
                })
            });

            builder.lam("a", bin_pos_type, |builder| {
                builder.apps(rec, &[motive_a, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // 16. pos_sub_add_cancel : Π(a b : BinPos). Id BinPos (pos_sub_pos (pos_add a b) b) a
    let pos_sub_add_cancel = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.id(
                        bin_pos_type,
                        builder.app2(pos_sub_pos, builder.app2(pos_add, left_term, bv), bv),
                        left_term,
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let bi_rec = builder.c_level(bin_int_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    let e1 = builder.fst(builder.app2(pos_sub_add_triple, left_term, bv));
                    let branch_fn = builder.lam("_z", bi, |builder| {
                        let motive = builder.lam("_", bi, |_| bin_pos_type);
                        builder.apps(
                            bi_rec,
                            &[
                                motive,
                                builder.c0(pos_one),
                                builder.lam("d", bin_pos_type, |builder| builder.var("d")),
                                builder.lam("_", bin_pos_type, |builder| builder.c0(pos_one)),
                                builder.var("_z"),
                            ],
                        )
                    });
                    builder.cong(
                        bi,
                        bin_pos_type,
                        branch_fn,
                        builder.app2(pos_sub_int, builder.app2(pos_add, left_term, bv), bv),
                        builder.app1(bin_pos_ctor, left_term),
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
