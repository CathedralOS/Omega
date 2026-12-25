// Emits the unary-`Int` to `BinInt` conversion bridge (`pos_to_int`, `bin_to_int`,
// `int_to_bin`), binary-numeral step lemmas, and the `int_to_bin (bin_to_int z) = z` roundtrip.

use super::*;

/// Emit checked conversions `pos_to_int`, `bin_to_int`, `int_to_bin` and binary-numeral
/// step lemmas (`zero`, `one`, `double`, `odd`, `neg`, `int_to_bin_bin_to_int`) using only
/// [`IntegerCore`] and [`BinaryArithOps`] (zero assumptions).
pub(in crate::arithmetic) fn emit_binary_int_bridge(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    ops: BinaryOps,
    arith: BinaryArithOps,
) -> Option<BinaryIntBridge> {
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
        bin_neg,
        ..
    } = ops;
    let BinaryArithOps {
        pos_succ,
        pos_pred_double,
        pos_pred_double_succ,
        pos_pred_int,
        bin_double,
        bin_odd,
        bin_succ,
        bin_pred,
        ..
    } = arith;

    // 1. pos_to_int : BinPos -> Int
    let pos_to_int = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_pos), builder.c0(core.int)),
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let int_type = builder.c0(core.int);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("x", bin_pos_type, |builder| {
                let motive = builder.lam("_", bin_pos_type, |_| int_type);
                let c1 = builder.c0(core.int_one);
                let c0 = builder.lam("_a", bin_pos_type, |builder| {
                    builder.lam("ih", int_type, |builder| {
                        builder.app1(core.int_double, builder.var("ih"))
                    })
                });
                let cx1 = builder.lam("_a", bin_pos_type, |builder| {
                    builder.lam("ih", int_type, |builder| {
                        builder.app1(core.int_odd, builder.var("ih"))
                    })
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("x")])
            })
        },
    )?;

    // 2. bin_to_int : BinInt -> Int
    let bin_to_int = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(core.int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let int_type = builder.c0(core.int);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| int_type);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.c0(core.int_zero),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(pos_to_int, builder.var("a"))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.app1(core.int_neg, builder.app1(pos_to_int, builder.var("a")))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 3. nat_to_bin : Nat -> BinInt
    let nat_to_bin = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.nat), builder.c0(bin_int)),
        |builder| {
            let nat_type = builder.c0(core.nat);
            let bi = builder.c0(bin_int);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("k", nat_type, |builder| {
                let motive = builder.lam("_", nat_type, |_| bi);
                let succ_case = builder.lam("_m", nat_type, |builder| {
                    builder.lam("ih", bi, |builder| {
                        builder.app1(bin_succ, builder.var("ih"))
                    })
                });
                builder.apps(
                    nrec,
                    &[motive, builder.c0(bin_zero), succ_case, builder.var("k")],
                )
            })
        },
    )?;

    // 4. int_to_bin : Int -> BinInt
    let int_to_bin = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.int), builder.c0(bin_int)),
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                let motive = builder.lam("_", int_type, |_| bi);
                let nn = builder.lam("k", nat_type, |builder| {
                    builder.app1(nat_to_bin, builder.var("k"))
                });
                let ns = builder.lam("k", nat_type, |builder| {
                    builder.app1(
                        bin_pred,
                        builder.app1(bin_neg, builder.app1(nat_to_bin, builder.var("k"))),
                    )
                });
                builder.apps(irec, &[motive, nn, ns, builder.var("x")])
            })
        },
    )?;

    // Helper lemmas on BinPos / BinInt for the binary-step equations:
    // 5a. bin_neg_neg : Π(z : BinInt). Id BinInt (bin_neg (bin_neg z)) z
    let bin_neg_neg = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                builder.id(
                    bi,
                    builder.app1(bin_neg, builder.app1(bin_neg, builder.var("z"))),
                    builder.var("z"),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    builder.id(
                        bi,
                        builder.app1(bin_neg, builder.app1(bin_neg, builder.var("z_"))),
                        builder.var("z_"),
                    )
                });
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.refl(bi, builder.c0(bin_zero)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(bi, builder.app1(bin_pos_ctor, builder.var("a")))
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(bi, builder.app1(bin_neg_ctor, builder.var("a")))
                        }),
                        builder.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5b. bin_neg_succ : Π(z : BinInt). Id BinInt (bin_neg (bin_succ z)) (bin_pred (bin_neg z))
    let bin_neg_succ = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(bin_neg, builder.app1(bin_succ, bin_int_term)),
                    builder.app1(bin_pred, builder.app1(bin_neg, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(bin_neg, builder.app1(bin_succ, bin_int_term)),
                        builder.app1(bin_pred, builder.app1(bin_neg, bin_int_term)),
                    )
                });
                let cz = builder.refl(bi, builder.app1(bin_neg_ctor, builder.c0(pos_one)));
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.refl(
                        bi,
                        builder.app1(bin_neg_ctor, builder.app1(pos_succ, builder.var("a"))),
                    )
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    builder.app1(bin_neg_neg, builder.app1(pos_pred_int, builder.var("a")))
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    // 5c. bin_neg_pred : Π(z : BinInt). Id BinInt (bin_neg (bin_pred z)) (bin_succ (bin_neg z))
    let bin_neg_pred = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(bin_neg, builder.app1(bin_pred, bin_int_term)),
                    builder.app1(bin_succ, builder.app1(bin_neg, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(bin_neg, builder.app1(bin_pred, bin_int_term)),
                        builder.app1(bin_succ, builder.app1(bin_neg, bin_int_term)),
                    )
                });
                let cz = builder.refl(bi, builder.app1(bin_pos_ctor, builder.c0(pos_one)));
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.refl(
                        bi,
                        builder.app1(bin_neg, builder.app1(pos_pred_int, builder.var("a"))),
                    )
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    builder.refl(
                        bi,
                        builder.app1(bin_pos_ctor, builder.app1(pos_succ, builder.var("a"))),
                    )
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    // 5d. bin_succ_succ_double : Π(z : BinInt). Id BinInt (bin_succ (bin_succ (bin_double z))) (bin_double (bin_succ z))
    let bin_succ_succ_double = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(
                        bin_succ,
                        builder.app1(bin_succ, builder.app1(bin_double, bin_int_term)),
                    ),
                    builder.app1(bin_double, builder.app1(bin_succ, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(
                            bin_succ,
                            builder.app1(bin_succ, builder.app1(bin_double, bin_int_term)),
                        ),
                        builder.app1(bin_double, builder.app1(bin_succ, bin_int_term)),
                    )
                });
                let cz = builder.refl(
                    bi,
                    builder.app1(bin_pos_ctor, builder.app1(pos_x0, builder.c0(pos_one))),
                );
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.refl(
                        bi,
                        builder.app1(
                            bin_pos_ctor,
                            builder.app1(pos_x0, builder.app1(pos_succ, builder.var("a"))),
                        ),
                    )
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    let ma = builder.lam("a_", bin_pos_type, |builder| {
                        let bin_int_term = builder.app1(bin_neg_ctor, builder.var("a_"));
                        builder.id(
                            bi,
                            builder.app1(
                                bin_succ,
                                builder.app1(bin_succ, builder.app1(bin_double, bin_int_term)),
                            ),
                            builder.app1(bin_double, builder.app1(bin_succ, bin_int_term)),
                        )
                    });
                    pos_case(
                        builder,
                        ops,
                        ma,
                        builder.var("a"),
                        |builder| builder.refl(bi, builder.c0(bin_zero)),
                        |builder, value_term| {
                            // a = X0 x:
                            //   double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            //   succ^2 (BNeg (X0 (X0 x))) = BNeg (X0 (pred_double x))  (Refl!)
                            //   double (succ (BNeg (X0 x))) = double (BNeg (pred_double x)) = BNeg (X0 (pred_double x))
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app1(pos_x0, builder.app1(pos_pred_double, value_term)),
                                ),
                            )
                        },
                        |builder, value_term| {
                            // a = X1 x:
                            //   double (BNeg (X1 x)) = BNeg (X0 (X1 x))
                            //   succ (BNeg (X0 (X1 x))) = BNeg (X1 (X0 x))
                            //   succ (BNeg (X1 (X0 x))) = BNeg (X0 (X0 x))
                            //   double (succ (BNeg (X1 x))) = double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app1(pos_x0, builder.app1(pos_x0, value_term)),
                                ),
                            )
                        },
                    )
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    // 5e. nat_to_bin_double : Π(k : Nat). Id BinInt (nat_to_bin (nat_double k)) (bin_double (nat_to_bin k))
    let nat_to_bin_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let bi = builder.c0(bin_int);
            builder.pi("k", nat_type, |builder| {
                let index_term = builder.var("k");
                builder.id(
                    bi,
                    builder.app1(nat_to_bin, builder.app1(core.nat_double, index_term)),
                    builder.app1(bin_double, builder.app1(nat_to_bin, index_term)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let bi = builder.c0(bin_int);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("k", nat_type, |builder| {
                let motive = builder.lam("k_", nat_type, |builder| {
                    let index_term = builder.var("k_");
                    builder.id(
                        bi,
                        builder.app1(nat_to_bin, builder.app1(core.nat_double, index_term)),
                        builder.app1(bin_double, builder.app1(nat_to_bin, index_term)),
                    )
                });
                let cz = builder.refl(bi, builder.c0(bin_zero));
                let cs = builder.lam("j", nat_type, |builder| {
                    let inner_index = builder.var("j");
                    let ih_ty = builder.id(
                        bi,
                        builder.app1(nat_to_bin, builder.app1(core.nat_double, inner_index)),
                        builder.app1(bin_double, builder.app1(nat_to_bin, inner_index)),
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let inner_index = builder.var("j");
                        let ntj = builder.app1(nat_to_bin, inner_index);
                        let lhs =
                            builder.app1(nat_to_bin, builder.app1(core.nat_double, inner_index));
                        let mid = builder.app1(bin_double, ntj);
                        let branch_fn = builder.lam("_z", bi, |builder| {
                            builder.app1(bin_succ, builder.app1(bin_succ, builder.var("_z")))
                        });
                        let s1 = builder.cong(bi, bi, branch_fn, lhs, mid, builder.var("ih"));
                        let s2 = builder.app1(bin_succ_succ_double, ntj);
                        builder.trans(
                            bi,
                            builder.app1(bin_succ, builder.app1(bin_succ, lhs)),
                            builder.app1(bin_succ, builder.app1(bin_succ, mid)),
                            builder.app1(bin_double, builder.app1(bin_succ, ntj)),
                            s1,
                            s2,
                        )
                    })
                });
                builder.apps(nrec, &[motive, cz, cs, builder.var("k")])
            })
        },
    )?;

    // 5f. bin_neg_double : Π(z : BinInt). Id BinInt (bin_neg (bin_double z)) (bin_double (bin_neg z))
    let bin_neg_double = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(bin_neg, builder.app1(bin_double, bin_int_term)),
                    builder.app1(bin_double, builder.app1(bin_neg, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(bin_neg, builder.app1(bin_double, bin_int_term)),
                        builder.app1(bin_double, builder.app1(bin_neg, bin_int_term)),
                    )
                });
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.refl(bi, builder.c0(bin_zero)),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(
                                bi,
                                builder.app1(bin_neg_ctor, builder.app1(pos_x0, builder.var("a"))),
                            )
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(
                                bi,
                                builder.app1(bin_pos_ctor, builder.app1(pos_x0, builder.var("a"))),
                            )
                        }),
                        builder.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5g. bin_pred_pred_double : Π(z : BinInt). Id BinInt (bin_pred (bin_pred (bin_double z))) (bin_double (bin_pred z))
    let bin_pred_pred_double = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(
                        bin_pred,
                        builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                    ),
                    builder.app1(bin_double, builder.app1(bin_pred, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(
                            bin_pred,
                            builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                        ),
                        builder.app1(bin_double, builder.app1(bin_pred, bin_int_term)),
                    )
                });
                let cz = builder.refl(
                    bi,
                    builder.app1(bin_neg_ctor, builder.app1(pos_x0, builder.c0(pos_one))),
                );
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    builder.refl(
                        bi,
                        builder.app1(
                            bin_neg_ctor,
                            builder.app1(pos_x0, builder.app1(pos_succ, builder.var("a"))),
                        ),
                    )
                });
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    let ma = builder.lam("a_", bin_pos_type, |builder| {
                        let bin_int_term = builder.app1(bin_pos_ctor, builder.var("a_"));
                        builder.id(
                            bi,
                            builder.app1(
                                bin_pred,
                                builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                            ),
                            builder.app1(bin_double, builder.app1(bin_pred, bin_int_term)),
                        )
                    });
                    pos_case(
                        builder,
                        ops,
                        ma,
                        builder.var("a"),
                        |builder| builder.refl(bi, builder.c0(bin_zero)),
                        |builder, value_term| {
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_x0, builder.app1(pos_pred_double, value_term)),
                                ),
                            )
                        },
                        |builder, value_term| {
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_x0, builder.app1(pos_x0, value_term)),
                                ),
                            )
                        },
                    )
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    // 5h. bin_succ_double_eq_odd : Π(z : BinInt). Id BinInt (bin_succ (bin_double z)) (bin_odd z)
    let bin_succ_double_eq_odd = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(bin_succ, builder.app1(bin_double, bin_int_term)),
                    builder.app1(bin_odd, bin_int_term),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(bin_succ, builder.app1(bin_double, bin_int_term)),
                        builder.app1(bin_odd, bin_int_term),
                    )
                });
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.refl(bi, builder.app1(bin_pos_ctor, builder.c0(pos_one))),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(
                                bi,
                                builder.app1(bin_pos_ctor, builder.app1(pos_x1, builder.var("a"))),
                            )
                        }),
                        builder.lam("a", bin_pos_type, |builder| {
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_neg_ctor,
                                    builder.app1(pos_pred_double, builder.var("a")),
                                ),
                            )
                        }),
                        builder.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5i. bin_pred_double_eq_odd_pred : Π(z : BinInt). Id BinInt (bin_pred (bin_double z)) (bin_odd (bin_pred z))
    let bin_pred_double_eq_odd_pred = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                    builder.app1(bin_odd, builder.app1(bin_pred, bin_int_term)),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                        builder.app1(bin_odd, builder.app1(bin_pred, bin_int_term)),
                    )
                });
                let cz = builder.refl(bi, builder.app1(bin_neg_ctor, builder.c0(pos_one)));
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    let ma = builder.lam("a_", bin_pos_type, |builder| {
                        let bin_int_term = builder.app1(bin_pos_ctor, builder.var("a_"));
                        builder.id(
                            bi,
                            builder.app1(bin_pred, builder.app1(bin_double, bin_int_term)),
                            builder.app1(bin_odd, builder.app1(bin_pred, bin_int_term)),
                        )
                    });
                    pos_case(
                        builder,
                        ops,
                        ma,
                        builder.var("a"),
                        |builder| builder.refl(bi, builder.app1(bin_pos_ctor, builder.c0(pos_one))),
                        |builder, value_term| {
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_x1, builder.app1(pos_pred_double, value_term)),
                                ),
                            )
                        },
                        |builder, value_term| {
                            builder.refl(
                                bi,
                                builder.app1(
                                    bin_pos_ctor,
                                    builder.app1(pos_x1, builder.app1(pos_x0, value_term)),
                                ),
                            )
                        },
                    )
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    // Congruence under BNeg needs the arithmetic lemma in reverse.
                    let left_term = builder.var("a");
                    let odd = builder.app1(pos_x1, left_term);
                    let predecessor =
                        builder.app1(pos_pred_double, builder.app1(pos_succ, left_term));
                    let eq_p = builder.sym(
                        bin_pos_type,
                        predecessor,
                        odd,
                        builder.app1(pos_pred_double_succ, left_term),
                    );
                    let branch_fn = builder.lam("_z", bin_pos_type, |builder| {
                        builder.app1(bin_neg_ctor, builder.var("_z"))
                    });
                    builder.cong(bin_pos_type, bi, branch_fn, odd, predecessor, eq_p)
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    // 6. int_to_bin_zero & int_to_bin_one
    let int_to_bin_zero = push_def(
        arena,
        declarations,
        |builder| {
            builder.id(
                builder.c0(bin_int),
                builder.app1(int_to_bin, builder.c0(core.int_zero)),
                builder.c0(bin_zero),
            )
        },
        |builder| builder.refl(builder.c0(bin_int), builder.c0(bin_zero)),
    )?;
    let int_to_bin_one = push_def(
        arena,
        declarations,
        |builder| {
            builder.id(
                builder.c0(bin_int),
                builder.app1(int_to_bin, builder.c0(core.int_one)),
                builder.app1(bin_pos_ctor, builder.c0(pos_one)),
            )
        },
        |builder| {
            builder.refl(
                builder.c0(bin_int),
                builder.app1(bin_pos_ctor, builder.c0(pos_one)),
            )
        },
    )?;

    // 7. int_to_bin_double : Π(x : Int). Id BinInt (int_to_bin (int_double x)) (bin_double (int_to_bin x))
    let int_to_bin_double = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    bi,
                    builder.app1(int_to_bin, builder.app1(core.int_double, value_term)),
                    builder.app1(bin_double, builder.app1(int_to_bin, value_term)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                let motive = builder.lam("x_", int_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        bi,
                        builder.app1(int_to_bin, builder.app1(core.int_double, value_term)),
                        builder.app1(bin_double, builder.app1(int_to_bin, value_term)),
                    )
                });
                let nn = builder.lam("k", nat_type, |builder| {
                    builder.app1(nat_to_bin_double, builder.var("k"))
                });
                // NegSucc k:
                //   lhs: bin_pred (bin_neg (bin_succ (nat_to_bin (nat_double k))))
                //   step 1 (bin_neg_succ): bin_pred (bin_pred (bin_neg (nat_to_bin (nat_double k))))
                //   step 2 (nat_to_bin_double): bin_pred (bin_pred (bin_neg (bin_double (nat_to_bin k))))
                //   step 3 (bin_neg_double): bin_pred (bin_pred (bin_double (bin_neg (nat_to_bin k))))
                //   step 4 (bin_pred_pred_double): bin_double (bin_pred (bin_neg (nat_to_bin k))) = rhs!
                let ns = builder.lam("k", nat_type, |builder| {
                    let index_term = builder.var("k");
                    let ntk = builder.app1(nat_to_bin, index_term);
                    let ntdk = builder.app1(nat_to_bin, builder.app1(core.nat_double, index_term));
                    let t0 = builder.app1(
                        bin_pred,
                        builder.app1(bin_neg, builder.app1(bin_succ, ntdk)),
                    );
                    let t1 = builder.app1(
                        bin_pred,
                        builder.app1(bin_pred, builder.app1(bin_neg, ntdk)),
                    );
                    let t2 = builder.app1(
                        bin_pred,
                        builder.app1(
                            bin_pred,
                            builder.app1(bin_neg, builder.app1(bin_double, ntk)),
                        ),
                    );
                    let t3 = builder.app1(
                        bin_pred,
                        builder.app1(
                            bin_pred,
                            builder.app1(bin_double, builder.app1(bin_neg, ntk)),
                        ),
                    );
                    let t4 = builder.app1(
                        bin_double,
                        builder.app1(bin_pred, builder.app1(bin_neg, ntk)),
                    );
                    let fp = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_pred, builder.var("_z"))
                    });
                    let fppn = builder.lam("_z", bi, |builder| {
                        builder.app1(
                            bin_pred,
                            builder.app1(bin_pred, builder.app1(bin_neg, builder.var("_z"))),
                        )
                    });
                    let fpp = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_pred, builder.app1(bin_pred, builder.var("_z")))
                    });
                    let s1 = builder.cong(
                        bi,
                        bi,
                        fp,
                        builder.app1(bin_neg, builder.app1(bin_succ, ntdk)),
                        builder.app1(bin_pred, builder.app1(bin_neg, ntdk)),
                        builder.app1(bin_neg_succ, ntdk),
                    );
                    let s2 = builder.cong(
                        bi,
                        bi,
                        fppn,
                        ntdk,
                        builder.app1(bin_double, ntk),
                        builder.app1(nat_to_bin_double, index_term),
                    );
                    let s3 = builder.cong(
                        bi,
                        bi,
                        fpp,
                        builder.app1(bin_neg, builder.app1(bin_double, ntk)),
                        builder.app1(bin_double, builder.app1(bin_neg, ntk)),
                        builder.app1(bin_neg_double, ntk),
                    );
                    let s4 = builder.app1(bin_pred_pred_double, builder.app1(bin_neg, ntk));
                    builder.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3), (t4, s4)])
                });
                builder.apps(irec, &[motive, nn, ns, builder.var("x")])
            })
        },
    )?;

    // 8. int_to_bin_odd : Π(x : Int). Id BinInt (int_to_bin (int_odd x)) (bin_odd (int_to_bin x))
    let int_to_bin_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    bi,
                    builder.app1(int_to_bin, builder.app1(core.int_odd, value_term)),
                    builder.app1(bin_odd, builder.app1(int_to_bin, value_term)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                let motive = builder.lam("x_", int_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        bi,
                        builder.app1(int_to_bin, builder.app1(core.int_odd, value_term)),
                        builder.app1(bin_odd, builder.app1(int_to_bin, value_term)),
                    )
                });
                // NonNeg k: bin_succ (nat_to_bin (nat_double k)) = bin_succ (bin_double (nat_to_bin k)) = bin_odd (nat_to_bin k)
                let nn = builder.lam("k", nat_type, |builder| {
                    let index_term = builder.var("k");
                    let ntk = builder.app1(nat_to_bin, index_term);
                    let ntdk = builder.app1(nat_to_bin, builder.app1(core.nat_double, index_term));
                    let fs = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_succ, builder.var("_z"))
                    });
                    let s1 = builder.cong(
                        bi,
                        bi,
                        fs,
                        ntdk,
                        builder.app1(bin_double, ntk),
                        builder.app1(nat_to_bin_double, index_term),
                    );
                    let s2 = builder.app1(bin_succ_double_eq_odd, ntk);
                    builder.trans(
                        bi,
                        builder.app1(bin_succ, ntdk),
                        builder.app1(bin_succ, builder.app1(bin_double, ntk)),
                        builder.app1(bin_odd, ntk),
                        s1,
                        s2,
                    )
                });
                // NegSucc k: bin_pred (bin_neg (nat_to_bin (nat_double k)))
                //   = bin_pred (bin_neg (bin_double (nat_to_bin k)))
                //   = bin_pred (bin_double (bin_neg (nat_to_bin k)))
                //   = bin_odd (bin_pred (bin_neg (nat_to_bin k)))!
                let ns = builder.lam("k", nat_type, |builder| {
                    let index_term = builder.var("k");
                    let ntk = builder.app1(nat_to_bin, index_term);
                    let ntdk = builder.app1(nat_to_bin, builder.app1(core.nat_double, index_term));
                    let t0 = builder.app1(bin_pred, builder.app1(bin_neg, ntdk));
                    let t1 = builder.app1(
                        bin_pred,
                        builder.app1(bin_neg, builder.app1(bin_double, ntk)),
                    );
                    let t2 = builder.app1(
                        bin_pred,
                        builder.app1(bin_double, builder.app1(bin_neg, ntk)),
                    );
                    let t3 =
                        builder.app1(bin_odd, builder.app1(bin_pred, builder.app1(bin_neg, ntk)));
                    let fpn = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_pred, builder.app1(bin_neg, builder.var("_z")))
                    });
                    let fp = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_pred, builder.var("_z"))
                    });
                    let s1 = builder.cong(
                        bi,
                        bi,
                        fpn,
                        ntdk,
                        builder.app1(bin_double, ntk),
                        builder.app1(nat_to_bin_double, index_term),
                    );
                    let s2 = builder.cong(
                        bi,
                        bi,
                        fp,
                        builder.app1(bin_neg, builder.app1(bin_double, ntk)),
                        builder.app1(bin_double, builder.app1(bin_neg, ntk)),
                        builder.app1(bin_neg_double, ntk),
                    );
                    let s3 = builder.app1(bin_pred_double_eq_odd_pred, builder.app1(bin_neg, ntk));
                    builder.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3)])
                });
                builder.apps(irec, &[motive, nn, ns, builder.var("x")])
            })
        },
    )?;

    // 9. int_to_bin_neg : Π(x : Int). Id BinInt (int_to_bin (int_neg x)) (bin_neg (int_to_bin x))
    let int_to_bin_neg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    bi,
                    builder.app1(int_to_bin, builder.app1(core.int_neg, value_term)),
                    builder.app1(bin_neg, builder.app1(int_to_bin, value_term)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let bi = builder.c0(bin_int);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("x", int_type, |builder| {
                let motive = builder.lam("x_", int_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        bi,
                        builder.app1(int_to_bin, builder.app1(core.int_neg, value_term)),
                        builder.app1(bin_neg, builder.app1(int_to_bin, value_term)),
                    )
                });
                let nn = builder.lam("k", nat_type, |builder| {
                    let mn = builder.lam("k_", nat_type, |builder| {
                        let value_term = builder.app1(core.int_nonneg, builder.var("k_"));
                        builder.id(
                            bi,
                            builder.app1(int_to_bin, builder.app1(core.int_neg, value_term)),
                            builder.app1(bin_neg, builder.app1(int_to_bin, value_term)),
                        )
                    });
                    let zero_proof = builder.refl(bi, builder.c0(bin_zero));
                    let succ_case = builder.lam("j", nat_type, |builder| {
                        let value_term = builder.app1(core.int_nonneg, builder.var("j"));
                        let ih_ty = builder.id(
                            bi,
                            builder.app1(int_to_bin, builder.app1(core.int_neg, value_term)),
                            builder.app1(bin_neg, builder.app1(int_to_bin, value_term)),
                        );
                        builder.lam("_ih", ih_ty, |builder| {
                            let ntj = builder.app1(nat_to_bin, builder.var("j"));
                            builder.sym(
                                bi,
                                builder.app1(bin_neg, builder.app1(bin_succ, ntj)),
                                builder.app1(bin_pred, builder.app1(bin_neg, ntj)),
                                builder.app1(bin_neg_succ, ntj),
                            )
                        })
                    });
                    builder.apps(nrec, &[mn, zero_proof, succ_case, builder.var("k")])
                });
                let ns = builder.lam("k", nat_type, |builder| {
                    // lhs: bin_succ (nat_to_bin k)
                    // rhs: bin_neg (bin_pred (bin_neg (nat_to_bin k)))
                    //   = bin_succ (bin_neg (bin_neg (nat_to_bin k)))  [bin_neg_pred]
                    //   = bin_succ (nat_to_bin k)                      [bin_neg_neg]
                    let ntk = builder.app1(nat_to_bin, builder.var("k"));
                    let t0 =
                        builder.app1(bin_neg, builder.app1(bin_pred, builder.app1(bin_neg, ntk)));
                    let t1 =
                        builder.app1(bin_succ, builder.app1(bin_neg, builder.app1(bin_neg, ntk)));
                    let t2 = builder.app1(bin_succ, ntk);
                    let s1 = builder.app1(bin_neg_pred, builder.app1(bin_neg, ntk));
                    let fs = builder.lam("_z", bi, |builder| {
                        builder.app1(bin_succ, builder.var("_z"))
                    });
                    let s2 = builder.cong(
                        bi,
                        bi,
                        fs,
                        builder.app1(bin_neg, builder.app1(bin_neg, ntk)),
                        ntk,
                        builder.app1(bin_neg_neg, ntk),
                    );
                    let rhs_eq_lhs = builder.trans(bi, t0, t1, t2, s1, s2);
                    builder.sym(bi, t0, t2, rhs_eq_lhs)
                });
                builder.apps(irec, &[motive, nn, ns, builder.var("x")])
            })
        },
    )?;

    // 10. int_to_bin_pos_to_int & int_to_bin_bin_to_int
    let int_to_bin_pos_to_int = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            builder.pi("a", bin_pos_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    bi,
                    builder.app1(int_to_bin, builder.app1(pos_to_int, left_term)),
                    builder.app1(bin_pos_ctor, left_term),
                )
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let bi = builder.c0(bin_int);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("a_", bin_pos_type, |builder| {
                    let left_term = builder.var("a_");
                    builder.id(
                        bi,
                        builder.app1(int_to_bin, builder.app1(pos_to_int, left_term)),
                        builder.app1(bin_pos_ctor, left_term),
                    )
                });
                let c1 = builder.refl(bi, builder.app1(bin_pos_ctor, builder.c0(pos_one)));
                let step = |builder: &Builder<'_>, odd: bool| {
                    let int_op = if odd { core.int_odd } else { core.int_double };
                    let bin_op = if odd { bin_odd } else { bin_double };
                    let step_lem = if odd {
                        int_to_bin_odd
                    } else {
                        int_to_bin_double
                    };
                    let ctor = if odd { pos_x1 } else { pos_x0 };
                    builder.lam("x", bin_pos_type, |builder| {
                        let value_term = builder.var("x");
                        let ih_ty = builder.id(
                            bi,
                            builder.app1(int_to_bin, builder.app1(pos_to_int, value_term)),
                            builder.app1(bin_pos_ctor, value_term),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let value_term = builder.var("x");
                            let px = builder.app1(pos_to_int, value_term);
                            let t0 = builder.app1(int_to_bin, builder.app1(int_op, px));
                            let t1 = builder.app1(bin_op, builder.app1(int_to_bin, px));
                            let t2 = builder.app1(bin_pos_ctor, builder.app1(ctor, value_term));
                            let s1 = builder.app1(step_lem, px);
                            let branch_fn = builder
                                .lam("_z", bi, |builder| builder.app1(bin_op, builder.var("_z")));
                            let s2 = builder.cong(
                                bi,
                                bi,
                                branch_fn,
                                builder.app1(int_to_bin, px),
                                builder.app1(bin_pos_ctor, value_term),
                                builder.var("ih"),
                            );
                            builder.trans(bi, t0, t1, t2, s1, s2)
                        })
                    })
                };
                builder.apps(
                    rec,
                    &[
                        motive,
                        c1,
                        step(builder, false),
                        step(builder, true),
                        builder.var("a"),
                    ],
                )
            })
        },
    )?;

    let int_to_bin_bin_to_int = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("z", bi, |builder| {
                let bin_int_term = builder.var("z");
                builder.id(
                    bi,
                    builder.app1(int_to_bin, builder.app1(bin_to_int, bin_int_term)),
                    bin_int_term,
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("z", bi, |builder| {
                let motive = builder.lam("z_", bi, |builder| {
                    let bin_int_term = builder.var("z_");
                    builder.id(
                        bi,
                        builder.app1(int_to_bin, builder.app1(bin_to_int, bin_int_term)),
                        bin_int_term,
                    )
                });
                let cz = builder.refl(bi, builder.c0(bin_zero));
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.app1(int_to_bin_pos_to_int, builder.var("a"))
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let pa = builder.app1(pos_to_int, left_term);
                    let t0 = builder.app1(int_to_bin, builder.app1(core.int_neg, pa));
                    let t1 = builder.app1(bin_neg, builder.app1(int_to_bin, pa));
                    let t2 = builder.app1(bin_neg_ctor, left_term);
                    let s1 = builder.app1(int_to_bin_neg, pa);
                    let branch_fn =
                        builder.lam("_z", bi, |builder| builder.app1(bin_neg, builder.var("_z")));
                    let s2 = builder.cong(
                        bi,
                        bi,
                        branch_fn,
                        builder.app1(int_to_bin, pa),
                        builder.app1(bin_pos_ctor, left_term),
                        builder.app1(int_to_bin_pos_to_int, left_term),
                    );
                    builder.trans(bi, t0, t1, t2, s1, s2)
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("z")])
            })
        },
    )?;

    Some(BinaryIntBridge {
        pos_to_int,
        bin_to_int,
        int_to_bin,
        int_to_bin_zero,
        int_to_bin_one,
        int_to_bin_double,
        int_to_bin_odd,
        int_to_bin_neg,
        int_to_bin_bin_to_int,
    })
}
