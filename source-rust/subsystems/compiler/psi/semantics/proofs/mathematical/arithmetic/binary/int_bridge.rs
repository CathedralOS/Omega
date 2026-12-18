// Emits the unary-`Int` to `BinInt` conversion bridge (`pos_to_int`, `bin_to_int`,
// `int_to_bin`), binary-numeral step lemmas, and the `int_to_bin (bin_to_int z) = z` roundtrip.

use super::*;

/// Emit checked conversions `pos_to_int`, `bin_to_int`, `int_to_bin` and binary-numeral
/// step lemmas (`zero`, `one`, `double`, `odd`, `neg`, `int_to_bin_bin_to_int`) using only
/// [`IntegerCore`] and [`BinaryArithOps`] (zero assumptions).
pub(in crate::arithmetic) fn emit_binary_int_bridge(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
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
        |b| b.arrow(b.c0(bin_pos), b.c0(c.int)),
        |b| {
            let p = b.c0(bin_pos);
            let i = b.c0(c.int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| i);
                let c1 = b.c0(c.int_one);
                let c0 = b.lam("_a", p, |b| {
                    b.lam("ih", i, |b| b.app1(c.int_double, b.var("ih")))
                });
                let cx1 = b.lam("_a", p, |b| {
                    b.lam("ih", i, |b| b.app1(c.int_odd, b.var("ih")))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 2. bin_to_int : BinInt -> Int
    let bin_to_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(c.int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let i = b.c0(c.int);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| i);
                b.apps(
                    rec,
                    &[
                        m,
                        b.c0(c.int_zero),
                        b.lam("a", p, |b| b.app1(pos_to_int, b.var("a"))),
                        b.lam("a", p, |b| {
                            b.app1(c.int_neg, b.app1(pos_to_int, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // 3. nat_to_bin : Nat -> BinInt
    let nat_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.c0(bin_int)),
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("k", n, |b| {
                let m = b.lam("_", n, |_| bi);
                let s = b.lam("_m", n, |b| {
                    b.lam("ih", bi, |b| b.app1(bin_succ, b.var("ih")))
                });
                b.apps(nrec, &[m, b.c0(bin_zero), s, b.var("k")])
            })
        },
    )?;

    // 4. int_to_bin : Int -> BinInt
    let int_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.int), b.c0(bin_int)),
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("_", i, |_| bi);
                let nn = b.lam("k", n, |b| b.app1(nat_to_bin, b.var("k")));
                let ns = b.lam("k", n, |b| {
                    b.app1(bin_pred, b.app1(bin_neg, b.app1(nat_to_bin, b.var("k"))))
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // Helper lemmas on BinPos / BinInt for the binary-step equations:
    // 5a. pos_succ_pred_double : Π(a : BinPos). Id BinPos (pos_succ (pos_pred_double a)) (PX0 a)
    let pos_succ_pred_double = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    p,
                    b.app1(pos_succ, b.app1(pos_pred_double, a)),
                    b.app1(pos_x0, a),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, a)),
                        b.app1(pos_x0, a),
                    )
                });
                let c1 = b.refl(p, b.app1(pos_x0, b.c0(pos_one)));
                let c0 = b.lam("x", p, |b| {
                    let x = b.var("x");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, x)),
                        b.app1(pos_x0, x),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let x = b.var("x");
                        let f = b.lam("_z", p, |b| b.app1(pos_x0, b.var("_z")));
                        b.cong(
                            p,
                            p,
                            f,
                            b.app1(pos_succ, b.app1(pos_pred_double, x)),
                            b.app1(pos_x0, x),
                            b.var("ih"),
                        )
                    })
                });
                let cx1 = b.lam("x", p, |b| {
                    let x = b.var("x");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, x)),
                        b.app1(pos_x0, x),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        let x = b.var("x");
                        b.refl(p, b.app1(pos_x0, b.app1(pos_x1, x)))
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 5b. bin_neg_neg : Π(z : BinInt). Id BinInt (bin_neg (bin_neg z)) z
    let bin_neg_neg = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                b.id(bi, b.app1(bin_neg, b.app1(bin_neg, b.var("z"))), b.var("z"))
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_neg, b.var("z_"))),
                        b.var("z_"),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.c0(bin_zero)),
                        b.lam("a", p, |b| b.refl(bi, b.app1(bin_pos_ctor, b.var("a")))),
                        b.lam("a", p, |b| b.refl(bi, b.app1(bin_neg_ctor, b.var("a")))),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5c. bin_neg_succ : Π(z : BinInt). Id BinInt (bin_neg (bin_succ z)) (bin_pred (bin_neg z))
    let bin_neg_succ = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_succ, z)),
                    b.app1(bin_pred, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_succ, z)),
                        b.app1(bin_pred, b.app1(bin_neg, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_succ, b.var("a"))))
                });
                let cn = b.lam("a", p, |b| {
                    b.app1(bin_neg_neg, b.app1(pos_pred_int, b.var("a")))
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5d. bin_neg_pred : Π(z : BinInt). Id BinInt (bin_neg (bin_pred z)) (bin_succ (bin_neg z))
    let bin_neg_pred = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_pred, z)),
                    b.app1(bin_succ, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_pred, z)),
                        b.app1(bin_succ, b.app1(bin_neg, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_neg, b.app1(pos_pred_int, b.var("a"))))
                });
                let cn = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_succ, b.var("a"))))
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5e. bin_succ_succ_double : Π(z : BinInt). Id BinInt (bin_succ (bin_succ (bin_double z))) (bin_double (bin_succ z))
    let bin_succ_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                    b.app1(bin_double, b.app1(bin_succ, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                        b.app1(bin_double, b.app1(bin_succ, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.c0(pos_one))));
                let cp = b.lam("a", p, |b| {
                    b.refl(
                        bi,
                        b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_succ, b.var("a")))),
                    )
                });
                let cn = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_neg_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                            b.app1(bin_double, b.app1(bin_succ, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.c0(bin_zero)),
                        |b, x| {
                            // a = X0 x:
                            //   double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            //   succ^2 (BNeg (X0 (X0 x))) = BNeg (X0 (pred_double x))  (Refl!)
                            //   double (succ (BNeg (X0 x))) = double (BNeg (pred_double x)) = BNeg (X0 (pred_double x))
                            b.refl(
                                bi,
                                b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| {
                            // a = X1 x:
                            //   double (BNeg (X1 x)) = BNeg (X0 (X1 x))
                            //   succ (BNeg (X0 (X1 x))) = BNeg (X1 (X0 x))
                            //   succ (BNeg (X1 (X0 x))) = BNeg (X0 (X0 x))
                            //   double (succ (BNeg (X1 x))) = double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_x0, x))))
                        },
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5f. nat_to_bin_double : Π(k : Nat). Id BinInt (nat_to_bin (nat_double k)) (bin_double (nat_to_bin k))
    let nat_to_bin_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.id(
                    bi,
                    b.app1(nat_to_bin, b.app1(c.nat_double, k)),
                    b.app1(bin_double, b.app1(nat_to_bin, k)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("k", n, |b| {
                let m = b.lam("k_", n, |b| {
                    let k = b.var("k_");
                    b.id(
                        bi,
                        b.app1(nat_to_bin, b.app1(c.nat_double, k)),
                        b.app1(bin_double, b.app1(nat_to_bin, k)),
                    )
                });
                let cz = b.refl(bi, b.c0(bin_zero));
                let cs = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let ih_ty = b.id(
                        bi,
                        b.app1(nat_to_bin, b.app1(c.nat_double, j)),
                        b.app1(bin_double, b.app1(nat_to_bin, j)),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let j = b.var("j");
                        let ntj = b.app1(nat_to_bin, j);
                        let lhs = b.app1(nat_to_bin, b.app1(c.nat_double, j));
                        let mid = b.app1(bin_double, ntj);
                        let f = b.lam("_z", bi, |b| {
                            b.app1(bin_succ, b.app1(bin_succ, b.var("_z")))
                        });
                        let s1 = b.cong(bi, bi, f, lhs, mid, b.var("ih"));
                        let s2 = b.app1(bin_succ_succ_double, ntj);
                        b.trans(
                            bi,
                            b.app1(bin_succ, b.app1(bin_succ, lhs)),
                            b.app1(bin_succ, b.app1(bin_succ, mid)),
                            b.app1(bin_double, b.app1(bin_succ, ntj)),
                            s1,
                            s2,
                        )
                    })
                });
                b.apps(nrec, &[m, cz, cs, b.var("k")])
            })
        },
    )?;

    // 5g. bin_neg_double : Π(z : BinInt). Id BinInt (bin_neg (bin_double z)) (bin_double (bin_neg z))
    let bin_neg_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_double, z)),
                    b.app1(bin_double, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_double, z)),
                        b.app1(bin_double, b.app1(bin_neg, z)),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.c0(bin_zero)),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.var("a"))))
                        }),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a"))))
                        }),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5h. bin_pred_pred_double : Π(z : BinInt). Id BinInt (bin_pred (bin_pred (bin_double z))) (bin_double (bin_pred z))
    let bin_pred_pred_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                    b.app1(bin_double, b.app1(bin_pred, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                        b.app1(bin_double, b.app1(bin_pred, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.c0(pos_one))));
                let cn = b.lam("a", p, |b| {
                    b.refl(
                        bi,
                        b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_succ, b.var("a")))),
                    )
                });
                let cp = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_pos_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                            b.app1(bin_double, b.app1(bin_pred, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.c0(bin_zero)),
                        |b, x| {
                            b.refl(
                                bi,
                                b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_x0, x)))),
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5i. bin_succ_double_eq_odd : Π(z : BinInt). Id BinInt (bin_succ (bin_double z)) (bin_odd z)
    let bin_succ_double_eq_odd = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_succ, b.app1(bin_double, z)),
                    b.app1(bin_odd, z),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_succ, b.app1(bin_double, z)),
                        b.app1(bin_odd, z),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x1, b.var("a"))))
                        }),
                        b.lam("a", p, |b| {
                            b.refl(
                                bi,
                                b.app1(bin_neg_ctor, b.app1(pos_pred_double, b.var("a"))),
                            )
                        }),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5j. bin_pred_double_eq_odd_pred : Π(z : BinInt). Id BinInt (bin_pred (bin_double z)) (bin_odd (bin_pred z))
    let bin_pred_double_eq_odd_pred = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_pred, b.app1(bin_double, z)),
                    b.app1(bin_odd, b.app1(bin_pred, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_pred, b.app1(bin_double, z)),
                        b.app1(bin_odd, b.app1(bin_pred, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_pos_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_pred, b.app1(bin_double, z)),
                            b.app1(bin_odd, b.app1(bin_pred, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                        |b, x| {
                            b.refl(
                                bi,
                                b.app1(bin_pos_ctor, b.app1(pos_x1, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x1, b.app1(pos_x0, x)))),
                    )
                });
                let cn = b.lam("a", p, |b| {
                    // lhs: bin_pred (BNeg (X0 a)) = BNeg (X1 a)
                    // rhs: bin_odd (BNeg (succ a)) = BNeg (pred_double (succ a))
                    // Need BNeg (X1 a) = BNeg (pred_double (succ a)) = sym(cong BNeg (pred_double_succ a))!
                    // Wait: pos_pred_double_succ is in BinaryArithOps? We can just prove it inline or use pos_succ_pred_double!
                    // Actually, prove `Id BinPos (pos_pred_double (pos_succ a)) (PX1 a)` inline via pos_rec!
                    let a = b.var("a");
                    let prec = b.c_level(pos_rec, 0);
                    let mp = b.lam("x_", p, |b| {
                        let x = b.var("x_");
                        b.id(
                            p,
                            b.app1(pos_x1, x),
                            b.app1(pos_pred_double, b.app1(pos_succ, x)),
                        )
                    });
                    let eq_p = b.apps(
                        prec,
                        &[
                            mp,
                            b.refl(p, b.app1(pos_x1, b.c0(pos_one))),
                            b.lam("x", p, |b| {
                                let x = b.var("x");
                                let ih_ty = b.id(
                                    p,
                                    b.app1(pos_x1, x),
                                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    b.refl(p, b.app1(pos_x1, b.app1(pos_x0, b.var("x"))))
                                })
                            }),
                            b.lam("x", p, |b| {
                                let x = b.var("x");
                                let ih_ty = b.id(
                                    p,
                                    b.app1(pos_x1, x),
                                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                );
                                b.lam("ih", ih_ty, |b| {
                                    let x = b.var("x");
                                    let f = b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                                    b.cong(
                                        p,
                                        p,
                                        f,
                                        b.app1(pos_x1, x),
                                        b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                        b.var("ih"),
                                    )
                                })
                            }),
                            a,
                        ],
                    );
                    let f = b.lam("_z", p, |b| b.app1(bin_neg_ctor, b.var("_z")));
                    b.cong(
                        p,
                        bi,
                        f,
                        b.app1(pos_x1, a),
                        b.app1(pos_pred_double, b.app1(pos_succ, a)),
                        eq_p,
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 6. int_to_bin_zero & int_to_bin_one
    let int_to_bin_zero = push_def(
        arena,
        declarations,
        |b| {
            b.id(
                b.c0(bin_int),
                b.app1(int_to_bin, b.c0(c.int_zero)),
                b.c0(bin_zero),
            )
        },
        |b| b.refl(b.c0(bin_int), b.c0(bin_zero)),
    )?;
    let int_to_bin_one = push_def(
        arena,
        declarations,
        |b| {
            b.id(
                b.c0(bin_int),
                b.app1(int_to_bin, b.c0(c.int_one)),
                b.app1(bin_pos_ctor, b.c0(pos_one)),
            )
        },
        |b| b.refl(b.c0(bin_int), b.app1(bin_pos_ctor, b.c0(pos_one))),
    )?;

    // 7. int_to_bin_double : Π(x : Int). Id BinInt (int_to_bin (int_double x)) (bin_double (int_to_bin x))
    let int_to_bin_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_double, x)),
                    b.app1(bin_double, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_double, x)),
                        b.app1(bin_double, b.app1(int_to_bin, x)),
                    )
                });
                let nn = b.lam("k", n, |b| b.app1(nat_to_bin_double, b.var("k")));
                // NegSucc k:
                //   lhs: bin_pred (bin_neg (bin_succ (nat_to_bin (nat_double k))))
                //   step 1 (bin_neg_succ): bin_pred (bin_pred (bin_neg (nat_to_bin (nat_double k))))
                //   step 2 (nat_to_bin_double): bin_pred (bin_pred (bin_neg (bin_double (nat_to_bin k))))
                //   step 3 (bin_neg_double): bin_pred (bin_pred (bin_double (bin_neg (nat_to_bin k))))
                //   step 4 (bin_pred_pred_double): bin_double (bin_pred (bin_neg (nat_to_bin k))) = rhs!
                let ns = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let t0 = b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_succ, ntdk)));
                    let t1 = b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_neg, ntdk)));
                    let t2 = b.app1(
                        bin_pred,
                        b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_double, ntk))),
                    );
                    let t3 = b.app1(
                        bin_pred,
                        b.app1(bin_pred, b.app1(bin_double, b.app1(bin_neg, ntk))),
                    );
                    let t4 = b.app1(bin_double, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let fp = b.lam("_z", bi, |b| b.app1(bin_pred, b.var("_z")));
                    let fppn = b.lam("_z", bi, |b| {
                        b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_neg, b.var("_z"))))
                    });
                    let fpp = b.lam("_z", bi, |b| {
                        b.app1(bin_pred, b.app1(bin_pred, b.var("_z")))
                    });
                    let s1 = b.cong(
                        bi,
                        bi,
                        fp,
                        b.app1(bin_neg, b.app1(bin_succ, ntdk)),
                        b.app1(bin_pred, b.app1(bin_neg, ntdk)),
                        b.app1(bin_neg_succ, ntdk),
                    );
                    let s2 = b.cong(
                        bi,
                        bi,
                        fppn,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s3 = b.cong(
                        bi,
                        bi,
                        fpp,
                        b.app1(bin_neg, b.app1(bin_double, ntk)),
                        b.app1(bin_double, b.app1(bin_neg, ntk)),
                        b.app1(bin_neg_double, ntk),
                    );
                    let s4 = b.app1(bin_pred_pred_double, b.app1(bin_neg, ntk));
                    b.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3), (t4, s4)])
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 8. int_to_bin_odd : Π(x : Int). Id BinInt (int_to_bin (int_odd x)) (bin_odd (int_to_bin x))
    let int_to_bin_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_odd, x)),
                    b.app1(bin_odd, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_odd, x)),
                        b.app1(bin_odd, b.app1(int_to_bin, x)),
                    )
                });
                // NonNeg k: bin_succ (nat_to_bin (nat_double k)) = bin_succ (bin_double (nat_to_bin k)) = bin_odd (nat_to_bin k)
                let nn = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let fs = b.lam("_z", bi, |b| b.app1(bin_succ, b.var("_z")));
                    let s1 = b.cong(
                        bi,
                        bi,
                        fs,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s2 = b.app1(bin_succ_double_eq_odd, ntk);
                    b.trans(
                        bi,
                        b.app1(bin_succ, ntdk),
                        b.app1(bin_succ, b.app1(bin_double, ntk)),
                        b.app1(bin_odd, ntk),
                        s1,
                        s2,
                    )
                });
                // NegSucc k: bin_pred (bin_neg (nat_to_bin (nat_double k)))
                //   = bin_pred (bin_neg (bin_double (nat_to_bin k)))
                //   = bin_pred (bin_double (bin_neg (nat_to_bin k)))
                //   = bin_odd (bin_pred (bin_neg (nat_to_bin k)))!
                let ns = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let t0 = b.app1(bin_pred, b.app1(bin_neg, ntdk));
                    let t1 = b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_double, ntk)));
                    let t2 = b.app1(bin_pred, b.app1(bin_double, b.app1(bin_neg, ntk)));
                    let t3 = b.app1(bin_odd, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let fpn = b.lam("_z", bi, |b| b.app1(bin_pred, b.app1(bin_neg, b.var("_z"))));
                    let fp = b.lam("_z", bi, |b| b.app1(bin_pred, b.var("_z")));
                    let s1 = b.cong(
                        bi,
                        bi,
                        fpn,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s2 = b.cong(
                        bi,
                        bi,
                        fp,
                        b.app1(bin_neg, b.app1(bin_double, ntk)),
                        b.app1(bin_double, b.app1(bin_neg, ntk)),
                        b.app1(bin_neg_double, ntk),
                    );
                    let s3 = b.app1(bin_pred_double_eq_odd_pred, b.app1(bin_neg, ntk));
                    b.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3)])
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 9. int_to_bin_neg : Π(x : Int). Id BinInt (int_to_bin (int_neg x)) (bin_neg (int_to_bin x))
    let int_to_bin_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_neg, x)),
                    b.app1(bin_neg, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_neg, x)),
                        b.app1(bin_neg, b.app1(int_to_bin, x)),
                    )
                });
                let nn = b.lam("k", n, |b| {
                    let mn = b.lam("k_", n, |b| {
                        let x = b.app1(c.int_nonneg, b.var("k_"));
                        b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(c.int_neg, x)),
                            b.app1(bin_neg, b.app1(int_to_bin, x)),
                        )
                    });
                    let z = b.refl(bi, b.c0(bin_zero));
                    let s = b.lam("j", n, |b| {
                        let x = b.app1(c.int_nonneg, b.var("j"));
                        let ih_ty = b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(c.int_neg, x)),
                            b.app1(bin_neg, b.app1(int_to_bin, x)),
                        );
                        b.lam("_ih", ih_ty, |b| {
                            let ntj = b.app1(nat_to_bin, b.var("j"));
                            b.sym(
                                bi,
                                b.app1(bin_neg, b.app1(bin_succ, ntj)),
                                b.app1(bin_pred, b.app1(bin_neg, ntj)),
                                b.app1(bin_neg_succ, ntj),
                            )
                        })
                    });
                    b.apps(nrec, &[mn, z, s, b.var("k")])
                });
                let ns = b.lam("k", n, |b| {
                    // lhs: bin_succ (nat_to_bin k)
                    // rhs: bin_neg (bin_pred (bin_neg (nat_to_bin k)))
                    //   = bin_succ (bin_neg (bin_neg (nat_to_bin k)))  [bin_neg_pred]
                    //   = bin_succ (nat_to_bin k)                      [bin_neg_neg]
                    let ntk = b.app1(nat_to_bin, b.var("k"));
                    let t0 = b.app1(bin_neg, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let t1 = b.app1(bin_succ, b.app1(bin_neg, b.app1(bin_neg, ntk)));
                    let t2 = b.app1(bin_succ, ntk);
                    let s1 = b.app1(bin_neg_pred, b.app1(bin_neg, ntk));
                    let fs = b.lam("_z", bi, |b| b.app1(bin_succ, b.var("_z")));
                    let s2 = b.cong(
                        bi,
                        bi,
                        fs,
                        b.app1(bin_neg, b.app1(bin_neg, ntk)),
                        ntk,
                        b.app1(bin_neg_neg, ntk),
                    );
                    let rhs_eq_lhs = b.trans(bi, t0, t1, t2, s1, s2);
                    b.sym(bi, t0, t2, rhs_eq_lhs)
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 10. int_to_bin_pos_to_int & int_to_bin_bin_to_int
    let int_to_bin_pos_to_int = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(pos_to_int, a)),
                    b.app1(bin_pos_ctor, a),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(pos_to_int, a)),
                        b.app1(bin_pos_ctor, a),
                    )
                });
                let c1 = b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one)));
                let step = |b: &Builder<'_>, odd: bool| {
                    let int_op = if odd { c.int_odd } else { c.int_double };
                    let bin_op = if odd { bin_odd } else { bin_double };
                    let step_lem = if odd {
                        int_to_bin_odd
                    } else {
                        int_to_bin_double
                    };
                    let ctor = if odd { pos_x1 } else { pos_x0 };
                    b.lam("x", p, |b| {
                        let x = b.var("x");
                        let ih_ty = b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(pos_to_int, x)),
                            b.app1(bin_pos_ctor, x),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let x = b.var("x");
                            let px = b.app1(pos_to_int, x);
                            let t0 = b.app1(int_to_bin, b.app1(int_op, px));
                            let t1 = b.app1(bin_op, b.app1(int_to_bin, px));
                            let t2 = b.app1(bin_pos_ctor, b.app1(ctor, x));
                            let s1 = b.app1(step_lem, px);
                            let f = b.lam("_z", bi, |b| b.app1(bin_op, b.var("_z")));
                            let s2 = b.cong(
                                bi,
                                bi,
                                f,
                                b.app1(int_to_bin, px),
                                b.app1(bin_pos_ctor, x),
                                b.var("ih"),
                            );
                            b.trans(bi, t0, t1, t2, s1, s2)
                        })
                    })
                };
                b.apps(rec, &[m, c1, step(b, false), step(b, true), b.var("a")])
            })
        },
    )?;

    let int_to_bin_bin_to_int = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(bi, b.app1(int_to_bin, b.app1(bin_to_int, z)), z)
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(bi, b.app1(int_to_bin, b.app1(bin_to_int, z)), z)
                });
                let cz = b.refl(bi, b.c0(bin_zero));
                let cp = b.lam("a", p, |b| b.app1(int_to_bin_pos_to_int, b.var("a")));
                let cn = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let pa = b.app1(pos_to_int, a);
                    let t0 = b.app1(int_to_bin, b.app1(c.int_neg, pa));
                    let t1 = b.app1(bin_neg, b.app1(int_to_bin, pa));
                    let t2 = b.app1(bin_neg_ctor, a);
                    let s1 = b.app1(int_to_bin_neg, pa);
                    let f = b.lam("_z", bi, |b| b.app1(bin_neg, b.var("_z")));
                    let s2 = b.cong(
                        bi,
                        bi,
                        f,
                        b.app1(int_to_bin, pa),
                        b.app1(bin_pos_ctor, a),
                        b.app1(int_to_bin_pos_to_int, a),
                    );
                    b.trans(bi, t0, t1, t2, s1, s2)
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // @Cleanup: `pos_succ_pred_double` is emitted into `declarations` but unused by any
    // downstream proof in this module; remove it if no external consumer relies on its slot.
    let _ = pos_succ_pred_double;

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
