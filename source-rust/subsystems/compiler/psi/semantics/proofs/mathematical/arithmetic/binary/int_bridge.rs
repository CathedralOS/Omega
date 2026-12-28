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
    let pos_to_int = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let int_type = (decl core.int);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl core.int))
        := (lam [x: bin_pos_type] {
            let lambda_term_0 = (lam [_a: bin_pos_type, ih: int_type] (call core.int_double, (var ih)));
            let lambda_term_1 = (lam [_a: bin_pos_type, ih: int_type] (call core.int_odd, (var ih)));
            (apply rec, (lam [_: bin_pos_type] int_type), (decl core.int_one), lambda_term_0, lambda_term_1, (var x))
        })
    }?;

    // 2. bin_to_int : BinInt -> Int
    let bin_to_int = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let int_type = (decl core.int);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl core.int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] int_type), (decl core.int_zero), (lam [a: bin_pos_type] (call pos_to_int, (var a))),
                (lam [a: bin_pos_type] (call core.int_neg, (call pos_to_int, (var a)))), (var x)))
    }?;

    // 3. nat_to_bin : Nat -> BinInt
    let nat_to_bin = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let bi = (decl bin_int);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.nat), (decl bin_int))
        := (lam [k: nat_type] {
            let succ_case = (lam [_m: nat_type, ih: bi] (call bin_succ, (var ih)));
            (apply nrec, (lam [_: nat_type] bi), (decl bin_zero), succ_case, (var k))
        })
    }?;

    // 4. int_to_bin : Int -> BinInt
    let int_to_bin = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let bi = (decl bin_int);
        let irec = (decl_level core.int_rec, 0);
        (arrow (decl core.int), (decl bin_int))
        := (lam [x: int_type]
            (apply irec, (lam [_: int_type] bi), (lam [k: nat_type] (call nat_to_bin, (var k))),
                (lam [k: nat_type] (call bin_pred, (call bin_neg, (call nat_to_bin, (var k))))), (var x)))
    }?;

    // Helper lemmas on BinPos / BinInt for the binary-step equations:
    // 5a. bin_neg_neg : Π(z : BinInt). Id BinInt (bin_neg (bin_neg z)) z
    let bin_neg_neg = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_neg, (call bin_neg, (var z))), (var z))
        := (apply rec, (lam [z_: bi] (id bi, (call bin_neg, (call bin_neg, (var z_))), (var z_))),
            (refl bi, (decl bin_zero)), (lam [a: bin_pos_type] (refl bi, (call bin_pos_ctor, (var a)))),
            (lam [a: bin_pos_type] (refl bi, (call bin_neg_ctor, (var a)))), (var z))
    }?;

    // 5b. bin_neg_succ : Π(z : BinInt). Id BinInt (bin_neg (bin_succ z)) (bin_pred (bin_neg z))
    let bin_neg_succ = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_neg, (call bin_succ, (var z))), (call bin_pred, (call bin_neg, (var z))))
        := (apply rec,
            (lam [z_: bi]
                (id bi, (call bin_neg, (call bin_succ, (var z_))), (call bin_pred, (call bin_neg, (var z_))))),
            (refl bi, (call bin_neg_ctor, (decl pos_one))),
            (lam [a: bin_pos_type] (refl bi, (call bin_neg_ctor, (call pos_succ, (var a))))),
            (lam [a: bin_pos_type] (call bin_neg_neg, (call pos_pred_int, (var a)))), (var z))
    }?;

    // 5c. bin_neg_pred : Π(z : BinInt). Id BinInt (bin_neg (bin_pred z)) (bin_succ (bin_neg z))
    let bin_neg_pred = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_neg, (call bin_pred, (var z))), (call bin_succ, (call bin_neg, (var z))))
        := (apply rec,
            (lam [z_: bi]
                (id bi, (call bin_neg, (call bin_pred, (var z_))), (call bin_succ, (call bin_neg, (var z_))))),
            (refl bi, (call bin_pos_ctor, (decl pos_one))),
            (lam [a: bin_pos_type] (refl bi, (call bin_neg, (call pos_pred_int, (var a))))),
            (lam [a: bin_pos_type] (refl bi, (call bin_pos_ctor, (call pos_succ, (var a))))), (var z))
    }?;

    // 5d. bin_succ_succ_double : Π(z : BinInt). Id BinInt (bin_succ (bin_succ (bin_double z))) (bin_double (bin_succ z))
    let bin_succ_succ_double = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_succ, (call bin_succ, (call bin_double, (var z)))),
            (call bin_double, (call bin_succ, (var z))))
        := {
            let motive = (lam [z_: bi]
                (id bi, (call bin_succ, (call bin_succ, (call bin_double, (var z_)))),
                    (call bin_double, (call bin_succ, (var z_)))));
            let cn = (lam [a: bin_pos_type] {
                let ma = (lam [a_: bin_pos_type] {
                    let bin_int_term = (call bin_neg_ctor, (var a_));
                    (id bi, (call bin_succ, (call bin_succ, (call bin_double, bin_int_term))),
                        (call bin_double, (call bin_succ, bin_int_term)))
                });
                (expr pos_case(
                        builder,
                        ops,
                        ma,
                        kernel_term!(builder, (var a)),
                        |builder| kernel_term!(builder, (refl bi, (decl bin_zero))),
                        |builder, value_term| {
                            // a = X0 x:
                            //   double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            //   succ^2 (BNeg (X0 (X0 x))) = BNeg (X0 (pred_double x))  (Refl!)
                            //   double (succ (BNeg (X0 x))) = double (BNeg (pred_double x)) = BNeg (X0 (pred_double x))
                            kernel_term!(builder, (refl bi, (call bin_neg_ctor, (call pos_x0, (call pos_pred_double, value_term)))))
                        },
                        |builder, value_term| {
                            // a = X1 x:
                            //   double (BNeg (X1 x)) = BNeg (X0 (X1 x))
                            //   succ (BNeg (X0 (X1 x))) = BNeg (X1 (X0 x))
                            //   succ (BNeg (X1 (X0 x))) = BNeg (X0 (X0 x))
                            //   double (succ (BNeg (X1 x))) = double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            kernel_term!(builder, (refl bi, (call bin_neg_ctor, (call pos_x0, (call pos_x0, value_term)))))
                        },
                    ))
            });
            (apply rec, motive, (refl bi, (call bin_pos_ctor, (call pos_x0, (decl pos_one)))),
                (lam [a: bin_pos_type] (refl bi, (call bin_pos_ctor, (call pos_x0, (call pos_succ, (var a)))))),
                cn, (var z))
        }
    }?;

    // 5e. nat_to_bin_double : Π(k : Nat). Id BinInt (nat_to_bin (nat_double k)) (bin_double (nat_to_bin k))
    let nat_to_bin_double = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: (decl core.nat)]
            (id bi, (call nat_to_bin, (call core.nat_double, (var k))), (call bin_double, (call nat_to_bin, (var k)))))
        := (lam [k: nat_type] {
            let motive = (lam [k_: nat_type]
                (id bi, (call nat_to_bin, (call core.nat_double, (var k_))), (call bin_double, (call nat_to_bin, (var k_)))));
            let cs = (lam [
                j: nat_type,
                ih: (id bi, (call nat_to_bin, (call core.nat_double, (var j))), (call bin_double, (call nat_to_bin, (var j)))),
            ] {
                let ntj = (call nat_to_bin, (var j));
                let lhs = (call nat_to_bin, (call core.nat_double, (var j)));
                let mid = (call bin_double, ntj);
                (trans bi, (call bin_succ, (call bin_succ, lhs)), (call bin_succ, (call bin_succ, mid)),
                    (call bin_double, (call bin_succ, ntj)),
                    (cong bi, bi, (lam [_z: bi] (call bin_succ, (call bin_succ, (var _z)))), lhs, mid, (var ih)),
                    (call bin_succ_succ_double, ntj))
            });
            (apply nrec, motive, (refl bi, (decl bin_zero)), cs, (var k))
        })
    }?;

    // 5f. bin_neg_double : Π(z : BinInt). Id BinInt (bin_neg (bin_double z)) (bin_double (bin_neg z))
    let bin_neg_double = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_neg, (call bin_double, (var z))), (call bin_double, (call bin_neg, (var z))))
        := (apply rec,
            (lam [z_: bi]
                (id bi, (call bin_neg, (call bin_double, (var z_))), (call bin_double, (call bin_neg, (var z_))))),
            (refl bi, (decl bin_zero)),
            (lam [a: bin_pos_type] (refl bi, (call bin_neg_ctor, (call pos_x0, (var a))))),
            (lam [a: bin_pos_type] (refl bi, (call bin_pos_ctor, (call pos_x0, (var a))))), (var z))
    }?;

    // 5g. bin_pred_pred_double : Π(z : BinInt). Id BinInt (bin_pred (bin_pred (bin_double z))) (bin_double (bin_pred z))
    let bin_pred_pred_double = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_pred, (call bin_pred, (call bin_double, (var z)))),
            (call bin_double, (call bin_pred, (var z))))
        := {
            let motive = (lam [z_: bi]
                (id bi, (call bin_pred, (call bin_pred, (call bin_double, (var z_)))),
                    (call bin_double, (call bin_pred, (var z_)))));
            let cp = (lam [a: bin_pos_type] {
                let ma = (lam [a_: bin_pos_type] {
                    let bin_int_term = (call bin_pos_ctor, (var a_));
                    (id bi, (call bin_pred, (call bin_pred, (call bin_double, bin_int_term))),
                        (call bin_double, (call bin_pred, bin_int_term)))
                });
                (expr pos_case(
                        builder,
                        ops,
                        ma,
                        kernel_term!(builder, (var a)),
                        |builder| kernel_term!(builder, (refl bi, (decl bin_zero))),
                        |builder, value_term| {
                            kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x0, (call pos_pred_double, value_term)))))
                        },
                        |builder, value_term| {
                            kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x0, (call pos_x0, value_term)))))
                        },
                    ))
            });
            (apply rec, motive, (refl bi, (call bin_neg_ctor, (call pos_x0, (decl pos_one)))), cp,
                (lam [a: bin_pos_type] (refl bi, (call bin_neg_ctor, (call pos_x0, (call pos_succ, (var a)))))),
                (var z))
        }
    }?;

    // 5h. bin_succ_double_eq_odd : Π(z : BinInt). Id BinInt (bin_succ (bin_double z)) (bin_odd z)
    let bin_succ_double_eq_odd = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_succ, (call bin_double, (var z))), (call bin_odd, (var z)))
        := (apply rec, (lam [z_: bi] (id bi, (call bin_succ, (call bin_double, (var z_))), (call bin_odd, (var z_)))),
            (refl bi, (call bin_pos_ctor, (decl pos_one))),
            (lam [a: bin_pos_type] (refl bi, (call bin_pos_ctor, (call pos_x1, (var a))))),
            (lam [a: bin_pos_type] (refl bi, (call bin_neg_ctor, (call pos_pred_double, (var a))))), (var z))
    }?;

    // 5i. bin_pred_double_eq_odd_pred : Π(z : BinInt). Id BinInt (bin_pred (bin_double z)) (bin_odd (bin_pred z))
    let bin_pred_double_eq_odd_pred = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call bin_pred, (call bin_double, (var z))), (call bin_odd, (call bin_pred, (var z))))
        := {
            let cp = (lam [a: bin_pos_type] {
                let ma = (lam [a_: bin_pos_type] {
                    let bin_int_term = (call bin_pos_ctor, (var a_));
                    (id bi, (call bin_pred, (call bin_double, bin_int_term)), (call bin_odd, (call bin_pred, bin_int_term)))
                });
                (expr pos_case(
                        builder,
                        ops,
                        ma,
                        kernel_term!(builder, (var a)),
                        |builder| kernel_term!(builder, (refl bi, (call bin_pos_ctor, (decl pos_one)))),
                        |builder, value_term| {
                            kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x1, (call pos_pred_double, value_term)))))
                        },
                        |builder, value_term| {
                            kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x1, (call pos_x0, value_term)))))
                        },
                    ))
            });
            let cn = (lam [a: bin_pos_type] {
                let odd = (call pos_x1, (var a));
                let predecessor = (call pos_pred_double, (call pos_succ, (var a)));
                (cong bin_pos_type, bi, (lam [_z: bin_pos_type] (call bin_neg_ctor, (var _z))), odd, predecessor,
                    (sym bin_pos_type, predecessor, odd, (call pos_pred_double_succ, (var a))))
            });
            (apply rec,
                (lam [z_: bi]
                    (id bi, (call bin_pred, (call bin_double, (var z_))), (call bin_odd, (call bin_pred, (var z_))))),
                (refl bi, (call bin_neg_ctor, (decl pos_one))), cp, cn, (var z))
        }
    }?;

    // 6. int_to_bin_zero & int_to_bin_one
    let int_to_bin_zero = define_term! { arena, declarations,
        (id (decl bin_int), (call int_to_bin, (decl core.int_zero)), (decl bin_zero))
        := (refl (decl bin_int), (decl bin_zero))
    }?;
    let int_to_bin_one = define_term! { arena, declarations,
        (id (decl bin_int), (call int_to_bin, (decl core.int_one)), (call bin_pos_ctor, (decl pos_one)))
        := (refl (decl bin_int), (call bin_pos_ctor, (decl pos_one)))
    }?;

    // 7. int_to_bin_double : Π(x : Int). Id BinInt (int_to_bin (int_double x)) (bin_double (int_to_bin x))
    let int_to_bin_double = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (pi [x: (decl core.int)]
            (id bi, (call int_to_bin, (call core.int_double, (var x))), (call bin_double, (call int_to_bin, (var x)))))
        := (lam [x: int_type] {
            let motive = (lam [x_: int_type]
                (id bi, (call int_to_bin, (call core.int_double, (var x_))), (call bin_double, (call int_to_bin, (var x_)))));
            let ns = (lam [k: nat_type] {
                let ntk = (call nat_to_bin, (var k));
                let ntdk = (call nat_to_bin, (call core.nat_double, (var k)));
                let s1 = (cong bi, bi, (lam [_z: bi] (call bin_pred, (var _z))), (call bin_neg, (call bin_succ, ntdk)),
                    (call bin_pred, (call bin_neg, ntdk)), (call bin_neg_succ, ntdk));
                let s2 = (cong bi, bi, (lam [_z: bi] (call bin_pred, (call bin_pred, (call bin_neg, (var _z))))), ntdk,
                    (call bin_double, ntk), (call nat_to_bin_double, (var k)));
                let s3 = (cong bi, bi, (lam [_z: bi] (call bin_pred, (call bin_pred, (var _z)))), (call bin_neg, (call bin_double, ntk)),
                    (call bin_double, (call bin_neg, ntk)), (call bin_neg_double, ntk));
                (trans_chain bi, (call bin_pred, (call bin_neg, (call bin_succ, ntdk))),
                    [(call bin_pred, (call bin_pred, (call bin_neg, ntdk))), s1],
                    [(call bin_pred, (call bin_pred, (call bin_neg, (call bin_double, ntk)))), s2],
                    [(call bin_pred, (call bin_pred, (call bin_double, (call bin_neg, ntk)))), s3],
                    [(call bin_double, (call bin_pred, (call bin_neg, ntk))), (call bin_pred_pred_double, (call bin_neg, ntk))])
            });
            (apply irec, motive, (lam [k: nat_type] (call nat_to_bin_double, (var k))), ns, (var x))
        })
    }?;

    // 8. int_to_bin_odd : Π(x : Int). Id BinInt (int_to_bin (int_odd x)) (bin_odd (int_to_bin x))
    let int_to_bin_odd = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (pi [x: (decl core.int)]
            (id bi, (call int_to_bin, (call core.int_odd, (var x))), (call bin_odd, (call int_to_bin, (var x)))))
        := (lam [x: int_type] {
            let motive = (lam [x_: int_type]
                (id bi, (call int_to_bin, (call core.int_odd, (var x_))), (call bin_odd, (call int_to_bin, (var x_)))));
            let nn = (lam [k: nat_type] {
                let ntk = (call nat_to_bin, (var k));
                let ntdk = (call nat_to_bin, (call core.nat_double, (var k)));
                (trans bi, (call bin_succ, ntdk), (call bin_succ, (call bin_double, ntk)), (call bin_odd, ntk),
                    (cong bi, bi, (lam [_z: bi] (call bin_succ, (var _z))), ntdk, (call bin_double, ntk),
                        (call nat_to_bin_double, (var k))),
                    (call bin_succ_double_eq_odd, ntk))
            });
            let ns = (lam [k: nat_type] {
                let ntk = (call nat_to_bin, (var k));
                let ntdk = (call nat_to_bin, (call core.nat_double, (var k)));
                let s1 = (cong bi, bi, (lam [_z: bi] (call bin_pred, (call bin_neg, (var _z)))), ntdk, (call bin_double, ntk),
                    (call nat_to_bin_double, (var k)));
                let s2 = (cong bi, bi, (lam [_z: bi] (call bin_pred, (var _z))), (call bin_neg, (call bin_double, ntk)),
                    (call bin_double, (call bin_neg, ntk)), (call bin_neg_double, ntk));
                (trans_chain bi, (call bin_pred, (call bin_neg, ntdk)),
                    [(call bin_pred, (call bin_neg, (call bin_double, ntk))), s1],
                    [(call bin_pred, (call bin_double, (call bin_neg, ntk))), s2],
                    [(call bin_odd, (call bin_pred, (call bin_neg, ntk))), (call bin_pred_double_eq_odd_pred, (call bin_neg, ntk))])
            });
            (apply irec, motive, nn, ns, (var x))
        })
    }?;

    // 9. int_to_bin_neg : Π(x : Int). Id BinInt (int_to_bin (int_neg x)) (bin_neg (int_to_bin x))
    let int_to_bin_neg = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: (decl core.int)]
            (id bi, (call int_to_bin, (call core.int_neg, (var x))), (call bin_neg, (call int_to_bin, (var x)))))
        := (lam [x: int_type] {
            let motive = (lam [x_: int_type]
                (id bi, (call int_to_bin, (call core.int_neg, (var x_))), (call bin_neg, (call int_to_bin, (var x_)))));
            let nn = (lam [k: nat_type] {
                let mn = (lam [k_: nat_type] {
                    let value_term = (call core.int_nonneg, (var k_));
                    (id bi, (call int_to_bin, (call core.int_neg, value_term)), (call bin_neg, (call int_to_bin, value_term)))
                });
                let succ_case = (lam [j: nat_type] {
                    let value_term = (call core.int_nonneg, (var j));
                    (lam [
                        _ih: (id bi, (call int_to_bin, (call core.int_neg, value_term)), (call bin_neg, (call int_to_bin, value_term))),
                    ] {
                        let ntj = (call nat_to_bin, (var j));
                        (sym bi, (call bin_neg, (call bin_succ, ntj)), (call bin_pred, (call bin_neg, ntj)), (call bin_neg_succ, ntj))
                    })
                });
                (apply nrec, mn, (refl bi, (decl bin_zero)), succ_case, (var k))
            });
            let ns = (lam [k: nat_type] {
                let ntk = (call nat_to_bin, (var k));
                let t0 = (call bin_neg, (call bin_pred, (call bin_neg, ntk)));
                let t2 = (call bin_succ, ntk);
                let s2 = (cong bi, bi, (lam [_z: bi] (call bin_succ, (var _z))), (call bin_neg, (call bin_neg, ntk)), ntk,
                    (call bin_neg_neg, ntk));
                (sym bi, t0, t2,
                    (trans bi, t0, (call bin_succ, (call bin_neg, (call bin_neg, ntk))), t2,
                        (call bin_neg_pred, (call bin_neg, ntk)), s2))
            });
            (apply irec, motive, nn, ns, (var x))
        })
    }?;

    // 10. int_to_bin_pos_to_int & int_to_bin_bin_to_int
    let int_to_bin_pos_to_int = define_term! { arena, declarations, |builder|
            let bi = (decl bin_int);
            let bin_pos_type = (decl bin_pos);
            let rec = (decl_level pos_rec, 0);
            (pi [a: (decl bin_pos)]
                (id bi, (call int_to_bin, (call pos_to_int, (var a))), (call bin_pos_ctor, (var a))))
            := (lam [a: bin_pos_type] {
                let step = (expr |builder: &Builder<'_>, odd: bool| kernel_term!(builder, {
        let int_op = (expr if odd { core.int_odd } else { core.int_double });
        let bin_op = (expr if odd { bin_odd } else { bin_double });
        let step_lem = (expr if odd {
                            int_to_bin_odd
                        } else {
                            int_to_bin_double
                        });
        let ctor = (expr if odd { pos_x1 } else { pos_x0 });
        (lam [
            x: bin_pos_type,
            ih: (id bi, (call int_to_bin, (call pos_to_int, (var x))), (call bin_pos_ctor, (var x))),
        ] {
            let px = (call pos_to_int, (var x));
            (trans bi, (call int_to_bin, (call int_op, px)), (call bin_op, (call int_to_bin, px)),
                (call bin_pos_ctor, (call ctor, (var x))), (call step_lem, px),
                (cong bi, bi, (lam [_z: bi] (call bin_op, (var _z))), (call int_to_bin, px), (call bin_pos_ctor, (var x)),
                    (var ih)))
        })
    }));
                (apply rec,
                    (lam [a_: bin_pos_type]
                        (id bi, (call int_to_bin, (call pos_to_int, (var a_))), (call bin_pos_ctor, (var a_)))),
                    (refl bi, (call bin_pos_ctor, (decl pos_one))), (expr step(builder, false)),
                    (expr step(builder, true)), (var a))
            })
        }?;

    let int_to_bin_bin_to_int = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        [z: bi]
        => (id bi, (call int_to_bin, (call bin_to_int, (var z))), (var z))
        := {
            let cn = (lam [a: bin_pos_type] {
                let pa = (call pos_to_int, (var a));
                let s2 = (cong bi, bi, (lam [_z: bi] (call bin_neg, (var _z))), (call int_to_bin, pa), (call bin_pos_ctor, (var a)),
                    (call int_to_bin_pos_to_int, (var a)));
                (trans bi, (call int_to_bin, (call core.int_neg, pa)), (call bin_neg, (call int_to_bin, pa)),
                    (call bin_neg_ctor, (var a)), (call int_to_bin_neg, pa), s2)
            });
            (apply rec, (lam [z_: bi] (id bi, (call int_to_bin, (call bin_to_int, (var z_))), (var z_))),
                (refl bi, (decl bin_zero)), (lam [a: bin_pos_type] (call int_to_bin_pos_to_int, (var a))), cn,
                (var z))
        }
    }?;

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
