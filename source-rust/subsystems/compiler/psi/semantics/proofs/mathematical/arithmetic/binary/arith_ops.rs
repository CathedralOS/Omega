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
    let pos_succ = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl bin_pos))
        := (lam [x: bin_pos_type] {
            let lambda_term_0 = (lam [a: bin_pos_type, _ih: bin_pos_type] (call pos_x1, (var a)));
            let cx1 = (lam [_a: bin_pos_type, ih: bin_pos_type] (call pos_x0, (var ih)));
            (apply rec, (lam [_: bin_pos_type] bin_pos_type), (call pos_x0, (decl pos_one)), lambda_term_0, cx1, (var x))
        })
    }?;

    // 2. pos_pred_double : BinPos -> BinPos  (computes 2*x - 1)
    //    pred_double POne = POne
    //    pred_double (PX0 a) = PX1 (pred_double a)
    //    pred_double (PX1 a) = PX1 (PX0 a)
    let pos_pred_double = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl bin_pos))
        := (lam [x: bin_pos_type] {
            let lambda_term_0 = (lam [_a: bin_pos_type, ih: bin_pos_type] (call pos_x1, (var ih)));
            let cx1 = (lam [a: bin_pos_type, _ih: bin_pos_type] (call pos_x1, (call pos_x0, (var a))));
            (apply rec, (lam [_: bin_pos_type] bin_pos_type), (decl pos_one), lambda_term_0, cx1, (var x))
        })
    }?;

    // 3. pos_pred_int : BinPos -> BinInt  (computes x - 1)
    let pos_pred_int = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let bi = (decl bin_int);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl bin_int))
        := (lam [x: bin_pos_type] {
            let lambda_term_0 = (lam [a: bin_pos_type, _ih: bi] (call bin_pos_ctor, (call pos_pred_double, (var a))));
            let cx1 = (lam [a: bin_pos_type, _ih: bi] (call bin_pos_ctor, (call pos_x0, (var a))));
            (apply rec, (lam [_: bin_pos_type] bi), (decl bin_zero), lambda_term_0, cx1, (var x))
        })
    }?;

    // 4. pos_add_pair : BinPos -> Σ(_ : BinPos -> BinPos). (BinPos -> BinPos)
    //    Single structural pass returning `(λy. x + y, λy. x + y + 1)` — strictly O(bits)!
    let pos_add_pair = define_term! { arena, declarations,
        {
            let bin_pos_type = (decl bin_pos);
            let pos_endomorphism = (arrow bin_pos_type, bin_pos_type);
            (arrow bin_pos_type, (sigma [_: pos_endomorphism] pos_endomorphism))
        }
        := {
            let bin_pos_type = (decl bin_pos);
            let pos_endomorphism = (arrow bin_pos_type, bin_pos_type);
            let pair_type = (sigma [_: pos_endomorphism] pos_endomorphism);
            let rec = (decl_level pos_rec, 0);
            let motive = (lam [_: bin_pos_type] pair_type);
            let my = (lam [_: bin_pos_type] bin_pos_type);
            let c1_carry = (lam [y: bin_pos_type]
                (apply rec, my, (call pos_x1, (decl pos_one)),
                    (lam [b: bin_pos_type, _ih: bin_pos_type] (call pos_x0, (call pos_succ, (var b)))),
                    (lam [b: bin_pos_type, _ih: bin_pos_type] (call pos_x1, (call pos_succ, (var b)))), (var y)));
            let c1 = (ascribe pair_type, (pair (lam [y: bin_pos_type] (call pos_succ, (var y))), c1_carry));
            let lambda_term_0 = (lam [a: bin_pos_type, ih: pair_type] {
                let add_a = (lam [y: bin_pos_type] {
                    let add_ih = (fst (var ih));
                    (apply rec, my, (call pos_x1, (var a)),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x0, (apply (shift add_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x1, (apply (shift add_ih, 0, 2), (var b)))),
                        (var y))
                });
                let carry_a = (lam [y: bin_pos_type] {
                    let add_ih = (fst (var ih));
                    let car_ih = (snd (var ih));
                    (apply rec, my, (call pos_x0, (call pos_succ, (var a))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x1, (apply (shift add_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x0, (apply (shift car_ih, 0, 2), (var b)))),
                        (var y))
                });
                (ascribe pair_type, (pair add_a, carry_a))
            });
            let cx1 = (lam [a: bin_pos_type, ih: pair_type] {
                let add_a = (lam [y: bin_pos_type] {
                    let add_ih = (fst (var ih));
                    let car_ih = (snd (var ih));
                    (apply rec, my, (call pos_x0, (call pos_succ, (var a))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x1, (apply (shift add_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x0, (apply (shift car_ih, 0, 2), (var b)))),
                        (var y))
                });
                let carry_a = (lam [y: bin_pos_type] {
                    let car_ih = (snd (var ih));
                    (apply rec, my, (call pos_x1, (call pos_succ, (var a))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x0, (apply (shift car_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bin_pos_type]
                            (call pos_x1, (apply (shift car_ih, 0, 2), (var b)))),
                        (var y))
                });
                (ascribe pair_type, (pair add_a, carry_a))
            });
            (lam [x: bin_pos_type] (apply rec, motive, c1, lambda_term_0, cx1, (var x)))
        }
    }?;

    let pos_add = define_theorem! { arena, declarations,
        [x: (decl bin_pos)]
        => (arrow (decl bin_pos), (decl bin_pos))
        := (fst (call pos_add_pair, (var x)))
    }?;
    let pos_add_carry = define_theorem! { arena, declarations,
        [x: (decl bin_pos)]
        => (arrow (decl bin_pos), (decl bin_pos))
        := (snd (call pos_add_pair, (var x)))
    }?;

    // 5. bin_double, bin_odd, bin_succ, bin_pred
    let bin_double = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (decl bin_zero),
                (lam [a: bin_pos_type] (call bin_pos_ctor, (call pos_x0, (var a)))),
                (lam [a: bin_pos_type] (call bin_neg_ctor, (call pos_x0, (var a)))), (var x)))
    }?;

    // bin_odd x = 2*x + 1:
    //   BZero => BPos POne
    //   BPos a => BPos (PX1 a)
    //   BNeg a => BNeg (pos_pred_double a)  (since 2*(-a) + 1 = -(2*a - 1)!)
    let bin_odd = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (call bin_pos_ctor, (decl pos_one)),
                (lam [a: bin_pos_type] (call bin_pos_ctor, (call pos_x1, (var a)))),
                (lam [a: bin_pos_type] (call bin_neg_ctor, (call pos_pred_double, (var a)))), (var x)))
    }?;

    // bin_odd_minus1 x = 2*x - 1:
    //   BZero => BNeg POne
    //   BPos a => BPos (pos_pred_double a)
    //   BNeg a => BNeg (PX1 a)
    let bin_odd_minus1 = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (call bin_neg_ctor, (decl pos_one)),
                (lam [a: bin_pos_type] (call bin_pos_ctor, (call pos_pred_double, (var a)))),
                (lam [a: bin_pos_type] (call bin_neg_ctor, (call pos_x1, (var a)))), (var x)))
    }?;

    let bin_succ = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (call bin_pos_ctor, (decl pos_one)),
                (lam [a: bin_pos_type] (call bin_pos_ctor, (call pos_succ, (var a)))),
                (lam [a: bin_pos_type] (call ops.bin_neg, (call pos_pred_int, (var a)))), (var x)))
    }?;

    let bin_pred = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (call bin_neg_ctor, (decl pos_one)),
                (lam [a: bin_pos_type] (call pos_pred_int, (var a))),
                (lam [a: bin_pos_type] (call bin_neg_ctor, (call pos_succ, (var a)))), (var x)))
    }?;

    // 6. pos_sub_pair : BinPos -> Σ(_ : BinPos -> BinInt). (BinPos -> BinInt)
    //    Single structural pass returning `(λy. x - y, λy. x - y - 1)` — strictly O(bits)!
    let pos_sub_pair = define_term! { arena, declarations,
        {
            let pos_to_bin_int_fn = (arrow (decl bin_pos), (decl bin_int));
            (arrow (decl bin_pos), (sigma [_: pos_to_bin_int_fn] pos_to_bin_int_fn))
        }
        := {
            let bin_pos_type = (decl bin_pos);
            let bi = (decl bin_int);
            let pos_to_bin_int_fn = (arrow bin_pos_type, bi);
            let pair_type = (sigma [_: pos_to_bin_int_fn] pos_to_bin_int_fn);
            let rec = (decl_level pos_rec, 0);
            let motive = (lam [_: bin_pos_type] pair_type);
            let my = (lam [_: bin_pos_type] bi);
            let c1 = (ascribe pair_type,
                (pair (lam [y: bin_pos_type] (call ops.bin_neg, (call pos_pred_int, (var y)))),
                    (lam [y: bin_pos_type] (call bin_neg_ctor, (var y)))));
            let lambda_term_0 = (lam [a: bin_pos_type, ih: pair_type] {
                let sub_a = (lam [y: bin_pos_type] {
                    let sub_ih = (fst (var ih));
                    (apply rec, my, (call bin_pos_ctor, (call pos_pred_double, (var a))),
                        (lam [b: bin_pos_type, _: bi] (call bin_double, (apply (shift sub_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bi]
                            (call bin_odd_minus1, (apply (shift sub_ih, 0, 2), (var b)))),
                        (var y))
                });
                let subm1_a = (lam [y: bin_pos_type] {
                    let sub_ih = (fst (var ih));
                    let subm1_ih = (snd (var ih));
                    (apply rec, my, (call bin_double, (call pos_pred_int, (var a))),
                        (lam [b: bin_pos_type, _: bi]
                            (call bin_odd_minus1, (apply (shift sub_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bi]
                            (call bin_double, (apply (shift subm1_ih, 0, 2), (var b)))),
                        (var y))
                });
                (ascribe pair_type, (pair sub_a, subm1_a))
            });
            let cx1 = (lam [a: bin_pos_type, ih: pair_type] {
                let sub_a = (lam [y: bin_pos_type] {
                    let sub_ih = (fst (var ih));
                    (apply rec, my, (call bin_pos_ctor, (call pos_x0, (var a))),
                        (lam [b: bin_pos_type, _: bi] (call bin_odd, (apply (shift sub_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bi] (call bin_double, (apply (shift sub_ih, 0, 2), (var b)))),
                        (var y))
                });
                let subm1_a = (lam [y: bin_pos_type] {
                    let sub_ih = (fst (var ih));
                    (apply rec, my, (call bin_pos_ctor, (call pos_pred_double, (var a))),
                        (lam [b: bin_pos_type, _: bi] (call bin_double, (apply (shift sub_ih, 0, 2), (var b)))),
                        (lam [b: bin_pos_type, _: bi]
                            (call bin_odd_minus1, (apply (shift sub_ih, 0, 2), (var b)))),
                        (var y))
                });
                (ascribe pair_type, (pair sub_a, subm1_a))
            });
            (lam [x: bin_pos_type] (apply rec, motive, c1, lambda_term_0, cx1, (var x)))
        }
    }?;

    let pos_sub_int = define_theorem! { arena, declarations,
        [x: (decl bin_pos)]
        => (arrow (decl bin_pos), (decl bin_int))
        := (fst (call pos_sub_pair, (var x)))
    }?;

    let pos_sub_pos = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let bi = (decl bin_int);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_pos), (decl bin_pos), (decl bin_pos))
        := (lam [x: bin_pos_type, y: bin_pos_type]
            (apply rec, (lam [_: bi] bin_pos_type), (decl pos_one), (lam [d: bin_pos_type] (var d)),
                (lam [_: bin_pos_type] (decl pos_one)), (call pos_sub_int, (var x), (var y))))
    }?;

    // 7. bin_add, bin_sub : BinInt -> BinInt -> BinInt
    let bin_add = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int), (decl bin_int))
        := {
            let mx = (lam [_: bi] (arrow bi, bi));
            let my = (lam [_: bi] bi);
            let cz = (lam [y: bi] (var y));
            let cp = (lam [a: bin_pos_type, y: bi]
                (apply rec, my, (call bin_pos_ctor, (var a)),
                    (lam [b: bin_pos_type] (call bin_pos_ctor, (call pos_add, (var a), (var b)))),
                    (lam [b: bin_pos_type] (call pos_sub_int, (var a), (var b))), (var y)));
            let cn = (lam [a: bin_pos_type, y: bi]
                (apply rec, my, (call bin_neg_ctor, (var a)), (lam [b: bin_pos_type] (call pos_sub_int, (var b), (var a))),
                    (lam [b: bin_pos_type] (call bin_neg_ctor, (call pos_add, (var a), (var b)))), (var y)));
            (lam [x: bi] (apply rec, mx, cz, cp, cn, (var x)))
        }
    }?;

    let bin_sub = define_term! { arena, declarations,
        let bi = (decl bin_int);
        (arrow (decl bin_int), (decl bin_int), (decl bin_int))
        := (lam [x: bi, y: bi] (call bin_add, (var x), (call ops.bin_neg, (var y))))
    }?;

    // 8. pos_mul : BinPos -> BinPos -> BinPos
    let pos_mul = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl bin_pos), (decl bin_pos))
        := (lam [x: bin_pos_type, y: bin_pos_type] {
            let lambda_term_0 = (lam [_a: bin_pos_type, ih: bin_pos_type] (call pos_x0, (var ih)));
            let cx1 = (lam [_a: bin_pos_type, ih: bin_pos_type] (call pos_add, (var y), (call pos_x0, (var ih))));
            (apply rec, (lam [_: bin_pos_type] bin_pos_type), (var y), lambda_term_0, cx1, (var x))
        })
    }?;

    // 9. bin_mul : BinInt -> BinInt -> BinInt
    let bin_mul = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int), (decl bin_int))
        := {
            let mx = (lam [_: bi] (arrow bi, bi));
            let my = (lam [_: bi] bi);
            let cz = (lam [_y: bi] (decl bin_zero));
            let cp = (lam [a: bin_pos_type, y: bi]
                (apply rec, my, (decl bin_zero), (lam [b: bin_pos_type] (call bin_pos_ctor, (call pos_mul, (var a), (var b)))),
                    (lam [b: bin_pos_type] (call bin_neg_ctor, (call pos_mul, (var a), (var b)))), (var y)));
            let cn = (lam [a: bin_pos_type, y: bi]
                (apply rec, my, (decl bin_zero), (lam [b: bin_pos_type] (call bin_neg_ctor, (call pos_mul, (var a), (var b)))),
                    (lam [b: bin_pos_type] (call bin_pos_ctor, (call pos_mul, (var a), (var b)))), (var y)));
            (lam [x: bi] (apply rec, mx, cz, cp, cn, (var x)))
        }
    }?;

    // 10. pos_subm1 : BinPos -> BinPos -> BinInt  (projection of pos_sub_pair)
    let pos_subm1 = define_theorem! { arena, declarations,
        [x: (decl bin_pos)]
        => (arrow (decl bin_pos), (decl bin_int))
        := (snd (call pos_sub_pair, (var x)))
    }?;

    // 11. pos_pred_double_succ : Π(x : BinPos). Id BinPos (pos_pred_double (pos_succ x)) (PX1 x)
    let pos_pred_double_succ = define_theorem! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        [x: bin_pos_type]
        => (id bin_pos_type, (call pos_pred_double, (call pos_succ, (var x))), (call pos_x1, (var x)))
        := {
            let lambda_term_0 = (lam [a: bin_pos_type] {
                let xa = (call pos_x0, (var a));
                (lam [
                    _ih: (id bin_pos_type, (call pos_pred_double, (call pos_succ, (var a))), (call pos_x1, (var a))),
                ]
                    (refl bin_pos_type, (call pos_x1, (shift xa, 0, 1))))
            });
            let cx1 = (lam [
                a: bin_pos_type,
                ih: (id bin_pos_type, (call pos_pred_double, (call pos_succ, (var a))), (call pos_x1, (var a))),
            ]
                (cong bin_pos_type, bin_pos_type, (lam [_z: bin_pos_type] (call pos_x1, (var _z))),
                    (call pos_pred_double, (call pos_succ, (var a))), (call pos_x1, (var a)), (var ih)));
            (apply rec,
                (lam [x_: bin_pos_type]
                    (id bin_pos_type, (call pos_pred_double, (call pos_succ, (var x_))), (call pos_x1, (var x_)))),
                (refl bin_pos_type, (call pos_x1, (decl pos_one))), lambda_term_0, cx1, (var x))
        }
    }?;

    // 12. pos_pred_int_succ : Π(x : BinPos). Id BinInt (pos_pred_int (pos_succ x)) (BPos x)
    let pos_pred_int_succ = define_term! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        (pi [x: (decl bin_pos)]
            (id bi, (call pos_pred_int, (call pos_succ, (var x))), (call bin_pos_ctor, (var x))))
        := (lam [x: bin_pos_type] {
            let motive = (lam [x_: bin_pos_type]
                (id bi, (call pos_pred_int, (call pos_succ, (var x_))), (call bin_pos_ctor, (var x_))));
            (expr pos_case(
                    builder,
                    ops,
                    motive,
                    kernel_term!(builder, (var x)),
                    |builder| kernel_term!(builder, (refl bi, (call bin_pos_ctor, (decl pos_one)))),
                    |builder, left_term| {
                        kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x0, left_term))))
                    },
                    |builder, left_term| {
                        let branch_fn = kernel_term!(builder, (lam [_z: bin_pos_type] (call bin_pos_ctor, (var _z))));
                        kernel_term!(builder, (cong bin_pos_type, bi, branch_fn, (call pos_pred_double, (call pos_succ, left_term)), (call pos_x1, left_term),
    (call pos_pred_double_succ, left_term)))
                    },
                ))
        })
    }?;

    // 13. pos_sub_self : Π(x : BinPos). Id BinInt (pos_sub_int x x) BZero
    let pos_sub_self = define_term! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        (pi [x: (decl bin_pos)] (id bi, (call pos_sub_int, (var x), (var x)), (decl bin_zero)))
        := (lam [x: bin_pos_type] {
            let step = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [a: bin_pos_type, ih: (id bi, (call pos_sub_int, (var a), (var a)), (decl bin_zero))]
    (cong bi, bi, (lam [_z: bi] (call bin_double, (var _z))), (call pos_sub_int, (var a), (var a)), (decl bin_zero),
        (var ih)))));
            (apply rec, (lam [x_: bin_pos_type] (id bi, (call pos_sub_int, (var x_), (var x_)), (decl bin_zero))),
                (refl bi, (decl bin_zero)), (expr step(builder)), (expr step(builder)), (var x))
        })
    }?;

    // 14. pos_sub_succ_self : Π(x : BinPos). Id BinInt (pos_sub_int (pos_succ x) x) (BPos POne)
    let pos_sub_succ_self = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        let one = (call bin_pos_ctor, (decl pos_one));
        (pi [x: (decl bin_pos)]
            (id bi, (call pos_sub_int, (call pos_succ, (var x)), (var x)), (call bin_pos_ctor, (decl pos_one))))
        := (lam [x: bin_pos_type] {
            let lambda_term_0 = (lam [a: bin_pos_type, _ih: (id bi, (call pos_sub_int, (call pos_succ, (var a)), (var a)), one)]
                (cong bi, bi, (lam [_z: bi] (call bin_odd, (var _z))), (call pos_sub_int, (var a), (var a)), (decl bin_zero),
                    (call pos_sub_self, (var a))));
            let cx1 = (lam [a: bin_pos_type, ih: (id bi, (call pos_sub_int, (call pos_succ, (var a)), (var a)), one)]
                (cong bi, bi, (lam [_z: bi] (call bin_odd_minus1, (var _z))),
                    (call pos_sub_int, (call pos_succ, (var a)), (var a)), one, (var ih)));
            (apply rec, (lam [x_: bin_pos_type] (id bi, (call pos_sub_int, (call pos_succ, (var x_)), (var x_)), one)),
                (refl bi, one), lambda_term_0, cx1, (var x))
        })
    }?;

    // 15. pos_sub_add_triple :
    //     Π(a b : BinPos).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add a b) b) (BPos a)).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add_carry a b) b) (BPos (pos_succ a))).
    //         Id BinInt (pos_subm1 (pos_add_carry a b) b) (BPos a)
    let pos_sub_add_triple = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let bi = (decl bin_int);
            let rec = (decl_level pos_rec, 0);
            (pi [a: bin_pos_type, b: bin_pos_type] {
                let e2 = (id bi, (call pos_sub_int, (call pos_add_carry, (var a), (var b)), (var b)),
                    (call bin_pos_ctor, (call pos_succ, (var a))));
                let e3 = (id bi, (call pos_subm1, (call pos_add_carry, (var a), (var b)), (var b)), (call bin_pos_ctor, (var a)));
                (sigma [
                    _1: (id bi, (call pos_sub_int, (call pos_add, (var a), (var b)), (var b)), (call bin_pos_ctor, (var a))),
                    _2: (shift e2, 0, 1),
                ]
                    (shift e3, 0, 2))
            })
            := {
                let triple_ty = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| kernel_term!(builder, {
        let e2 = (id bi, (call pos_sub_int, (call pos_add_carry, left_term, bv), bv),
            (call bin_pos_ctor, (call pos_succ, left_term)));
        let e3 = (id bi, (call pos_subm1, (call pos_add_carry, left_term, bv), bv), (call bin_pos_ctor, left_term));
        (sigma [
            _1: (id bi, (call pos_sub_int, (call pos_add, left_term, bv), bv), (call bin_pos_ctor, left_term)),
            _2: (shift e2, 0, 1),
        ]
            (shift e3, 0, 2))
    }));
                let pack = (expr |builder: &Builder<'_>,
                            left_term: TermHandle,
                            bv: TermHandle,
                            p1: TermHandle,
                            p2: TermHandle,
                            p3: TermHandle| kernel_term!(builder, {
        let triple_type = (expr triple_ty(builder, left_term, bv));
        let e3 = (id bi, (call pos_subm1, (call pos_add_carry, left_term, bv), bv), (call bin_pos_ctor, left_term));
        let inner_type = (sigma [
            _2: (id bi, (call pos_sub_int, (call pos_add_carry, left_term, bv), bv),
                (call bin_pos_ctor, (call pos_succ, left_term))),
        ]
            (shift e3, 0, 1));
        (ascribe triple_type, (pair p1, (ascribe inner_type, (pair p2, p3))))
    }));
                let odd_m1_from = (expr |builder: &Builder<'_>, lhs: TermHandle, left_term: TermHandle, eq: TermHandle| kernel_term!(builder, {
        let congruence_proof_2 = (cong bin_pos_type, bi, (lam [_z: bin_pos_type] (call bin_pos_ctor, (var _z))),
            (call pos_pred_double, (call pos_succ, left_term)), (call pos_x1, left_term),
            (call pos_pred_double_succ, left_term));
        (trans bi, (call bin_odd_minus1, lhs), (call bin_pos_ctor, (call pos_pred_double, (call pos_succ, left_term))),
            (call bin_pos_ctor, (call pos_x1, left_term)),
            (cong bi, bi, (lam [_z: bi] (call bin_odd_minus1, (var _z))), lhs,
                (call bin_pos_ctor, (call pos_succ, left_term)), eq),
            congruence_proof_2)
    }));
                let motive_a = (lam [a_: bin_pos_type]
                    (pi [b: bin_pos_type]
                        (expr triple_ty(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (var b))))));
                let c1 = (lam [b: bin_pos_type] {
                    let mb = (lam [b_: bin_pos_type]
                        (expr triple_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (var b_)))));
                    let one = (decl pos_one);
                    (expr pos_case(
                        builder,
                        ops,
                        mb,
                        kernel_term!(builder, (var b)),
                        // b = POne: all 3 are Refl!
                        |builder| {
                            pack(
                                builder,
                                one,
                                one,
                                kernel_term!(builder, (refl bi, (call bin_pos_ctor, one))),
                                kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x0, one)))),
                                kernel_term!(builder, (refl bi, (call bin_pos_ctor, one))),
                            )
                        },
                        // b = PX0 b':
                        //   e1: sub (succ (X0 b')) (X0 b') = BPos 1  (pos_sub_succ_self)
                        //   e2: sub (X0 (succ b')) (X0 b') = double (sub (succ b') b') = double (BPos 1) = BPos (X0 1)
                        //   e3: subm1 (X0 (succ b')) (X0 b') = odd_m1 (sub (succ b') b') = odd_m1 (BPos 1) = BPos 1
                        |builder, b0| {
                            let xb = kernel_term!(builder, (call pos_x0, b0));
                            let p1 = kernel_term!(builder, (call pos_sub_succ_self, xb));
                            let sub_cancel_proof = kernel_term!(builder, (call pos_sub_succ_self, b0));
                            let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                            let p2 = kernel_term!(builder, (cong bi, bi, fd, (call pos_sub_int, (call pos_succ, b0), b0), (call bin_pos_ctor, one), sub_cancel_proof));
                            let fm = kernel_term!(builder, (lam [_z: bi] (call bin_odd_minus1, (var _z))));
                            let p3 = kernel_term!(builder, (cong bi, bi, fm, (call pos_sub_int, (call pos_succ, b0), b0), (call bin_pos_ctor, one), sub_cancel_proof));
                            pack(builder, one, xb, p1, p2, p3)
                        },
                        // b = PX1 b':
                        //   e1: sub (succ (X1 b')) (X1 b') = BPos 1
                        //   e2: sub (X1 (succ b')) (X1 b') = double (sub (succ b') b') = BPos (X0 1)
                        //   e3: subm1 (X1 (succ b')) (X1 b') = odd_m1 (sub (succ b') b') = BPos 1
                        |builder, b1| {
                            let xb = kernel_term!(builder, (call pos_x1, b1));
                            let p1 = kernel_term!(builder, (call pos_sub_succ_self, xb));
                            let sub_cancel_proof = kernel_term!(builder, (call pos_sub_succ_self, b1));
                            let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                            let p2 = kernel_term!(builder, (cong bi, bi, fd, (call pos_sub_int, (call pos_succ, b1), b1), (call bin_pos_ctor, one), sub_cancel_proof));
                            let fm = kernel_term!(builder, (lam [_z: bi] (call bin_odd_minus1, (var _z))));
                            let p3 = kernel_term!(builder, (cong bi, bi, fm, (call pos_sub_int, (call pos_succ, b1), b1), (call bin_pos_ctor, one), sub_cancel_proof));
                            pack(builder, one, xb, p1, p2, p3)
                        },
                    ))
                });
                let lambda_term_0 = (lam ["a'": bin_pos_type] {
                    let ih_ty = (pi [b: bin_pos_type]
                        (expr triple_ty(builder, kernel_term!(builder, (var "a'")), kernel_term!(builder, (var b)))));
                    (lam [ih: ih_ty, b: bin_pos_type] {
                        let xa = (call pos_x0, (var "a'"));
                        let mb = (lam [b_: bin_pos_type]
                            (expr triple_ty(builder, kernel_term!(builder, (shift xa, 0, 1)), kernel_term!(builder, (var b_)))));
                        (expr pos_case(
                                builder,
                                ops,
                                mb,
                                kernel_term!(builder, (var b)),
                                // b = POne
                                |builder| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x0, left_term));
                                    let p1 = kernel_term!(builder, (refl bi, (call bin_pos_ctor, xa)));
                                    let wrap_pos_fn = kernel_term!(builder, (lam [_z: bin_pos_type] (call bin_pos_ctor, (var _z))));
                                    let p2 = kernel_term!(builder, (cong bin_pos_type, bi, wrap_pos_fn, (call pos_pred_double, (call pos_succ, left_term)),
        (call pos_x1, left_term), (call pos_pred_double_succ, left_term)));
                                    let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                                    let p3 = kernel_term!(builder, (cong bi, bi, fd, (call pos_pred_int, (call pos_succ, left_term)), (call bin_pos_ctor, left_term),
        (call pos_pred_int_succ, left_term)));
                                    pack(builder, xa, kernel_term!(builder, (decl pos_one)), p1, p2, p3)
                                },
                                // b = PX0 b'
                                |builder, b0| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x0, left_term));
                                    let xb = kernel_term!(builder, (call pos_x0, b0));
                                    let ih_b = kernel_term!(builder, (apply (var ih), b0));
                                    let e1 = kernel_term!(builder, (fst ih_b));
                                    let lhs1 = kernel_term!(builder, (call pos_sub_int, (call pos_add, left_term, b0), b0));
                                    let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                                    let fo = kernel_term!(builder, (lam [_z: bi] (call bin_odd, (var _z))));
                                    let p1 = kernel_term!(builder, (cong bi, bi, fd, lhs1, (call bin_pos_ctor, left_term), e1));
                                    let p2 = kernel_term!(builder, (cong bi, bi, fo, lhs1, (call bin_pos_ctor, left_term), e1));
                                    pack(builder, xa, xb, p1, p2, p1)
                                },
                                // b = PX1 b'
                                |builder, b1| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x0, left_term));
                                    let xb = kernel_term!(builder, (call pos_x1, b1));
                                    let ih_b = kernel_term!(builder, (apply (var ih), b1));
                                    let e1 = kernel_term!(builder, (fst ih_b));
                                    let e2 = kernel_term!(builder, (fst (snd ih_b)));
                                    let e3 = kernel_term!(builder, (snd (snd ih_b)));
                                    let lhs1 = kernel_term!(builder, (call pos_sub_int, (call pos_add, left_term, b1), b1));
                                    let lhs2 = kernel_term!(builder, (call pos_sub_int, (call pos_add_carry, left_term, b1), b1));
                                    let lhs3 = kernel_term!(builder, (call pos_subm1, (call pos_add_carry, left_term, b1), b1));
                                    let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                                    let p1 = kernel_term!(builder, (cong bi, bi, fd, lhs1, (call bin_pos_ctor, left_term), e1));
                                    let p2 = odd_m1_from(builder, lhs2, left_term, e2);
                                    let p3 = kernel_term!(builder, (cong bi, bi, fd, lhs3, (call bin_pos_ctor, left_term), e3));
                                    pack(builder, xa, xb, p1, p2, p3)
                                },
                            ))
                    })
                });
                let cx1 = (lam ["a'": bin_pos_type] {
                    let ih_ty = (pi [b: bin_pos_type]
                        (expr triple_ty(builder, kernel_term!(builder, (var "a'")), kernel_term!(builder, (var b)))));
                    (lam [ih: ih_ty, b: bin_pos_type] {
                        let xa = (call pos_x1, (var "a'"));
                        let mb = (lam [b_: bin_pos_type]
                            (expr triple_ty(builder, kernel_term!(builder, (shift xa, 0, 1)), kernel_term!(builder, (var b_)))));
                        (expr pos_case(
                                builder,
                                ops,
                                mb,
                                kernel_term!(builder, (var b)),
                                // b = POne
                                |builder| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x1, left_term));
                                    let wrap_pos_fn = kernel_term!(builder, (lam [_z: bin_pos_type] (call bin_pos_ctor, (var _z))));
                                    let p1 = kernel_term!(builder, (cong bin_pos_type, bi, wrap_pos_fn, (call pos_pred_double, (call pos_succ, left_term)), xa,
        (call pos_pred_double_succ, left_term)));
                                    let p2 = kernel_term!(builder, (refl bi, (call bin_pos_ctor, (call pos_x0, (call pos_succ, left_term)))));
                                    pack(builder, xa, kernel_term!(builder, (decl pos_one)), p1, p2, p1)
                                },
                                // b = PX0 b'
                                |builder, b0| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x1, left_term));
                                    let xb = kernel_term!(builder, (call pos_x0, b0));
                                    let ih_b = kernel_term!(builder, (apply (var ih), b0));
                                    let e1 = kernel_term!(builder, (fst ih_b));
                                    let e2 = kernel_term!(builder, (fst (snd ih_b)));
                                    let lhs1 = kernel_term!(builder, (call pos_sub_int, (call pos_add, left_term, b0), b0));
                                    let lhs2 = kernel_term!(builder, (call pos_sub_int, (call pos_add_carry, left_term, b0), b0));
                                    let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                                    let fo = kernel_term!(builder, (lam [_z: bi] (call bin_odd, (var _z))));
                                    let p1 = kernel_term!(builder, (cong bi, bi, fo, lhs1, (call bin_pos_ctor, left_term), e1));
                                    let p2 = kernel_term!(builder, (cong bi, bi, fd, lhs2, (call bin_pos_ctor, (call pos_succ, left_term)), e2));
                                    let p3 = odd_m1_from(builder, lhs2, left_term, e2);
                                    pack(builder, xa, xb, p1, p2, p3)
                                },
                                // b = PX1 b'
                                |builder, b1| {
                                    let left_term = kernel_term!(builder, (var "a'"));
                                    let xa = kernel_term!(builder, (call pos_x1, left_term));
                                    let xb = kernel_term!(builder, (call pos_x1, b1));
                                    let ih_b = kernel_term!(builder, (apply (var ih), b1));
                                    let e2 = kernel_term!(builder, (fst (snd ih_b)));
                                    let lhs2 = kernel_term!(builder, (call pos_sub_int, (call pos_add_carry, left_term, b1), b1));
                                    let fd = kernel_term!(builder, (lam [_z: bi] (call bin_double, (var _z))));
                                    let p1 = odd_m1_from(builder, lhs2, left_term, e2);
                                    let p2 = kernel_term!(builder, (cong bi, bi, fd, lhs2, (call bin_pos_ctor, (call pos_succ, left_term)), e2));
                                    pack(builder, xa, xb, p1, p2, p1)
                                },
                            ))
                    })
                });
                (lam [a: bin_pos_type] (apply rec, motive_a, c1, lambda_term_0, cx1, (var a)))
            }
        }?;

    // 16. pos_sub_add_cancel : Π(a b : BinPos). Id BinPos (pos_sub_pos (pos_add a b) b) a
    let pos_sub_add_cancel = define_theorem! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let bi = (decl bin_int);
        let bi_rec = (decl_level bin_int_rec, 0);
        [a: bin_pos_type, b: bin_pos_type]
        => (id bin_pos_type, (call pos_sub_pos, (call pos_add, (var a), (var b)), (var b)), (var a))
        := {
            let branch_fn = (lam [_z: bi]
                (apply bi_rec, (lam [_: bi] bin_pos_type), (decl pos_one), (lam [d: bin_pos_type] (var d)),
                    (lam [_: bin_pos_type] (decl pos_one)), (var _z)));
            (cong bi, bin_pos_type, branch_fn, (call pos_sub_int, (call pos_add, (var a), (var b)), (var b)),
                (call bin_pos_ctor, (var a)), (fst (call pos_sub_add_triple, (var a), (var b))))
        }
    }?;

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
