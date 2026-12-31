// Emits `int_clamp_nonneg`, `int_clamp_range`, and their order, identity, and
// monotonicity theorems (`IntegerClampLaws`).

use super::*;

pub(super) fn emit_clamp_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerClampLaws> {
    // 1. int_clamp_nonneg : Int -> Int
    //    int_clamp_nonneg (NonNeg n) = NonNeg n
    //    int_clamp_nonneg (NegSucc _) = int_zero
    let int_clamp_nonneg = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (arrow (decl core.int), (decl core.int))
        := {
            let motive = (lam [_: int_type] int_type);
            let nonneg = (lam [k: (decl core.nat)] (call core.int_nonneg, (var k)));
            let negsucc = (lam [_k: (decl core.nat)] (decl core.int_zero));
            (lam [x: int_type] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 2. int_clamp_nonneg_nonneg : Π(x : Int). int_le int_zero (int_clamp_nonneg x)
    let int_clamp_nonneg_nonneg = define_term! { arena, declarations,
        let irec = (decl_level core.int_rec, 0);
        (pi [x: (decl core.int)] (call core.int_le, (decl core.int_zero), (call int_clamp_nonneg, (var x))))
        := {
            let motive = (lam [x: (decl core.int)]
                (call core.int_le, (decl core.int_zero), (call int_clamp_nonneg, (var x))));
            let nonneg = (lam [k: (decl core.nat)] {
                let nk = (call core.int_nonneg, (var k));
                (ascribe (call core.int_le, (decl core.int_zero), nk), (pair (var k), (call order_laws.int_add_zero_left, nk)))
            });
            let negsucc = (lam [_k: (decl core.nat)] (call order_laws.int_le_refl, (decl core.int_zero)));
            (lam [x: (decl core.int)] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 3. int_clamp_nonneg_of_nonneg : Π(x : Int). int_le int_zero x -> Id Int (int_clamp_nonneg x) x
    let int_clamp_nonneg_of_nonneg = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec0 = (decl_level core.int_rec, 0);
        let irec1 = (decl_level core.int_rec, 1);
        (pi [x: int_type]
            (arrow (call core.int_le, (decl core.int_zero), (var x)),
                (id int_type, (call int_clamp_nonneg, (var x)), (var x))))
        := {
            let motive = (lam [x: int_type]
                (arrow (call core.int_le, (decl core.int_zero), (var x)),
                    (id int_type, (call int_clamp_nonneg, (var x)), (var x))));
            let nonneg = (lam [k: nat_type, _h: (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (var k)))]
                (refl int_type, (call core.int_nonneg, (var k))));
            let negsucc = (lam [k: nat_type, h: (call core.int_le, (decl core.int_zero), (call core.int_negsucc, (var k)))] {
                let nk = (call core.int_negsucc, (var k));
                let int_zero_term = (decl core.int_zero);
                let nd = (call core.int_nonneg, (fst (var h)));
                let z_plus_nd = (call core.int_add, int_zero_term, nd);
                let box_empty = (boxed (empty));
                let disc_motive = (lam [_: int_type] (type_sort 0));
                let disc_nonneg = (lam [_m: nat_type] (two));
                let disc_negsucc = (lam [_m: nat_type] box_empty);
                let id_motive = (lam [w: int_type, _p: (id int_type, (call core.int_nonneg, (fst (var h))), (var w))]
                    (apply irec1, disc_motive, disc_nonneg, disc_negsucc, (var w)));
                let boxed_absurd = (id_eliminate id_motive, (two_zero), nk,
                    (trans int_type, nd, z_plus_nd, nk, (sym int_type, z_plus_nd, nd, (call order_laws.int_add_zero_left, nd)),
                        (snd (var h))));
                (box_eliminate (lam [_bx: box_empty] (id int_type, int_zero_term, (call core.int_negsucc, (var k)))),
                    (lam [e: (empty)]
                        (empty_eliminate (id int_type, int_zero_term, (call core.int_negsucc, (var k))), (var e))),
                    boxed_absurd)
            });
            (lam [x: int_type] (apply irec0, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 4. int_le_clamp_nonneg : Π(x : Int). int_le x (int_clamp_nonneg x)
    let int_le_clamp_nonneg = define_term! { arena, declarations,
        let irec = (decl_level core.int_rec, 0);
        (pi [x: (decl core.int)] (call core.int_le, (var x), (call int_clamp_nonneg, (var x))))
        := {
            let motive = (lam [x: (decl core.int)] (call core.int_le, (var x), (call int_clamp_nonneg, (var x))));
            let nonneg = (lam [k: (decl core.nat)] (call order_laws.int_le_refl, (call core.int_nonneg, (var k))));
            let negsucc = (lam [k: (decl core.nat)] {
                let nk = (call core.int_negsucc, (var k));
                (ascribe (call core.int_le, nk, (decl core.int_zero)),
                    (pair (call core.nat_succ, (var k)), (call order_laws.int_add_neg_right, nk)))
            });
            (lam [x: (decl core.int)] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 5. int_clamp_nonneg_le_of_le : Π(a y : Int). int_le a y -> int_le int_zero y -> int_le (int_clamp_nonneg a) y
    let int_clamp_nonneg_le_of_le = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type]
        => (arrow (call core.int_le, (var a), (var y)), (call core.int_le, (decl core.int_zero), (var y)),
            (call core.int_le, (call int_clamp_nonneg, (var a)), (var y)))
        := {
            let motive = (lam [x: int_type]
                (arrow (call core.int_le, (var x), (var y)), (call core.int_le, (decl core.int_zero), (var y)),
                    (call core.int_le, (call int_clamp_nonneg, (var x)), (var y))));
            let nonneg = (lam [
                k: nat_type,
                h1: (call core.int_le, (call core.int_nonneg, (var k)), (var y)),
                _h2: (call core.int_le, (decl core.int_zero), (var y)),
            ]
                (var h1));
            let negsucc = (lam [
                k: nat_type,
                _h1: (call core.int_le, (call core.int_negsucc, (var k)), (var y)),
                h2: (call core.int_le, (decl core.int_zero), (var y)),
            ]
                (var h2));
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 6. int_clamp_nonneg_lt_of_lt : Π(a y : Int). int_lt a y -> int_lt int_zero y -> int_lt (int_clamp_nonneg a) y
    let int_clamp_nonneg_lt_of_lt = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type]
        => (arrow (call core.int_lt, (var a), (var y)), (call core.int_lt, (decl core.int_zero), (var y)),
            (call core.int_lt, (call int_clamp_nonneg, (var a)), (var y)))
        := {
            let motive = (lam [x: int_type]
                (arrow (call core.int_lt, (var x), (var y)), (call core.int_lt, (decl core.int_zero), (var y)),
                    (call core.int_lt, (call int_clamp_nonneg, (var x)), (var y))));
            let nonneg = (lam [
                k: nat_type,
                h1: (call core.int_lt, (call core.int_nonneg, (var k)), (var y)),
                _h2: (call core.int_lt, (decl core.int_zero), (var y)),
            ]
                (var h1));
            let negsucc = (lam [
                k: nat_type,
                _h1: (call core.int_lt, (call core.int_negsucc, (var k)), (var y)),
                h2: (call core.int_lt, (decl core.int_zero), (var y)),
            ]
                (var h2));
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 7. int_sub_lt_monotone_antitone_left :
    //    Π(m1 m2 b1 b2 : Int). int_lt m1 m2 -> int_le b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            m1: int_type,
            m2: int_type,
            b1: int_type,
            b2: int_type,
            h1: (call core.int_lt, (var m1), (var m2)),
            h2: (call core.int_le, (var b2), (var b1)),
        ]
        => (call core.int_lt, (call core.int_sub, (var m1), (var b1)), (call core.int_sub, (var m2), (var b2)))
        := {
            let one = (decl core.int_one);
            let integer_sum_1 = (call core.int_add, (var m1), one);
            let le_sub = (call order_laws.int_sub_monotone_antitone, integer_sum_1, (var m2), (var b1), (var b2),
                (call order_laws.int_lt_to_add_one_le, (var m1), (var m2), (var h1)), (var h2));
            let integer_negation_1 = (call core.int_neg, (var b1));
            let lhs = (call core.int_sub, integer_sum_1, (var b1));
            let mid2 = (call core.int_add, (var m1), (call core.int_add, integer_negation_1, one));
            let sub_m1_b1 = (call core.int_sub, (var m1), (var b1));
            let target = (call core.int_add, sub_m1_b1, one);
            let p2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var m1), (var _w))),
                (call core.int_add, one, integer_negation_1), (call core.int_add, integer_negation_1, one),
                (call order_laws.int_add_comm, one, integer_negation_1));
            let rhs = (call core.int_sub, (var m2), (var b2));
            let le_target = (call order_laws.int_le_subst_left, lhs, target, rhs,
                (trans_chain int_type, lhs,
                    [(call core.int_add, (var m1), (call core.int_add, one, integer_negation_1)), (call order_laws.int_add_assoc, (var m1), one, integer_negation_1)],
                    [mid2, p2],
                    [target, (sym int_type, target, mid2, (call order_laws.int_add_assoc, (var m1), integer_negation_1, one))]),
                le_sub);
            (call order_laws.int_add_one_le_to_lt, sub_m1_b1, rhs, le_target)
        }
    }?;

    // 8. int_sub_lt_monotone_antitone_right :
    //    Π(m1 m2 b1 b2 : Int). int_le m1 m2 -> int_lt b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            m1: int_type,
            m2: int_type,
            b1: int_type,
            b2: int_type,
            h1: (call core.int_le, (var m1), (var m2)),
            h2: (call core.int_lt, (var b2), (var b1)),
        ]
        => (call core.int_lt, (call core.int_sub, (var m1), (var b1)), (call core.int_sub, (var m2), (var b2)))
        := {
            let step1 = (call order_laws.int_sub_monotone_antitone, (var m1), (var m2), (var b1), (var b1), (var h1),
                (call order_laws.int_le_refl, (var b1)));
            (call order_laws.int_le_lt_trans, (call core.int_sub, (var m1), (var b1)),
                (call core.int_sub, (var m2), (var b1)), (call core.int_sub, (var m2), (var b2)), step1,
                (call order_laws.int_sub_antitone, (var m2), (var b2), (var b1), (var h2)))
        }
    }?;

    // 9. int_lt_to_sub_pos : Π(b m : Int). int_lt b m -> int_lt int_zero (m - b)
    let int_lt_to_sub_pos = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [b: int_type, m: int_type, h: (call core.int_lt, (var b), (var m))]
        => (call core.int_lt, (decl core.int_zero), (call core.int_sub, (var m), (var b)))
        := {
            let bb_lt_mb = (call int_sub_lt_monotone_antitone_left, (var b), (var m), (var b), (var b), (var h),
                (call order_laws.int_le_refl, (var b)));
            (call order_laws.int_lt_subst_left, (call core.int_sub, (var b), (var b)), (decl core.int_zero),
                (call core.int_sub, (var m), (var b)), (call order_laws.int_sub_self_zero, (var b)), bb_lt_mb)
        }
    }?;

    // 10. int_clamp_nonneg_of_le_zero : Π(x : Int). int_le x int_zero -> Id Int (int_clamp_nonneg x) int_zero
    let int_clamp_nonneg_of_le_zero = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [x: int_type]
            (arrow (call core.int_le, (var x), (decl core.int_zero)),
                (id int_type, (call int_clamp_nonneg, (var x)), (decl core.int_zero))))
        := (lam [x: (decl core.int), h: (call core.int_le, (var x), (decl core.int_zero))] {
            let int_zero_term = (decl core.int_zero);
            (call order_laws.int_le_antisym, (call int_clamp_nonneg, (var x)), int_zero_term,
                (call int_clamp_nonneg_le_of_le, (var x), int_zero_term, (var h), (call order_laws.int_le_refl, int_zero_term)),
                (call int_clamp_nonneg_nonneg, (var x)))
        })
    }?;

    // 11. int_clamp_nonneg_mono : Π(x y : Int). int_le x y -> int_le (int_clamp_nonneg x) (int_clamp_nonneg y)
    let int_clamp_nonneg_mono = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_le, (var x), (var y))]
        => (call core.int_le, (call int_clamp_nonneg, (var x)), (call int_clamp_nonneg, (var y)))
        := {
            let cy = (call int_clamp_nonneg, (var y));
            (call int_clamp_nonneg_le_of_le, (var x), cy,
                (call order_laws.int_le_trans, (var x), (var y), cy, (var h), (call int_le_clamp_nonneg, (var y))),
                (call int_clamp_nonneg_nonneg, (var y)))
        }
    }?;

    // 12. int_clamp_range : Int -> Int -> Int -> Int
    //     int_clamp_range lo hi x = hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo)))
    let int_clamp_range = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [lo: int_type, hi: int_type, x: int_type]
        => int_type
        := {
            let hi_sub = (call core.int_sub, (var hi),
                (call core.int_add, (var lo), (call int_clamp_nonneg, (call core.int_sub, (var x), (var lo)))));
            (call core.int_sub, (var hi), (call int_clamp_nonneg, hi_sub))
        }
    }?;

    // 12b. int_clamp_range_def_eq : Π(lo hi x : Int). Id Int (int_clamp_range lo hi x) (hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo))))
    let int_clamp_range_def_eq = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [lo: int_type, hi: int_type, x: int_type]
        => {
            let hi_sub = (call core.int_sub, (var hi),
                (call core.int_add, (var lo), (call int_clamp_nonneg, (call core.int_sub, (var x), (var lo)))));
            (id int_type, (call int_clamp_range, (var lo), (var hi), (var x)),
                (call core.int_sub, (var hi), (call int_clamp_nonneg, hi_sub)))
        }
        := (refl int_type, (call int_clamp_range, (var lo), (var hi), (var x)))
    }?;

    // 13. int_clamp_range_mono : Π(lo hi x y : Int). int_le x y -> int_le (int_clamp_range lo hi x) (int_clamp_range lo hi y)
    let int_clamp_range_mono = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [lo: int_type, hi: int_type, x: int_type, y: int_type, h: (call core.int_le, (var x), (var y))]
        => (call core.int_le, (call int_clamp_range, (var lo), (var hi), (var x)),
            (call int_clamp_range, (var lo), (var hi), (var y)))
        := {
            let lo_refl = (call order_laws.int_le_refl, (var lo));
            let hi_refl = (call order_laws.int_le_refl, (var hi));
            let x_lo = (call core.int_sub, (var x), (var lo));
            let y_lo = (call core.int_sub, (var y), (var lo));
            let cx_lo = (call int_clamp_nonneg, x_lo);
            let cy_lo = (call int_clamp_nonneg, y_lo);
            let h2 = (call int_clamp_nonneg_mono, x_lo, y_lo,
                (call order_laws.int_sub_monotone_antitone, (var x), (var y), (var lo), (var lo), (var h), lo_refl));
            let ax = (call core.int_add, (var lo), cx_lo);
            let ay = (call core.int_add, (var lo), cy_lo);
            let hy = (call core.int_sub, (var hi), ay);
            let hx = (call core.int_sub, (var hi), ax);
            let multi_argument_application_4 = (call order_laws.int_sub_monotone_antitone, (var hi), (var hi), ay, ax, hi_refl,
                (call order_laws.int_add_monotone_both, (var lo), (var lo), cx_lo, cy_lo, lo_refl, h2));
            (call order_laws.int_sub_monotone_antitone, (var hi), (var hi), (call int_clamp_nonneg, hx),
                (call int_clamp_nonneg, hy), hi_refl, (call int_clamp_nonneg_mono, hy, hx, multi_argument_application_4))
        }
    }?;

    // 14. int_sub_def_eq : Π(a b : Int). Id Int (int_sub a b) (int_add a (int_neg b))
    let int_sub_def_eq = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, b: int_type]
        => (id int_type, (call core.int_sub, (var a), (var b)), (call core.int_add, (var a), (call core.int_neg, (var b))))
        := (refl int_type, (call core.int_sub, (var a), (var b)))
    }?;

    // 15. int_clamp_range_id : Π(lo hi x : Int). int_le lo x -> int_le x hi -> Id Int (int_clamp_range lo hi x) x
    let int_clamp_range_id = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            lo: int_type,
            hi: int_type,
            x: int_type,
            h_lo: (call core.int_le, (var lo), (var x)),
            h_hi: (call core.int_le, (var x), (var hi)),
        ]
        => (id int_type, (call int_clamp_range, (var lo), (var hi), (var x)), (var x))
        := {
            let zero = (decl core.int_zero);
            let x_sub_lo = (call core.int_sub, (var x), (var lo));
            let lo_sub_lo_le = (call order_laws.int_sub_monotone_antitone, (var lo), (var x), (var lo), (var lo), (var h_lo),
                (call order_laws.int_le_refl, (var lo)));
            let z_le_x_lo = (call order_laws.int_le_subst_left, (call core.int_sub, (var lo), (var lo)), zero, x_sub_lo,
                (call order_laws.int_sub_self_zero, (var lo)), lo_sub_lo_le);
            let cx_lo = (call int_clamp_nonneg, x_sub_lo);
            let lo_plus_cx = (call core.int_add, (var lo), cx_lo);
            let e_lo_1 = (cong int_type, int_type, (call core.int_add, (var lo)), cx_lo, x_sub_lo,
                (call int_clamp_nonneg_of_nonneg, x_sub_lo, z_le_x_lo));
            let hi_sub_x = (call core.int_sub, (var hi), (var x));
            let c_hi_x = (call int_clamp_nonneg, hi_sub_x);
            let e_outer_1 = (cong int_type, int_type,
                (lam [_y: int_type]
                    (call core.int_sub, (var hi), (call int_clamp_nonneg, (call core.int_sub, (var hi), (var _y))))),
                lo_plus_cx, (var x),
                (trans_chain int_type, lo_plus_cx, [(call core.int_add, (var lo), x_sub_lo), e_lo_1],
                    [(call core.int_add, x_sub_lo, (var lo)), (call order_laws.int_add_comm, (var lo), x_sub_lo)],
                    [(var x), (call order_laws.int_add_cancel_sub, (var x), (var lo))]));
            let x_sub_x_le = (call order_laws.int_sub_monotone_antitone, (var x), (var hi), (var x), (var x), (var h_hi),
                (call order_laws.int_le_refl, (var x)));
            let z_le_hi_x = (call order_laws.int_le_subst_left, (call core.int_sub, (var x), (var x)), zero, hi_sub_x,
                (call order_laws.int_sub_self_zero, (var x)), x_sub_x_le);
            let mid2 = (call core.int_sub, (var hi), hi_sub_x);
            let e_outer_2 = (cong int_type, int_type, (call core.int_sub, (var hi)), c_hi_x, hi_sub_x,
                (call int_clamp_nonneg_of_nonneg, hi_sub_x, z_le_hi_x));
            let neg_x = (call core.int_neg, (var x));
            let neg_hi = (call core.int_neg, (var hi));
            let neg_neg_x = (call core.int_neg, neg_x);
            let neg_hi_sub_x = (call core.int_neg, (call core.int_add, (var hi), neg_x));
            let neg_hi_plus_x = (call core.int_add, neg_hi, (var x));
            let integer_sum_2 = (call core.int_add, (var hi), neg_hi_plus_x);
            let s3 = (call core.int_add, (call core.int_add, (var hi), neg_hi), (var x));
            let p1 = (cong int_type, int_type, (call core.int_add, (var hi)), neg_hi_sub_x, neg_hi_plus_x,
                (trans int_type, neg_hi_sub_x, (call core.int_add, neg_hi, neg_neg_x), neg_hi_plus_x,
                    (call order_laws.int_neg_add, (var hi), neg_x),
                    (cong int_type, int_type, (call core.int_add, neg_hi), neg_neg_x, (var x),
                        (call order_laws.int_neg_neg, (var x)))));
            let p3 = (cong int_type, int_type, (lam [_y: int_type] (call core.int_add, (var _y), (var x))),
                (call core.int_add, (var hi), neg_hi), zero, (call order_laws.int_add_neg_right, (var hi)));
            (trans_chain int_type, (call int_clamp_range, (var lo), (var hi), (var x)),
                [(call core.int_sub, (var hi), (call int_clamp_nonneg, (call core.int_sub, (var hi), lo_plus_cx))), (call int_clamp_range_def_eq, (var lo), (var hi), (var x))],
                [(call core.int_sub, (var hi), c_hi_x), e_outer_1], [mid2, e_outer_2],
                [(var x), (trans_chain int_type, mid2, [integer_sum_2, p1],
                        [s3, (sym int_type, s3, integer_sum_2, (call order_laws.int_add_assoc, (var hi), neg_hi, (var x)))],
                        [(call core.int_add, zero, (var x)), p3],
                        [(var x), (call order_laws.int_add_zero_left, (var x))])])
        }
    }?;

    Some(IntegerClampLaws {
        int_clamp_nonneg,
        int_clamp_nonneg_nonneg,
        int_clamp_nonneg_of_nonneg,
        int_clamp_nonneg_of_le_zero,
        int_le_clamp_nonneg,
        int_clamp_nonneg_le_of_le,
        int_clamp_nonneg_mono,
        int_clamp_nonneg_lt_of_lt,
        int_clamp_range,
        int_clamp_range_def_eq,
        int_clamp_range_id,
        int_clamp_range_mono,
        int_sub_def_eq,
        int_sub_lt_monotone_antitone_left,
        int_sub_lt_monotone_antitone_right,
        int_lt_to_sub_pos,
    })
}
