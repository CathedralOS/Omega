// Emits parity-based binary addition step lemmas (`int_succ_double`, `int_succ_odd`,
// `int_add_{dd,do,od,oo}`, and `int_sub_add_cancel_right`) for `IntegerBinaryAddLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_binary_add_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerBinaryAddLaws> {
    // Helper: int_double_add : (a b : Int) -> Id Int (int_add (int_double a) (int_double b)) (int_double (int_add a b))
    let int_double_add = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, b: int_type]
        => (id int_type, (call core.int_add, (call core.int_double, (var a)), (call core.int_double, (var b))),
            (call core.int_double, (call core.int_add, (var a), (var b))))
        := {
            let left_term = (var a);
            let da = (call core.int_double, left_term);
            let dy = (call core.int_double, (var b));
            let aa = (call core.int_add, left_term, left_term);
            let yy = (call core.int_add, (var b), (var b));
            let ay = (call core.int_add, left_term, (var b));
            let s5 = (call core.int_add, left_term, (call core.int_add, (var b), ay));
            let s6 = (call core.int_add, ay, ay);
            let s7 = (call core.int_double, ay);
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift dy, 0, 1))), da, aa,
                (call order_laws.int_double_eq_add, left_term));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift aa, 0, 1), (var t))), dy, yy,
                (call order_laws.int_double_eq_add, (var b)));
            let e34 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift left_term, 0, 1), (var t))),
                (call core.int_add, left_term, yy), (call core.int_add, ay, (var b)),
                (sym int_type, (call core.int_add, ay, (var b)), (call core.int_add, left_term, yy),
                    (call order_laws.int_add_assoc, left_term, (var b), (var b))));
            let e45 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift left_term, 0, 1), (var t))),
                (call core.int_add, ay, (var b)), (call core.int_add, (var b), ay),
                (call order_laws.int_add_comm, ay, (var b)));
            (trans_chain int_type, (call core.int_add, da, dy), [(call core.int_add, aa, dy), e01],
                [(call core.int_add, aa, yy), e12],
                [(call core.int_add, left_term, (call core.int_add, left_term, yy)), (call order_laws.int_add_assoc, left_term, left_term, yy)],
                [(call core.int_add, left_term, (call core.int_add, ay, (var b))), e34], [s5, e45],
                [s6, (sym int_type, s6, s5, (call order_laws.int_add_assoc, left_term, (var b), ay))],
                [s7, (sym int_type, s7, s6, (call order_laws.int_double_eq_add, ay))])
        }
    }?;

    // int_sub_add_cancel_right : (x y : Int) -> Id Int (int_sub (int_add x y) y) x
    let int_sub_add_cancel_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type]
        => (id int_type, (call core.int_sub, (call core.int_add, (var x), (var y)), (var y)), (var x))
        := {
            let value_term = (var x);
            let neg_y = (call core.int_neg, (var y));
            let y_negy = (call core.int_add, (var y), neg_y);
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift value_term, 0, 1), (var t))), y_negy,
                (decl core.int_zero), (call order_laws.int_add_neg_right, (var y)));
            (trans_chain int_type, (call core.int_sub, (call core.int_add, value_term, (var y)), (var y)),
                [(call core.int_add, value_term, y_negy), (call order_laws.int_add_assoc, value_term, (var y), neg_y)],
                [(call core.int_add, value_term, (decl core.int_zero)), e12],
                [value_term, (call order_laws.int_add_zero_right, value_term)])
        }
    }?;

    // int_succ_double : (x dx ox : Int) -> Id Int (int_double x) dx -> Id Int (int_odd x) ox -> Id Int (int_add dx int_one) ox
    let int_succ_double = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            x: int_type,
            dx: int_type,
            ox: int_type,
            eq_dx: (id int_type, (call core.int_double, (var x)), (var dx)),
            eq_ox: (id int_type, (call core.int_odd, (var x)), (var ox)),
        ]
        => (id int_type, (call core.int_add, (var dx), (decl core.int_one)), (var ox))
        := {
            let one = (decl core.int_one);
            let d_x = (call core.int_double, (var x));
            let o_x = (call core.int_odd, (var x));
            let s1 = (call core.int_add, d_x, one);
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), (var dx), d_x,
                (sym int_type, d_x, (var dx), (var eq_dx)));
            (trans_chain int_type, (call core.int_add, (var dx), one), [s1, e01],
                [o_x, (sym int_type, o_x, s1, (call order_laws.int_odd_eq_add, (var x)))],
                [(var ox), (var eq_ox)])
        }
    }?;

    // int_succ_odd : (x s ox ds : Int) -> Id Int (int_odd x) ox -> Id Int (int_add x int_one) s -> Id Int (int_double s) ds -> Id Int (int_add ox int_one) ds
    let int_succ_odd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            x: int_type,
            s: int_type,
            ox: int_type,
            ds: int_type,
            eq_ox: (id int_type, (call core.int_odd, (var x)), (var ox)),
            eq_s: (id int_type, (call core.int_add, (var x), (decl core.int_one)), (var s)),
            eq_ds: (id int_type, (call core.int_double, (var s)), (var ds)),
        ]
        => (id int_type, (call core.int_add, (var ox), (decl core.int_one)), (var ds))
        := {
            let one = (decl core.int_one);
            let d_x = (call core.int_double, (var x));
            let o_x = (call core.int_odd, (var x));
            let d_1 = (call core.int_double, one);
            let two_sum = (call core.int_add, one, one);
            let x1 = (call core.int_add, (var x), one);
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), (var ox), o_x,
                (sym int_type, o_x, (var ox), (var eq_ox)));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), o_x,
                (call core.int_add, d_x, one), (call order_laws.int_odd_eq_add, (var x)));
            let e34 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift d_x, 0, 1), (var t))), two_sum, d_1,
                (sym int_type, d_1, two_sum, (call order_laws.int_double_eq_add, one)));
            (trans_chain int_type, (call core.int_add, (var ox), one), [(call core.int_add, o_x, one), e01],
                [(call core.int_add, (call core.int_add, d_x, one), one), e12],
                [(call core.int_add, d_x, two_sum), (call order_laws.int_add_assoc, d_x, one, one)],
                [(call core.int_add, d_x, d_1), e34],
                [(call core.int_double, x1), (call int_double_add, (var x), one)],
                [(call core.int_double, (var s)), (cong int_type, int_type, (decl core.int_double), x1, (var s), (var eq_s))],
                [(var ds), (var eq_ds)])
        }
    }?;

    // int_add_dd : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_double bh) b -> Id Int (int_double sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_dd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            s: int_type,
            ah: int_type,
            bh: int_type,
            sh: int_type,
            ea: (id int_type, (call core.int_double, (var ah)), (var a)),
            eb: (id int_type, (call core.int_double, (var bh)), (var b)),
            es: (id int_type, (call core.int_double, (var sh)), (var s)),
            eh: (id int_type, (call core.int_add, (var ah), (var bh)), (var sh)),
        ]
        => (id int_type, (call core.int_add, (var a), (var b)), (var s))
        := {
            let right_term = (var b);
            let dah = (call core.int_double, (var ah));
            let dbh = (call core.int_double, (var bh));
            let abh = (call core.int_add, (var ah), (var bh));
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift right_term, 0, 1))), (var a),
                dah, (sym int_type, dah, (var a), (var ea)));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah, 0, 1), (var t))), right_term, dbh,
                (sym int_type, dbh, right_term, (var eb)));
            (trans_chain int_type, (call core.int_add, (var a), right_term), [(call core.int_add, dah, right_term), e01],
                [(call core.int_add, dah, dbh), e12],
                [(call core.int_double, abh), (call int_double_add, (var ah), (var bh))],
                [(call core.int_double, (var sh)), (cong int_type, int_type, (decl core.int_double), abh, (var sh), (var eh))],
                [(var s), (var es)])
        }
    }?;

    // int_add_do : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_odd bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_do = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            s: int_type,
            ah: int_type,
            bh: int_type,
            sh: int_type,
            ea: (id int_type, (call core.int_double, (var ah)), (var a)),
            eb: (id int_type, (call core.int_odd, (var bh)), (var b)),
            es: (id int_type, (call core.int_odd, (var sh)), (var s)),
            eh: (id int_type, (call core.int_add, (var ah), (var bh)), (var sh)),
        ]
        => (id int_type, (call core.int_add, (var a), (var b)), (var s))
        := {
            let right_term = (var b);
            let one = (decl core.int_one);
            let dah = (call core.int_double, (var ah));
            let dbh = (call core.int_double, (var bh));
            let obh = (call core.int_odd, (var bh));
            let dsh = (call core.int_double, (var sh));
            let osh = (call core.int_odd, (var sh));
            let abh = (call core.int_add, (var ah), (var bh));
            let dbh1 = (call core.int_add, dbh, one);
            let s3 = (call core.int_add, dah, dbh1);
            let s4 = (call core.int_add, (call core.int_add, dah, dbh), one);
            let s6 = (call core.int_add, dsh, one);
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift right_term, 0, 1))), (var a),
                dah, (sym int_type, dah, (var a), (var ea)));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah, 0, 1), (var t))), right_term, obh,
                (sym int_type, obh, right_term, (var eb)));
            let e23 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah, 0, 1), (var t))), obh, dbh1,
                (call order_laws.int_odd_eq_add, (var bh)));
            let e45 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), (call core.int_add, dah, dbh),
                (call core.int_double, abh), (call int_double_add, (var ah), (var bh)));
            let e56 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), (call core.int_double, abh),
                dsh, (cong int_type, int_type, (decl core.int_double), abh, (var sh), (var eh)));
            (trans_chain int_type, (call core.int_add, (var a), right_term), [(call core.int_add, dah, right_term), e01],
                [(call core.int_add, dah, obh), e12], [s3, e23],
                [s4, (sym int_type, s4, s3, (call order_laws.int_add_assoc, dah, dbh, one))],
                [(call core.int_add, (call core.int_double, abh), one), e45], [s6, e56],
                [osh, (sym int_type, osh, s6, (call order_laws.int_odd_eq_add, (var sh)))], [(var s), (var es)])
        }
    }?;

    // int_add_od : (a b s ah bh sh : Int) -> Id Int (int_odd ah) a -> Id Int (int_double bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_od = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            s: int_type,
            ah: int_type,
            bh: int_type,
            sh: int_type,
            ea: (id int_type, (call core.int_odd, (var ah)), (var a)),
            eb: (id int_type, (call core.int_double, (var bh)), (var b)),
            es: (id int_type, (call core.int_odd, (var sh)), (var s)),
            eh: (id int_type, (call core.int_add, (var ah), (var bh)), (var sh)),
        ]
        => (id int_type, (call core.int_add, (var a), (var b)), (var s))
        := {
            let step = (call int_add_do, (var b), (var a), (var s), (var bh), (var ah), (var sh), (var eb), (var ea), (var es),
                (trans int_type, (call core.int_add, (var bh), (var ah)), (call core.int_add, (var ah), (var bh)), (var sh),
                    (call order_laws.int_add_comm, (var bh), (var ah)), (var eh)));
            (trans int_type, (call core.int_add, (var a), (var b)), (call core.int_add, (var b), (var a)), (var s),
                (call order_laws.int_add_comm, (var a), (var b)), step)
        }
    }?;

    // int_add_oo : (a b s ah bh sh sh1 : Int) -> Id Int (int_odd ah) a -> Id Int (int_odd bh) b -> Id Int (int_double sh1) s -> Id Int (int_add ah bh) sh -> Id Int (int_add sh int_one) sh1 -> Id Int (int_add a b) s
    let int_add_oo = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            s: int_type,
            ah: int_type,
            bh: int_type,
            sh: int_type,
            sh1: int_type,
            ea: (id int_type, (call core.int_odd, (var ah)), (var a)),
            eb: (id int_type, (call core.int_odd, (var bh)), (var b)),
            es: (id int_type, (call core.int_double, (var sh1)), (var s)),
            eh: (id int_type, (call core.int_add, (var ah), (var bh)), (var sh)),
            eh1: (id int_type, (call core.int_add, (var sh), (decl core.int_one)), (var sh1)),
        ]
        => (id int_type, (call core.int_add, (var a), (var b)), (var s))
        := {
            let right_term = (var b);
            let one = (decl core.int_one);
            let dah = (call core.int_double, (var ah));
            let oah = (call core.int_odd, (var ah));
            let dbh = (call core.int_double, (var bh));
            let obh = (call core.int_odd, (var bh));
            let d1 = (call core.int_double, one);
            let two_sum = (call core.int_add, one, one);
            let dah1 = (call core.int_add, dah, one);
            let dbh1 = (call core.int_add, dbh, one);
            let abh = (call core.int_add, (var ah), (var bh));
            let s7 = (call core.int_add, dah, (call core.int_add, dbh, two_sum));
            let s8 = (call core.int_add, (call core.int_add, dah, dbh), two_sum);
            let e01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift right_term, 0, 1))), (var a),
                oah, (sym int_type, oah, (var a), (var ea)));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift oah, 0, 1), (var t))), right_term, obh,
                (sym int_type, obh, right_term, (var eb)));
            let e23 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift obh, 0, 1))), oah, dah1,
                (call order_laws.int_odd_eq_add, (var ah)));
            let e34 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah1, 0, 1), (var t))), obh, dbh1,
                (call order_laws.int_odd_eq_add, (var bh)));
            let e56 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah, 0, 1), (var t))),
                (call core.int_add, one, dbh1), (call core.int_add, dbh1, one),
                (call order_laws.int_add_comm, one, dbh1));
            let e67 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift dah, 0, 1), (var t))),
                (call core.int_add, dbh1, one), (call core.int_add, dbh, two_sum),
                (call order_laws.int_add_assoc, dbh, one, one));
            let congruence_proof_89 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), two_sum)),
                (call core.int_add, dah, dbh), (call core.int_double, abh),
                (call int_double_add, (var ah), (var bh)));
            let congruence_proof_910 = (cong int_type, int_type,
                (lam [t: int_type] (call core.int_add, (shift (call core.int_double, abh), 0, 1), (var t))),
                two_sum, d1, (sym int_type, d1, two_sum, (call order_laws.int_double_eq_add, one)));
            let congruence_proof_1112 = (cong int_type, int_type, (decl core.int_double), (call core.int_add, abh, one),
                (call core.int_add, (var sh), one),
                (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), one)), abh, (var sh), (var eh)));
            (trans_chain int_type, (call core.int_add, (var a), right_term), [(call core.int_add, oah, right_term), e01],
                [(call core.int_add, oah, obh), e12], [(call core.int_add, dah1, obh), e23],
                [(call core.int_add, dah1, dbh1), e34],
                [(call core.int_add, dah, (call core.int_add, one, dbh1)), (call order_laws.int_add_assoc, dah, one, dbh1)],
                [(call core.int_add, dah, (call core.int_add, dbh1, one)), e56], [s7, e67],
                [s8, (sym int_type, s8, s7, (call order_laws.int_add_assoc, dah, dbh, two_sum))],
                [(call core.int_add, (call core.int_double, abh), two_sum), congruence_proof_89],
                [(call core.int_add, (call core.int_double, abh), d1), congruence_proof_910],
                [(call core.int_double, (call core.int_add, abh, one)), (call int_double_add, abh, one)],
                [(call core.int_double, (call core.int_add, (var sh), one)), congruence_proof_1112],
                [(call core.int_double, (var sh1)), (cong int_type, int_type, (decl core.int_double), (call core.int_add, (var sh), one), (var sh1), (var eh1))],
                [(var s), (var es)])
        }
    }?;
    Some(IntegerBinaryAddLaws {
        int_sub_add_cancel_right,
        int_succ_double,
        int_succ_odd,
        int_add_dd,
        int_add_do,
        int_add_od,
        int_add_oo,
    })
}
