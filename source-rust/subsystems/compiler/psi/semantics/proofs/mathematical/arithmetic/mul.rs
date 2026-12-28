// Emits checked integer multiplication ring laws, sign-aware order monotonicity, interval bounds, and binary step lemmas.

use super::*;

pub(super) fn emit_mul_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerMulLaws> {
    // 1. int_mul_zero_right : Π(a : Int). Id Int (int_mul a int_zero) int_zero
    let int_mul_zero_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => (id int_type, (call core.int_mul, (var a), (decl core.int_zero)), (decl core.int_zero))
        := (refl int_type, (decl core.int_zero))
    }?;

    // 2. int_mul_succ_right : Π(a y : Int). Id Int (int_mul a (int_succ y)) (int_add (int_mul a y) a)
    let int_mul_succ_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (var a), (call core.int_succ, (var y))),
            (call core.int_add, (call core.int_mul, (var a), (var y)), (var a)))
        := {
            let imotive = (lam [z: int_type]
                (id int_type, (call core.int_mul, (var a), (call core.int_succ, (var z))),
                    (call core.int_add, (call core.int_mul, (var a), (var z)), (var a))));
            let negsucc = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_negsucc, (var j));
                    (id int_type, (call core.int_mul, (var a), (call core.int_succ, nj)),
                        (call core.int_add, (call core.int_mul, (var a), nj), (var a)))
                });
                let z_case = {
                    let int_zero_term = (decl core.int_zero);
                    let za = (call core.int_add, int_zero_term, (var a));
                    let rhs = (call core.int_add, (call core.int_neg, za), (var a));
                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_neg, (var _w)), (var a))), za,
                        (var a), (call order_laws.int_add_zero_left, (var a)));
                    (sym int_type, rhs, int_zero_term,
                        (trans int_type, rhs, (call core.int_add, (call core.int_neg, (var a)), (var a)), int_zero_term, e1,
                            (call order_laws.int_add_neg_left, (var a))))
                };
                let s_case = (lam [m: nat_type] {
                    let nm = (call core.int_negsucc, (var m));
                    let ih_ty = (id int_type, (call core.int_mul, (var a), (call core.int_succ, nm)),
                        (call core.int_add, (call core.int_mul, (var a), nm), (var a)));
                    (lam [_ih: ih_ty] {
                        let pa = (call core.int_add, (call core.int_mul_nat, (var a), (var m)), (var a));
                        let npa = (call core.int_neg, pa);
                        let npaa = (call core.int_neg, (call core.int_add, pa, (var a)));
                        let rhs = (call core.int_add, npaa, (var a));
                        let npa_na = (call core.int_add, npa, (call core.int_neg, (var a)));
                        let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (var a))), npaa, npa_na,
                            (call order_laws.int_neg_add, pa, (var a)));
                        (sym int_type, rhs, npa,
                            (trans int_type, rhs, (call core.int_add, npa_na, (var a)), npa, e1,
                                (call order_laws.int_add_cancel_sub, npa, (var a))))
                    })
                });
                (apply nrec, nmotive, z_case, s_case, (var k))
            });
            (apply irec, imotive,
                (lam [k: nat_type]
                    (refl int_type, (call core.int_add, (call core.int_mul_nat, (var a), (var k)), (var a)))),
                negsucc, (var y))
        }
    }?;

    // 3. int_mul_pred_right : Π(a y : Int). Id Int (int_mul a (int_pred y)) (int_sub (int_mul a y) a)
    let int_mul_pred_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (var a), (call core.int_pred, (var y))),
            (call core.int_sub, (call core.int_mul, (var a), (var y)), (var a)))
        := {
            let py = (call core.int_pred, (var y));
            let spy = (call core.int_succ, py);
            let a_py = (call core.int_mul, (var a), py);
            let a_py_a = (call core.int_add, a_py, (var a));
            let a_spy = (call core.int_mul, (var a), spy);
            let ay = (call core.int_mul, (var a), (var y));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var a), (var _w))), spy, (var y),
                (call order_laws.int_succ_pred, (var y)));
            (call order_laws.int_add_right_inv, a_py, (var a), ay,
                (trans int_type, a_py_a, a_spy, ay, (sym int_type, a_spy, a_py_a, (call int_mul_succ_right, (var a), py)), e2))
        }
    }?;

    // 4. int_mul_zero_left : Π(y : Int). Id Int (int_mul int_zero y) int_zero
    let int_mul_zero_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [y: int_type]
            (id int_type, (call core.int_mul, (decl core.int_zero), (var y)), (decl core.int_zero)))
        := {
            let hs = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_mul, (decl core.int_zero), (var x)), (decl core.int_zero)),
            ] {
                let int_zero_term = (decl core.int_zero);
                let zx = (call core.int_mul, int_zero_term, (var x));
                (trans_chain int_type, (call core.int_mul, int_zero_term, (call core.int_succ, (var x))),
                    [(call core.int_add, zx, int_zero_term), (call int_mul_succ_right, int_zero_term, (var x))],
                    [zx, (call order_laws.int_add_zero_right, zx)], [int_zero_term, (var ih)])
            });
            let hp = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_mul, (decl core.int_zero), (var x)), (decl core.int_zero)),
            ] {
                let int_zero_term = (decl core.int_zero);
                let zx = (call core.int_mul, int_zero_term, (var x));
                (trans_chain int_type, (call core.int_mul, int_zero_term, (call core.int_pred, (var x))),
                    [(call core.int_sub, zx, int_zero_term), (call int_mul_pred_right, int_zero_term, (var x))],
                    [zx, (call order_laws.int_sub_zero, zx)], [int_zero_term, (var ih)])
            });
            (call order_laws.int_step_ind,
                (lam [y: int_type]
                    (id int_type, (call core.int_mul, (decl core.int_zero), (var y)), (decl core.int_zero))),
                (refl int_type, (decl core.int_zero)), hs, hp)
        }
    }?;

    // 5. int_mul_one_right : Π(a : Int). Id Int (int_mul a int_one) a
    let int_mul_one_right = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [a: int_type] (id int_type, (call core.int_mul, (var a), (decl core.int_one)), (var a)))
        := (lam [a: (decl core.int)] (call order_laws.int_add_zero_left, (var a)))
    }?;

    // 6. int_mul_one_left : Π(y : Int). Id Int (int_mul int_one y) y
    let int_mul_one_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [y: int_type] (id int_type, (call core.int_mul, (decl core.int_one), (var y)), (var y)))
        := {
            let hs = (lam [x: int_type, ih: (id int_type, (call core.int_mul, (decl core.int_one), (var x)), (var x))] {
                let one = (decl core.int_one);
                let sx = (call core.int_succ, (var x));
                let ox = (call core.int_mul, one, (var x));
                let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (decl core.int_one))), ox, (var x),
                    (var ih));
                (trans int_type, (call core.int_mul, one, sx), (call core.int_add, ox, one), sx,
                    (call int_mul_succ_right, one, (var x)), e2)
            });
            let hp = (lam [x: int_type, ih: (id int_type, (call core.int_mul, (decl core.int_one), (var x)), (var x))] {
                let one = (decl core.int_one);
                let px = (call core.int_pred, (var x));
                let ox = (call core.int_mul, one, (var x));
                let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_sub, (var _w), (decl core.int_one))), ox, (var x),
                    (var ih));
                (trans int_type, (call core.int_mul, one, px), (call core.int_sub, ox, one), px,
                    (call int_mul_pred_right, one, (var x)), e2)
            });
            (call order_laws.int_step_ind,
                (lam [y: int_type] (id int_type, (call core.int_mul, (decl core.int_one), (var y)), (var y))),
                (refl int_type, (decl core.int_zero)), hs, hp)
        }
    }?;

    // 7. int_mul_distrib_add : Π(a y z : Int). Id Int (a * (y + z)) ((a * y) + (a * z))
    let int_mul_distrib_add = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl order_laws.int_step_ind);
        [a: int_type, y: int_type]
        => (pi [z: int_type]
            (id int_type, (call core.int_mul, (var a), (call core.int_add, (var y), (var z))),
                (call core.int_add, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var a), (var z)))))
        := {
            let motive = (lam [z: int_type]
                (id int_type, (call core.int_mul, (var a), (call core.int_add, (var y), (var z))),
                    (call core.int_add, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var a), (var z)))));
            let hs = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_mul, (var a), (call core.int_add, (var y), (var x))),
                    (call core.int_add, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var a), (var x))));
                (lam [ih: ih_ty] {
                    let sx = (call core.int_succ, (var x));
                    let ysx = (call core.int_add, (var y), sx);
                    let yx = (call core.int_add, (var y), (var x));
                    let syx = (call core.int_succ, yx);
                    let a_yx = (call core.int_mul, (var a), yx);
                    let ay = (call core.int_mul, (var a), (var y));
                    let ax = (call core.int_mul, (var a), (var x));
                    let ay_ax = (call core.int_add, ay, ax);
                    let ax_a = (call core.int_add, ax, (var a));
                    let asx = (call core.int_mul, (var a), sx);
                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var a), (var _w))), ysx, syx,
                        (call order_laws.int_add_succ_right, (var y), (var x)));
                    let e5 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (call core.int_mul, (var a), (var y)), (var _w))),
                        ax_a, asx, (sym int_type, asx, ax_a, (call int_mul_succ_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_mul, (var a), ysx), [(call core.int_mul, (var a), syx), e1],
                        [(call core.int_add, a_yx, (var a)), (call int_mul_succ_right, (var a), yx)],
                        [(call core.int_add, ay_ax, (var a)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (var a))), a_yx, ay_ax, (var ih))],
                        [(call core.int_add, ay, ax_a), (call order_laws.int_add_assoc, ay, ax, (var a))],
                        [(call core.int_add, ay, asx), e5])
                })
            });
            let hp = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_mul, (var a), (call core.int_add, (var y), (var x))),
                    (call core.int_add, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var a), (var x))));
                (lam [ih: ih_ty] {
                    let px = (call core.int_pred, (var x));
                    let ypx = (call core.int_add, (var y), px);
                    let yx = (call core.int_add, (var y), (var x));
                    let pyx = (call core.int_pred, yx);
                    let a_yx = (call core.int_mul, (var a), yx);
                    let na = (call core.int_neg, (var a));
                    let ay = (call core.int_mul, (var a), (var y));
                    let ax = (call core.int_mul, (var a), (var x));
                    let ay_ax = (call core.int_add, ay, ax);
                    let ax_na = (call core.int_add, ax, na);
                    let apx = (call core.int_mul, (var a), px);
                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var a), (var _w))), ypx, pyx,
                        (call order_laws.int_add_pred_right, (var y), (var x)));
                    let e3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_neg, (var a)))), a_yx,
                        ay_ax, (var ih));
                    let e5 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (call core.int_mul, (var a), (var y)), (var _w))),
                        ax_na, apx, (sym int_type, apx, ax_na, (call int_mul_pred_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_mul, (var a), ypx), [(call core.int_mul, (var a), pyx), e1],
                        [(call core.int_add, a_yx, na), (call int_mul_pred_right, (var a), yx)],
                        [(call core.int_add, ay_ax, na), e3],
                        [(call core.int_add, ay, ax_na), (call order_laws.int_add_assoc, ay, ax, na)],
                        [(call core.int_add, ay, apx), e5])
                })
            });
            (apply ind, motive, (refl int_type, (call core.int_mul, (var a), (var y))), hs, hp)
        }
    }?;

    // 8. int_mul_neg_right : Π(a y : Int). Id Int (int_mul a (int_neg y)) (int_neg (int_mul a y))
    let int_mul_neg_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (var a), (call core.int_neg, (var y))),
            (call core.int_neg, (call core.int_mul, (var a), (var y))))
        := {
            let ny = (call core.int_neg, (var y));
            let any = (call core.int_mul, (var a), ny);
            let ay = (call core.int_mul, (var a), (var y));
            let sum = (call core.int_add, any, ay);
            let nyy = (call core.int_add, ny, (var y));
            let a_nyy = (call core.int_mul, (var a), nyy);
            let int_zero_term = (decl core.int_zero);
            let nay = (call core.int_neg, ay);
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var a), (var _w))), nyy, int_zero_term,
                (call order_laws.int_add_neg_left, (var y)));
            let inv = (call order_laws.int_add_right_inv, any, ay, int_zero_term,
                (trans_chain int_type, sum,
                    [a_nyy, (sym int_type, a_nyy, sum, (call int_mul_distrib_add, (var a), ny, (var y)))],
                    [(call core.int_mul, (var a), int_zero_term), e2],
                    [int_zero_term, (call int_mul_zero_right, (var a))]));
            (trans int_type, any, (call core.int_sub, int_zero_term, ay), nay, inv,
                (call order_laws.int_add_zero_left, nay))
        }
    }?;

    // 9. int_mul_succ_left : Π(a y : Int). Id Int (int_mul (int_succ a) y) (int_add (int_mul a y) y)
    let int_mul_succ_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl order_laws.int_step_ind);
        [a: int_type]
        => (pi [y: int_type]
            (id int_type, (call core.int_mul, (call core.int_succ, (var a)), (var y)),
                (call core.int_add, (call core.int_mul, (var a), (var y)), (var y))))
        := {
            let motive = (lam [y: int_type]
                (id int_type, (call core.int_mul, (call core.int_succ, (var a)), (var y)),
                    (call core.int_add, (call core.int_mul, (var a), (var y)), (var y))));
            let hs = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_mul, (call core.int_succ, (var a)), (var x)),
                    (call core.int_add, (call core.int_mul, (var a), (var x)), (var x)));
                (lam [ih: ih_ty] {
                    let sa = (call core.int_succ, (var a));
                    let sx = (call core.int_succ, (var x));
                    let sax = (call core.int_mul, sa, (var x));
                    let ax = (call core.int_mul, (var a), (var x));
                    let ax_x = (call core.int_add, ax, (var x));
                    let ax_x_a = (call core.int_add, ax_x, (var a));
                    let x_a = (call core.int_add, (var x), (var a));
                    let a_x = (call core.int_add, (var a), (var x));
                    let ax_ax = (call core.int_add, ax, a_x);
                    let ax_a = (call core.int_add, ax, (var a));
                    let axa_x = (call core.int_add, ax_a, (var x));
                    let m4 = (call core.int_succ, axa_x);
                    let m5 = (call core.int_add, ax_a, sx);
                    let asx = (call core.int_mul, (var a), sx);
                    let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_succ, (var a)))), sax,
                        ax_x, (var ih));
                    let e4 = (cong int_type, int_type, (decl core.int_succ), ax_x_a, axa_x,
                        (trans_chain int_type, ax_x_a,
                            [(call core.int_add, ax, x_a), (call order_laws.int_add_assoc, ax, (var x), (var a))],
                            [ax_ax, (cong int_type, int_type,
                                    (lam [_w: int_type]
                                        (call core.int_add, (call core.int_mul, (var a), (var x)), (var _w))),
                                    x_a, a_x, (call order_laws.int_add_comm, (var x), (var a)))],
                            [axa_x, (sym int_type, axa_x, ax_ax, (call order_laws.int_add_assoc, ax, (var a), (var x)))]));
                    let e6 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_succ, (var x)))),
                        ax_a, asx, (sym int_type, asx, ax_a, (call int_mul_succ_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_mul, sa, sx),
                        [(call core.int_add, sax, sa), (call int_mul_succ_right, sa, (var x))],
                        [(call core.int_add, ax_x, sa), e2],
                        [(call core.int_succ, ax_x_a), (call order_laws.int_add_succ_right, ax_x, (var a))],
                        [m4, e4],
                        [m5, (sym int_type, m5, m4, (call order_laws.int_add_succ_right, ax_a, (var x)))],
                        [(call core.int_add, asx, sx), e6])
                })
            });
            let hp = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_mul, (call core.int_succ, (var a)), (var x)),
                    (call core.int_add, (call core.int_mul, (var a), (var x)), (var x)));
                (lam [ih: ih_ty] {
                    let sa = (call core.int_succ, (var a));
                    let px = (call core.int_pred, (var x));
                    let nsa = (call core.int_neg, sa);
                    let na = (call core.int_neg, (var a));
                    let pna = (call core.int_pred, na);
                    let sax = (call core.int_mul, sa, (var x));
                    let ax = (call core.int_mul, (var a), (var x));
                    let ax_x = (call core.int_add, ax, (var x));
                    let ax_x_na = (call core.int_add, ax_x, na);
                    let x_na = (call core.int_add, (var x), na);
                    let na_x = (call core.int_add, na, (var x));
                    let ax_nax = (call core.int_add, ax, na_x);
                    let ax_na = (call core.int_add, ax, na);
                    let axna_x = (call core.int_add, ax_na, (var x));
                    let m5 = (call core.int_pred, axna_x);
                    let m6 = (call core.int_add, ax_na, px);
                    let apx = (call core.int_mul, (var a), px);
                    let e2 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (var _w), (call core.int_neg, (call core.int_succ, (var a))))),
                        sax, ax_x, (var ih));
                    let e3 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (call core.int_add, (call core.int_mul, (var a), (var x)), (var x)), (var _w))),
                        nsa, pna, (call order_laws.int_neg_succ, (var a)));
                    let e5 = (cong int_type, int_type, (decl core.int_pred), ax_x_na, axna_x,
                        (trans_chain int_type, ax_x_na,
                            [(call core.int_add, ax, x_na), (call order_laws.int_add_assoc, ax, (var x), na)],
                            [ax_nax, (cong int_type, int_type,
                                    (lam [_w: int_type]
                                        (call core.int_add, (call core.int_mul, (var a), (var x)), (var _w))),
                                    x_na, na_x, (call order_laws.int_add_comm, (var x), na))],
                            [axna_x, (sym int_type, axna_x, ax_nax, (call order_laws.int_add_assoc, ax, na, (var x)))]));
                    let congruence_proof_7 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_pred, (var x)))),
                        ax_na, apx, (sym int_type, apx, ax_na, (call int_mul_pred_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_mul, sa, px),
                        [(call core.int_add, sax, nsa), (call int_mul_pred_right, sa, (var x))],
                        [(call core.int_add, ax_x, nsa), e2], [(call core.int_add, ax_x, pna), e3],
                        [(call core.int_pred, ax_x_na), (call order_laws.int_add_pred_right, ax_x, na)],
                        [m5, e5],
                        [m6, (sym int_type, m6, m5, (call order_laws.int_add_pred_right, ax_na, (var x)))],
                        [(call core.int_add, apx, px), congruence_proof_7])
                })
            });
            (apply ind, motive, (refl int_type, (decl core.int_zero)), hs, hp)
        }
    }?;

    // 10. int_mul_pred_left : Π(a y : Int). Id Int (int_mul (int_pred a) y) (int_sub (int_mul a y) y)
    let int_mul_pred_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (call core.int_pred, (var a)), (var y)),
            (call core.int_sub, (call core.int_mul, (var a), (var y)), (var y)))
        := {
            let pa = (call core.int_pred, (var a));
            let spa = (call core.int_succ, pa);
            let pay = (call core.int_mul, pa, (var y));
            let pay_y = (call core.int_add, pay, (var y));
            let spay = (call core.int_mul, spa, (var y));
            let ay = (call core.int_mul, (var a), (var y));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (var y))), spa, (var a),
                (call order_laws.int_succ_pred, (var a)));
            (call order_laws.int_add_right_inv, pay, (var y), ay,
                (trans int_type, pay_y, spay, ay, (sym int_type, spay, pay_y, (call int_mul_succ_left, pa, (var y))), e2))
        }
    }?;

    // 11. int_mul_comm : Π(a y : Int). Id Int (int_mul a y) (int_mul y a)
    let int_mul_comm = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl order_laws.int_step_ind);
        [a: int_type]
        => (pi [y: int_type]
            (id int_type, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var y), (var a))))
        := {
            let h0 = (sym int_type, (call core.int_mul, (decl core.int_zero), (var a)), (decl core.int_zero),
                (call int_mul_zero_left, (var a)));
            let hs = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_mul, (var a), (var x)), (call core.int_mul, (var x), (var a))),
            ] {
                let sx = (call core.int_succ, (var x));
                let ax = (call core.int_mul, (var a), (var x));
                let xa = (call core.int_mul, (var x), (var a));
                let xa_a = (call core.int_add, xa, (var a));
                let rhs = (call core.int_mul, sx, (var a));
                (trans_chain int_type, (call core.int_mul, (var a), sx),
                    [(call core.int_add, ax, (var a)), (call int_mul_succ_right, (var a), (var x))],
                    [xa_a, (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (var a))), ax, xa, (var ih))],
                    [rhs, (sym int_type, rhs, xa_a, (call int_mul_succ_left, (var x), (var a)))])
            });
            let hp = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_mul, (var a), (var x)), (call core.int_mul, (var x), (var a))),
            ] {
                let px = (call core.int_pred, (var x));
                let ax = (call core.int_mul, (var a), (var x));
                let xa = (call core.int_mul, (var x), (var a));
                let xa_a = (call core.int_sub, xa, (var a));
                let rhs = (call core.int_mul, px, (var a));
                (trans_chain int_type, (call core.int_mul, (var a), px),
                    [(call core.int_sub, ax, (var a)), (call int_mul_pred_right, (var a), (var x))],
                    [xa_a, (cong int_type, int_type, (lam [_w: int_type] (call core.int_sub, (var _w), (var a))), ax, xa, (var ih))],
                    [rhs, (sym int_type, rhs, xa_a, (call int_mul_pred_left, (var x), (var a)))])
            });
            (apply ind,
                (lam [y: int_type]
                    (id int_type, (call core.int_mul, (var a), (var y)), (call core.int_mul, (var y), (var a)))),
                h0, hs, hp)
        }
    }?;

    // 12. int_mul_distrib_add_right : Π(a y z : Int). Id Int ((a + y) * z) ((a * z) + (y * z))
    let int_mul_distrib_add_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type]
        => (id int_type, (call core.int_mul, (call core.int_add, (var a), (var y)), (var z)),
            (call core.int_add, (call core.int_mul, (var a), (var z)), (call core.int_mul, (var y), (var z))))
        := {
            let ay = (call core.int_add, (var a), (var y));
            let za = (call core.int_mul, (var z), (var a));
            let zy = (call core.int_mul, (var z), (var y));
            let az = (call core.int_mul, (var a), (var z));
            let yz = (call core.int_mul, (var y), (var z));
            let e3 = (cong int_type, int_type,
                (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_mul, (var z), (var y)))), za,
                az, (call int_mul_comm, (var z), (var a)));
            let e4 = (cong int_type, int_type,
                (lam [_w: int_type] (call core.int_add, (call core.int_mul, (var a), (var z)), (var _w))), zy,
                yz, (call int_mul_comm, (var z), (var y)));
            (trans_chain int_type, (call core.int_mul, ay, (var z)),
                [(call core.int_mul, (var z), ay), (call int_mul_comm, ay, (var z))],
                [(call core.int_add, za, zy), (call int_mul_distrib_add, (var z), (var a), (var y))],
                [(call core.int_add, az, zy), e3], [(call core.int_add, az, yz), e4])
        }
    }?;

    // 13. int_double_mul : Π(a y : Int). Id Int (int_mul (int_double a) y) (int_double (int_mul a y))
    let int_double_mul = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (call core.int_double, (var a)), (var y)),
            (call core.int_double, (call core.int_mul, (var a), (var y))))
        := {
            let da = (call core.int_double, (var a));
            let aa = (call core.int_add, (var a), (var a));
            let ay = (call core.int_mul, (var a), (var y));
            let integer_sum_2 = (call core.int_add, ay, ay);
            let rhs = (call core.int_double, ay);
            let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (var y))), da, aa,
                (call order_laws.int_double_eq_add, (var a)));
            (trans_chain int_type, (call core.int_mul, da, (var y)), [(call core.int_mul, aa, (var y)), e1],
                [integer_sum_2, (call int_mul_distrib_add_right, (var a), (var a), (var y))],
                [rhs, (sym int_type, rhs, integer_sum_2, (call order_laws.int_double_eq_add, ay))])
        }
    }?;

    // 14. int_mul_nonneg_nat : Π(k m : Nat). Id Int (int_mul (NonNeg k) (NonNeg m)) (NonNeg (nat_mul k m))
    let int_mul_nonneg_nat = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [k: nat_type]
        => (pi [m: nat_type]
            (id int_type, (call core.int_mul, (call core.int_nonneg, (var k)), (call core.int_nonneg, (var m))),
                (call core.int_nonneg, (call core.nat_mul, (var k), (var m)))))
        := {
            let motive = (lam [j: nat_type]
                (pi [m: nat_type]
                    (id int_type, (call core.int_mul, (call core.int_nonneg, (var j)), (call core.int_nonneg, (var m))),
                        (call core.int_nonneg, (call core.nat_mul, (var j), (var m))))));
            let s_case = (lam [j: nat_type] {
                let ih_ty = (pi [m: nat_type]
                    (id int_type, (call core.int_mul, (call core.int_nonneg, (var j)), (call core.int_nonneg, (var m))),
                        (call core.int_nonneg, (call core.nat_mul, (var j), (var m)))));
                (lam [ih: ih_ty, m: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    let nm = (call core.int_nonneg, (var m));
                    let nj_nm = (call core.int_mul, nj, nm);
                    let jm = (call core.nat_mul, (var j), (var m));
                    let njm = (call core.int_nonneg, jm);
                    let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_nonneg, (var m)))),
                        nj_nm, njm, (apply (var ih), (var m)));
                    (trans_chain int_type, (call core.int_mul, (call core.int_nonneg, (call core.nat_succ, (var j))), nm),
                        [(call core.int_add, nj_nm, nm), (call int_mul_succ_left, nj, nm)],
                        [(call core.int_add, njm, nm), e2],
                        [(call core.int_add, nm, njm), (call order_laws.int_add_comm, njm, nm)],
                        [(call core.int_nonneg, (call core.nat_add, (var m), jm)), (call order_laws.int_add_nonneg_add, (var m), jm)])
                })
            });
            (apply nrec, motive, (lam [m: nat_type] (call int_mul_zero_left, (call core.int_nonneg, (var m)))), s_case,
                (var k))
        }
    }?;

    // 15. int_mul_le_mono_right : Π(a y z : Int). int_le int_zero z -> int_le a y -> int_le (a * z) (y * z)
    let int_mul_le_mono_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type]
        => {
            let result_type = (arrow (call core.int_le, (var a), (var y)),
                (call core.int_le, (call core.int_mul, (var a), (var z)), (call core.int_mul, (var y), (var z))));
            (arrow (call core.int_le, (decl core.int_zero), (var z)), result_type)
        }
        := (lam [hz: (call core.int_le, (decl core.int_zero), (var z)), hay: (call core.int_le, (var a), (var y))] {
            let witness_magnitude = (fst (var hz));
            let witness_nat = (fst (var hay));
            let nm = (call core.int_nonneg, witness_magnitude);
            let nk = (call core.int_nonneg, witness_nat);
            let z_nm = (call core.int_add, (decl core.int_zero), nm);
            let km = (call core.nat_mul, witness_nat, witness_magnitude);
            let nkm = (call core.int_nonneg, km);
            let az = (call core.int_mul, (var a), (var z));
            let nk_nm = (call core.int_mul, nk, nm);
            let nk_z = (call core.int_mul, nk, (var z));
            let integer_sum_2 = (call core.int_add, az, nk_z);
            let a_nk = (call core.int_add, (var a), nk);
            let m3 = (call core.int_mul, a_nk, (var z));
            let add_az = (lam [_w: int_type] (call core.int_add, (call core.int_mul, (var a), (var z)), (var _w)));
            let e1 = (cong int_type, int_type, add_az, nkm, nk_nm,
                (sym int_type, nk_nm, nkm, (call int_mul_nonneg_nat, witness_nat, witness_magnitude)));
            let e2 = (cong int_type, int_type, add_az, nk_nm, nk_z,
                (cong int_type, int_type,
                    (lam [_w: int_type] (call core.int_mul, (call core.int_nonneg, (fst (var hay))), (var _w))),
                    nm, (var z),
                    (trans int_type, nm, z_nm, (var z), (sym int_type, z_nm, nm, (call order_laws.int_add_zero_left, nm)),
                        (snd (var hz)))));
            (pair km,
                (trans_chain int_type, (call core.int_add, az, nkm), [(call core.int_add, az, nk_nm), e1], [integer_sum_2, e2],
                    [m3, (sym int_type, m3, integer_sum_2, (call int_mul_distrib_add_right, (var a), nk, (var z)))],
                    [(call core.int_mul, (var y), (var z)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (var z))), a_nk, (var y),
                            (snd (var hay)))]))
        })
    }?;

    // 16. int_mul_le_mono_left : Π(z a y : Int). int_le int_zero z -> int_le a y -> int_le (z * a) (z * y)
    let int_mul_le_mono_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [z: int_type, a: int_type, y: int_type]
        => {
            let result_type = (arrow (call core.int_le, (var a), (var y)),
                (call core.int_le, (call core.int_mul, (var z), (var a)), (call core.int_mul, (var z), (var y))));
            (arrow (call core.int_le, (decl core.int_zero), (var z)), result_type)
        }
        := (lam [hz: (call core.int_le, (decl core.int_zero), (var z)), hay: (call core.int_le, (var a), (var y))] {
            let yz = (call core.int_mul, (var y), (var z));
            let za = (call core.int_mul, (var z), (var a));
            let s1 = (call order_laws.int_le_subst_left, (call core.int_mul, (var a), (var z)), za, yz,
                (call int_mul_comm, (var a), (var z)),
                (call int_mul_le_mono_right, (var a), (var y), (var z), (var hz), (var hay)));
            (call order_laws.int_le_subst_right, za, yz, (call core.int_mul, (var z), (var y)),
                (call int_mul_comm, (var y), (var z)), s1)
        })
    }?;

    // 17. int_mul_monotone_pos : Π(a y z : Int). a <= y -> 1 <= z -> (a * z) <= (y * z)
    let int_mul_monotone_pos = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type]
        => {
            let result_type = (arrow (call core.int_le, (decl core.int_one), (var z)),
                (call core.int_le, (call core.int_mul, (var a), (var z)), (call core.int_mul, (var y), (var z))));
            (arrow (call core.int_le, (var a), (var y)), result_type)
        }
        := (lam [h1: (call core.int_le, (var a), (var y)), h2: (call core.int_le, (decl core.int_one), (var z))] {
            let one = (decl core.int_one);
            let z_le_one = (ascribe (call core.int_le, (decl core.int_zero), one),
                (pair (call core.nat_succ, (decl core.nat_zero)), (refl int_type, one)));
            (call int_mul_le_mono_right, (var a), (var y), (var z),
                (call order_laws.int_le_trans, (decl core.int_zero), one, (var z), z_le_one, (var h2)),
                (var h1))
        })
    }?;

    // 18. int_mul_antitone_neg : Π(a y z : Int). a <= y -> z <= -1 -> (y * z) <= (a * z)
    let int_mul_antitone_neg = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type]
        => {
            let result_type = (arrow (call core.int_le, (var z), (decl core.int_neg_one)),
                (call core.int_le, (call core.int_mul, (var y), (var z)), (call core.int_mul, (var a), (var z))));
            (arrow (call core.int_le, (var a), (var y)), result_type)
        }
        := (lam [
            h1: (call core.int_le, (var a), (var y)),
            h2: (call core.int_le, (var z), (decl core.int_neg_one)),
        ] {
            let zero = (decl core.int_zero);
            let m1_le_0 = (ascribe (call core.int_le, (decl core.int_neg_one), zero),
                (pair (call core.nat_succ, (decl core.nat_zero)), (refl int_type, zero)));
            let nz = (call core.int_neg, (var z));
            let sub_step = (call order_laws.int_sub_le_antitone, zero, (var z), zero,
                (call order_laws.int_le_trans, (var z), (decl core.int_neg_one), zero, (var h2), m1_le_0));
            let zero_le_nz = (call order_laws.int_le_subst_right, zero, (call core.int_sub, zero, (var z)), nz,
                (call order_laws.int_add_zero_left, nz), sub_step);
            let _ = (call core.int_sub, zero, zero);
            let az = (call core.int_mul, (var a), (var z));
            let yz = (call core.int_mul, (var y), (var z));
            let y_nz = (call core.int_mul, (var y), nz);
            let naz = (call core.int_neg, az);
            let nyz = (call core.int_neg, yz);
            let s1 = (call order_laws.int_le_subst_left, (call core.int_mul, (var a), nz), naz, y_nz,
                (call int_mul_neg_right, (var a), (var z)),
                (call int_mul_le_mono_right, (var a), (var y), nz, zero_le_nz, (var h1)));
            let flip = (call order_laws.int_sub_le_antitone, zero, naz, nyz,
                (call order_laws.int_le_subst_right, naz, y_nz, nyz, (call int_mul_neg_right, (var y), (var z)), s1));
            let sub_nyz = (call core.int_sub, zero, nyz);
            let sub_naz = (call core.int_sub, zero, naz);
            let nnyz = (call core.int_neg, nyz);
            let nnaz = (call core.int_neg, naz);
            let s3 = (call order_laws.int_le_subst_left, sub_nyz, yz, sub_naz,
                (trans int_type, sub_nyz, nnyz, yz, (call order_laws.int_add_zero_left, nnyz),
                    (call order_laws.int_neg_neg, yz)),
                flip);
            (call order_laws.int_le_subst_right, yz, sub_naz, az,
                (trans int_type, sub_naz, nnaz, az, (call order_laws.int_add_zero_left, nnaz),
                    (call order_laws.int_neg_neg, az)),
                s3)
        })
    }?;

    // 19. int_mul_neg_left : Π(a y : Int). Id Int (int_mul (int_neg a) y) (int_neg (int_mul a y))
    let int_mul_neg_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_mul, (call core.int_neg, (var a)), (var y)),
            (call core.int_neg, (call core.int_mul, (var a), (var y))))
        := {
            let na = (call core.int_neg, (var a));
            let e3 = (cong int_type, int_type, (decl core.int_neg), (call core.int_mul, (var y), (var a)),
                (call core.int_mul, (var a), (var y)), (call int_mul_comm, (var y), (var a)));
            (trans_chain int_type, (call core.int_mul, na, (var y)),
                [(call core.int_mul, (var y), na), (call int_mul_comm, na, (var y))],
                [(call core.int_neg, (call core.int_mul, (var y), (var a))), (call int_mul_neg_right, (var y), (var a))],
                [(call core.int_neg, (call core.int_mul, (var a), (var y))), e3])
        }
    }?;

    // 20. int_mul_assoc : Π(a y z : Int). Id Int (int_mul (int_mul a y) z) (int_mul a (int_mul y z))
    let int_mul_assoc = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl order_laws.int_step_ind);
        [a: int_type, y: int_type, z: int_type]
        => (id int_type, (call core.int_mul, (call core.int_mul, (var a), (var y)), (var z)),
            (call core.int_mul, (var a), (call core.int_mul, (var y), (var z))))
        := {
            let left_term = (var a);
            let right_term = (var y);
            let motive = (lam [w: int_type] {
                let a1 = (shift left_term, 0, 1);
                let shifted_term_1 = (shift right_term, 0, 1);
                (id int_type, (call core.int_mul, (call core.int_mul, a1, shifted_term_1), (var w)),
                    (call core.int_mul, a1, (call core.int_mul, shifted_term_1, (var w))))
            });
            let zero = (decl core.int_zero);
            let ay = (call core.int_mul, left_term, right_term);
            let h0 = {
                let s1 = zero;
                let s2 = (call core.int_mul, left_term, zero);
                let e3 = (cong int_type, int_type, (lam [_v: int_type] (call core.int_mul, (shift left_term, 0, 1), (var _v))), zero,
                    (call core.int_mul, right_term, zero),
                    (sym int_type, (call core.int_mul, right_term, zero), zero, (call int_mul_zero_right, right_term)));
                (trans_chain int_type, (call core.int_mul, ay, zero), [s1, (call int_mul_zero_right, ay)],
                    [s2, (sym int_type, s2, s1, (call int_mul_zero_right, left_term))],
                    [(call core.int_mul, left_term, (call core.int_mul, right_term, zero)), e3])
            };
            let hs = (lam [w: int_type] {
                let a1 = (shift left_term, 0, 1);
                let shifted_term_1 = (shift right_term, 0, 1);
                let ih_ty = (id int_type, (call core.int_mul, (call core.int_mul, a1, shifted_term_1), (var w)),
                    (call core.int_mul, a1, (call core.int_mul, shifted_term_1, (var w))));
                (lam [ih: ih_ty] {
                    let a2 = (shift left_term, 0, 2);
                    let y2 = (shift right_term, 0, 2);
                    let integer_product_2 = (call core.int_mul, a2, y2);
                    let yw = (call core.int_mul, y2, (var w));
                    let sw = (call core.int_succ, (var w));
                    let s2 = (call core.int_add, (call core.int_mul, a2, yw), integer_product_2);
                    let s3 = (call core.int_mul, a2, (call core.int_add, yw, y2));
                    let e2 = (cong int_type, int_type, (lam [_v: int_type] (call core.int_add, (var _v), (shift integer_product_2, 0, 1))),
                        (call core.int_mul, integer_product_2, (var w)), (call core.int_mul, a2, yw), (var ih));
                    let e4 = (cong int_type, int_type, (lam [_v: int_type] (call core.int_mul, (shift a2, 0, 1), (var _v))),
                        (call core.int_add, yw, y2), (call core.int_mul, y2, sw),
                        (sym int_type, (call core.int_mul, y2, sw), (call core.int_add, yw, y2), (call int_mul_succ_right, y2, (var w))));
                    (trans_chain int_type, (call core.int_mul, integer_product_2, sw),
                        [(call core.int_add, (call core.int_mul, integer_product_2, (var w)), integer_product_2), (call int_mul_succ_right, integer_product_2, (var w))],
                        [s2, e2], [s3, (sym int_type, s3, s2, (call int_mul_distrib_add, a2, yw, y2))],
                        [(call core.int_mul, a2, (call core.int_mul, y2, sw)), e4])
                })
            });
            let hp = (lam [w: int_type] {
                let a1 = (shift left_term, 0, 1);
                let shifted_term_1 = (shift right_term, 0, 1);
                let ih_ty = (id int_type, (call core.int_mul, (call core.int_mul, a1, shifted_term_1), (var w)),
                    (call core.int_mul, a1, (call core.int_mul, shifted_term_1, (var w))));
                (lam [ih: ih_ty] {
                    let a2 = (shift left_term, 0, 2);
                    let y2 = (shift right_term, 0, 2);
                    let integer_product_2 = (call core.int_mul, a2, y2);
                    let yw = (call core.int_mul, y2, (var w));
                    let pw = (call core.int_pred, (var w));
                    let integer_negation_2 = (call core.int_neg, y2);
                    let neg_ay2 = (call core.int_neg, integer_product_2);
                    let a_ny2 = (call core.int_mul, a2, integer_negation_2);
                    let s3 = (call core.int_add, (call core.int_mul, a2, yw), a_ny2);
                    let s4 = (call core.int_mul, a2, (call core.int_add, yw, integer_negation_2));
                    let e2 = (cong int_type, int_type, (lam [_v: int_type] (call core.int_add, (var _v), (shift neg_ay2, 0, 1))),
                        (call core.int_mul, integer_product_2, (var w)), (call core.int_mul, a2, yw), (var ih));
                    let e3 = (cong int_type, int_type,
                        (lam [_v: int_type]
                            (call core.int_add, (shift (call core.int_mul, a2, yw), 0, 1), (var _v))),
                        neg_ay2, a_ny2, (sym int_type, a_ny2, neg_ay2, (call int_mul_neg_right, a2, y2)));
                    let e5 = (cong int_type, int_type, (lam [_v: int_type] (call core.int_mul, (shift a2, 0, 1), (var _v))),
                        (call core.int_add, yw, integer_negation_2), (call core.int_mul, y2, pw),
                        (sym int_type, (call core.int_mul, y2, pw), (call core.int_add, yw, integer_negation_2),
                            (call int_mul_pred_right, y2, (var w))));
                    (trans_chain int_type, (call core.int_mul, integer_product_2, pw),
                        [(call core.int_add, (call core.int_mul, integer_product_2, (var w)), neg_ay2), (call int_mul_pred_right, integer_product_2, (var w))],
                        [(call core.int_add, (call core.int_mul, a2, yw), neg_ay2), e2], [s3, e3],
                        [s4, (sym int_type, s4, s3, (call int_mul_distrib_add, a2, yw, integer_negation_2))],
                        [(call core.int_mul, a2, (call core.int_mul, y2, pw)), e5])
                })
            });
            (apply ind, motive, h0, hs, hp, (var z))
        }
    }?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one =
        |builder: &Builder<'_>, left_term: TermHandle, right_term: TermHandle, h_lt: TermHandle| {
            let int_type = builder.c0(core.int);
            let one = builder.c0(core.int_one);
            let neg_one = builder.app1(core.int_neg, one);
            let x1 = builder.app2(core.int_add, left_term, one);
            let x1_le_y = builder.apps(
                builder.c0(order_laws.int_lt_to_add_one_le),
                &[left_term, right_term, h_lt],
            );
            let added = builder.apps(
                builder.c0(order_laws.int_add_monotone),
                &[x1, right_term, neg_one, x1_le_y],
            );
            let integer_sum_0 = builder.app2(core.int_add, x1, neg_one);
            let s1 = builder.app2(
                core.int_add,
                left_term,
                builder.app2(core.int_add, one, neg_one),
            );
            let s2 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
            let e1 = builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[left_term, one, neg_one],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                builder.lam("t", int_type, |builder| {
                    builder.app2(
                        core.int_add,
                        builder.shift(left_term, 0, 1),
                        builder.var("t"),
                    )
                }),
                builder.app2(core.int_add, one, neg_one),
                builder.c0(core.int_zero),
                builder.app1(order_laws.int_add_neg_right, one),
            );
            let e3 = builder.app1(order_laws.int_add_zero_right, left_term);
            let lhs_eq = builder.trans_chain(
                int_type,
                integer_sum_0,
                &[(s1, e1), (s2, e2), (left_term, e3)],
            );
            builder.apps(
                builder.c0(order_laws.int_le_subst_left),
                &[
                    integer_sum_0,
                    left_term,
                    builder.app2(core.int_sub, right_term, one),
                    lhs_eq,
                    added,
                ],
            )
        };

    // Helper: from `z < 0` derive `z <= -1`.
    let lt_zero_to_le_neg_one =
        |builder: &Builder<'_>, factor_term: TermHandle, h_lt: TermHandle| {
            let zero = builder.c0(core.int_zero);
            let one = builder.c0(core.int_one);
            let m1 = builder.c0(core.int_neg_one);
            let z_le_sub = lt_to_le_sub_one(builder, factor_term, zero, h_lt);
            let sub_0_1 = builder.app2(core.int_sub, zero, one);
            let eq_m1 = builder.app1(
                order_laws.int_add_zero_left,
                builder.app1(core.int_neg, one),
            );
            builder.apps(
                builder.c0(order_laws.int_le_subst_right),
                &[factor_term, sub_0_1, m1, eq_m1, z_le_sub],
            )
        };

    // Helper: from `x <= y` and `z <= -1` derive `z * y <= z * x`.
    let mul_antitone_left = |builder: &Builder<'_>,
                             factor_term: TermHandle,
                             left_term: TermHandle,
                             right_term: TermHandle,
                             h_xy: TermHandle,
                             h_z: TermHandle| {
        let yz_le_xz = builder.apps(
            builder.c0(int_mul_antitone_neg),
            &[left_term, right_term, factor_term, h_xy, h_z],
        );
        let s1 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[
                builder.app2(core.int_mul, right_term, factor_term),
                builder.app2(core.int_mul, factor_term, right_term),
                builder.app2(core.int_mul, left_term, factor_term),
                builder.app2(int_mul_comm, right_term, factor_term),
                yz_le_xz,
            ],
        );
        builder.apps(
            builder.c0(order_laws.int_le_subst_right),
            &[
                builder.app2(core.int_mul, factor_term, right_term),
                builder.app2(core.int_mul, left_term, factor_term),
                builder.app2(core.int_mul, factor_term, left_term),
                builder.app2(int_mul_comm, left_term, factor_term),
                s1,
            ],
        )
    };

    // 21. int_mul_interval_lower :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       c <= al*bl -> c <= al*bh -> c <= ah*bl -> c <= ah*bh -> c <= a*b
    let int_mul_interval_lower = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            al: int_type,
            ah: int_type,
            bl: int_type,
            bh: int_type,
            c: int_type,
            hal: (call core.int_le, (var al), (var a)),
            hah: (call core.int_le, (var a), (var ah)),
            hbl: (call core.int_le, (var bl), (var b)),
            hbh: (call core.int_le, (var b), (var bh)),
            hll: (call core.int_le, (var c), (call core.int_mul, (var al), (var bl))),
            hlh: (call core.int_le, (var c), (call core.int_mul, (var al), (var bh))),
            hhl: (call core.int_le, (var c), (call core.int_mul, (var ah), (var bl))),
            hhh: (call core.int_le, (var c), (call core.int_mul, (var ah), (var bh))),
        ]
        => (call core.int_le, (var c), (call core.int_mul, (var a), (var b)))
        := {
            let bb = (var b);
            let target = (call core.int_le, (var c), (call core.int_mul, (var a), bb));
            (expr super::div::int_le_or_lt_elim(
                                                                            builder,
                                                                            core,
                                                                            order_laws,
                                                                            kernel_term!(builder, (decl core.int_zero)),
                                                                            bb,
                                                                            target,
                                                                            |builder, h_0_le_b| {
                                                                                let al = kernel_term!(builder, (var al));
                                                                                let target = kernel_term!(builder, (call core.int_le, (var c), (call core.int_mul, (var a), (var b))));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    kernel_term!(builder, (decl core.int_zero)),
                                                                                    al,
                                                                                    target,
                                                                                    |builder, h_0_le_al| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let al = kernel_term!(builder, (var al));
                                                                                        let bl = kernel_term!(builder, (var bl));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let h0b = kernel_term!(builder, (shift h_0_le_b, 0, 2));
                                                                                        let al_bl_le_al_b = kernel_term!(builder, (call int_mul_le_mono_left, al, bl, bb, h_0_le_al, (var hbl)));
                                                                                        let al_b_le_a_b = kernel_term!(builder, (call int_mul_le_mono_right, al, left_term, bb, h0b, (var hal)));
                                                                                        let c_le_alb = kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, al, bl), (call core.int_mul, al, bb), (var hll),
    al_bl_le_al_b));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, al, bb), (call core.int_mul, left_term, bb), c_le_alb,
    al_b_le_a_b))
                                                                                    },
                                                                                    |builder, h_al_lt_0| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let al = kernel_term!(builder, (var al));
                                                                                        let bh = kernel_term!(builder, (var bh));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let h0b = kernel_term!(builder, (shift h_0_le_b, 0, 2));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(builder, al, h_al_lt_0);
                                                                                        let al_bh_le_al_b = mul_antitone_left(builder, al, bb, bh, kernel_term!(builder, (var hbh)), al_le_m1);
                                                                                        let al_b_le_a_b = kernel_term!(builder, (call int_mul_le_mono_right, al, left_term, bb, h0b, (var hal)));
                                                                                        let c_le_alb = kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, al, bh), (call core.int_mul, al, bb), (var hlh),
    al_bh_le_al_b));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, al, bb), (call core.int_mul, left_term, bb), c_le_alb,
    al_b_le_a_b))
                                                                                    },
                                                                                )
                                                                            },
                                                                            |builder, h_b_lt_0| {
                                                                                let ah = kernel_term!(builder, (var ah));
                                                                                let target = kernel_term!(builder, (call core.int_le, (var c), (call core.int_mul, (var a), (var b))));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    kernel_term!(builder, (decl core.int_zero)),
                                                                                    ah,
                                                                                    target,
                                                                                    |builder, h_0_le_ah| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let ah = kernel_term!(builder, (var ah));
                                                                                        let bl = kernel_term!(builder, (var bl));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, kernel_term!(builder, (shift h_b_lt_0, 0, 2)));
                                                                                        let ah_bl_le_ah_b = kernel_term!(builder, (call int_mul_le_mono_left, ah, bl, bb, h_0_le_ah, (var hbl)));
                                                                                        let ah_b_le_a_b = kernel_term!(builder, (call int_mul_antitone_neg, left_term, ah, bb, (var hah), b_le_m1));
                                                                                        let c_le_ahb = kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, ah, bl), (call core.int_mul, ah, bb), (var hhl),
    ah_bl_le_ah_b));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, ah, bb), (call core.int_mul, left_term, bb), c_le_ahb,
    ah_b_le_a_b))
                                                                                    },
                                                                                    |builder, h_ah_lt_0| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let ah = kernel_term!(builder, (var ah));
                                                                                        let bh = kernel_term!(builder, (var bh));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, kernel_term!(builder, (shift h_b_lt_0, 0, 2)));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(builder, ah, h_ah_lt_0);
                                                                                        let ah_bh_le_ah_b = mul_antitone_left(builder, ah, bb, bh, kernel_term!(builder, (var hbh)), ah_le_m1);
                                                                                        let ah_b_le_a_b = kernel_term!(builder, (call int_mul_antitone_neg, left_term, ah, bb, (var hah), b_le_m1));
                                                                                        let c_le_ahb = kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, ah, bh), (call core.int_mul, ah, bb), (var hhh),
    ah_bh_le_ah_b));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, cc, (call core.int_mul, ah, bb), (call core.int_mul, left_term, bb), c_le_ahb,
    ah_b_le_a_b))
                                                                                    },
                                                                                )
                                                                            },
                                                                        ))
        }
    }?;

    // 22. int_mul_interval_upper :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       al*bl <= c -> al*bh <= c -> ah*bl <= c -> ah*bh <= c -> a*b <= c
    let int_mul_interval_upper = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            al: int_type,
            ah: int_type,
            bl: int_type,
            bh: int_type,
            c: int_type,
            hal: (call core.int_le, (var al), (var a)),
            hah: (call core.int_le, (var a), (var ah)),
            hbl: (call core.int_le, (var bl), (var b)),
            hbh: (call core.int_le, (var b), (var bh)),
            hll: (call core.int_le, (call core.int_mul, (var al), (var bl)), (var c)),
            hlh: (call core.int_le, (call core.int_mul, (var al), (var bh)), (var c)),
            hhl: (call core.int_le, (call core.int_mul, (var ah), (var bl)), (var c)),
            hhh: (call core.int_le, (call core.int_mul, (var ah), (var bh)), (var c)),
        ]
        => (call core.int_le, (call core.int_mul, (var a), (var b)), (var c))
        := {
            let bb = (var b);
            let target = (call core.int_le, (call core.int_mul, (var a), bb), (var c));
            (expr super::div::int_le_or_lt_elim(
                                                                            builder,
                                                                            core,
                                                                            order_laws,
                                                                            kernel_term!(builder, (decl core.int_zero)),
                                                                            bb,
                                                                            target,
                                                                            |builder, h_0_le_b| {
                                                                                let ah = kernel_term!(builder, (var ah));
                                                                                let target = kernel_term!(builder, (call core.int_le, (call core.int_mul, (var a), (var b)), (var c)));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    kernel_term!(builder, (decl core.int_zero)),
                                                                                    ah,
                                                                                    target,
                                                                                    |builder, h_0_le_ah| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let ah = kernel_term!(builder, (var ah));
                                                                                        let bh = kernel_term!(builder, (var bh));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let h0b = kernel_term!(builder, (shift h_0_le_b, 0, 2));
                                                                                        let a_b_le_ah_b = kernel_term!(builder, (call int_mul_le_mono_right, left_term, ah, bb, h0b, (var hah)));
                                                                                        let ah_b_le_ah_bh = kernel_term!(builder, (call int_mul_le_mono_left, ah, bb, bh, h_0_le_ah, (var hbh)));
                                                                                        let ab_le_ahbh = kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, ah, bb),
    (call core.int_mul, ah, bh), a_b_le_ah_b, ah_b_le_ah_bh));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, ah, bh), cc, ab_le_ahbh,
    (var hhh)))
                                                                                    },
                                                                                    |builder, h_ah_lt_0| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let ah = kernel_term!(builder, (var ah));
                                                                                        let bl = kernel_term!(builder, (var bl));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let h0b = kernel_term!(builder, (shift h_0_le_b, 0, 2));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(builder, ah, h_ah_lt_0);
                                                                                        let a_b_le_ah_b = kernel_term!(builder, (call int_mul_le_mono_right, left_term, ah, bb, h0b, (var hah)));
                                                                                        let ah_b_le_ah_bl = mul_antitone_left(builder, ah, bl, bb, kernel_term!(builder, (var hbl)), ah_le_m1);
                                                                                        let ab_le_ahbl = kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, ah, bb),
    (call core.int_mul, ah, bl), a_b_le_ah_b, ah_b_le_ah_bl));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, ah, bl), cc, ab_le_ahbl,
    (var hhl)))
                                                                                    },
                                                                                )
                                                                            },
                                                                            |builder, h_b_lt_0| {
                                                                                let al = kernel_term!(builder, (var al));
                                                                                let target = kernel_term!(builder, (call core.int_le, (call core.int_mul, (var a), (var b)), (var c)));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    kernel_term!(builder, (decl core.int_zero)),
                                                                                    al,
                                                                                    target,
                                                                                    |builder, h_0_le_al| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let al = kernel_term!(builder, (var al));
                                                                                        let bh = kernel_term!(builder, (var bh));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, kernel_term!(builder, (shift h_b_lt_0, 0, 2)));
                                                                                        let a_b_le_al_b = kernel_term!(builder, (call int_mul_antitone_neg, al, left_term, bb, (var hal), b_le_m1));
                                                                                        let al_b_le_al_bh = kernel_term!(builder, (call int_mul_le_mono_left, al, bb, bh, h_0_le_al, (var hbh)));
                                                                                        let ab_le_albh = kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, al, bb),
    (call core.int_mul, al, bh), a_b_le_al_b, al_b_le_al_bh));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, al, bh), cc, ab_le_albh,
    (var hlh)))
                                                                                    },
                                                                                    |builder, h_al_lt_0| {
                                                                                        let left_term = kernel_term!(builder, (var a));
                                                                                        let bb = kernel_term!(builder, (var b));
                                                                                        let al = kernel_term!(builder, (var al));
                                                                                        let bl = kernel_term!(builder, (var bl));
                                                                                        let cc = kernel_term!(builder, (var c));
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, kernel_term!(builder, (shift h_b_lt_0, 0, 2)));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(builder, al, h_al_lt_0);
                                                                                        let a_b_le_al_b = kernel_term!(builder, (call int_mul_antitone_neg, al, left_term, bb, (var hal), b_le_m1));
                                                                                        let al_b_le_al_bl = mul_antitone_left(builder, al, bl, bb, kernel_term!(builder, (var hbl)), al_le_m1);
                                                                                        let ab_le_albl = kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, al, bb),
    (call core.int_mul, al, bl), a_b_le_al_b, al_b_le_al_bl));
                                                                                        kernel_term!(builder, (call order_laws.int_le_trans, (call core.int_mul, left_term, bb), (call core.int_mul, al, bl), cc, ab_le_albl,
    (var hll)))
                                                                                    },
                                                                                )
                                                                            },
                                                                        ))
        }
    }?;

    // 23. int_mul_step_double :
    //     Π(a b r ah rh : Int). Id Int (int_double ah) a -> Id Int (int_double rh) r ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_mul a b) r
    let int_mul_step_double = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            r: int_type,
            ah: int_type,
            rh: int_type,
            ea: (id int_type, (call core.int_double, (var ah)), (var a)),
            er: (id int_type, (call core.int_double, (var rh)), (var r)),
            eh: (id int_type, (call core.int_mul, (var ah), (var b)), (var rh)),
        ]
        => (id int_type, (call core.int_mul, (var a), (var b)), (var r))
        := {
            let bb = (var b);
            let dah = (call core.int_double, (var ah));
            let ahb = (call core.int_mul, (var ah), bb);
            let congruence_proof_01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_mul, (var t), (shift bb, 0, 1))), (var a), dah,
                (sym int_type, dah, (var a), (var ea)));
            (trans_chain int_type, (call core.int_mul, (var a), bb), [(call core.int_mul, dah, bb), congruence_proof_01],
                [(call core.int_double, ahb), (call int_double_mul, (var ah), bb)],
                [(call core.int_double, (var rh)), (cong int_type, int_type, (decl core.int_double), ahb, (var rh), (var eh))],
                [(var r), (var er)])
        }
    }?;

    // 24. int_mul_step_odd :
    //     Π(a b r ah rh drh : Int). Id Int (int_odd ah) a -> Id Int (int_double rh) drh ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_add drh b) r -> Id Int (int_mul a b) r
    let int_mul_step_odd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            b: int_type,
            r: int_type,
            ah: int_type,
            rh: int_type,
            drh: int_type,
            ea: (id int_type, (call core.int_odd, (var ah)), (var a)),
            ed: (id int_type, (call core.int_double, (var rh)), (var drh)),
            eh: (id int_type, (call core.int_mul, (var ah), (var b)), (var rh)),
            er: (id int_type, (call core.int_add, (var drh), (var b)), (var r)),
        ]
        => (id int_type, (call core.int_mul, (var a), (var b)), (var r))
        := {
            let bb = (var b);
            let one = (decl core.int_one);
            let oah = (call core.int_odd, (var ah));
            let dah = (call core.int_double, (var ah));
            let dah1 = (call core.int_add, dah, one);
            let ahb = (call core.int_mul, (var ah), bb);
            let dah_b = (call core.int_mul, dah, bb);
            let one_b = (call core.int_mul, one, bb);
            let d_ahb = (call core.int_double, ahb);
            let d_rh = (call core.int_double, (var rh));
            let congruence_proof_01 = (cong int_type, int_type, (lam [t: int_type] (call core.int_mul, (var t), (shift bb, 0, 1))), (var a), oah,
                (sym int_type, oah, (var a), (var ea)));
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_mul, (var t), (shift bb, 0, 1))), oah, dah1,
                (call order_laws.int_odd_eq_add, (var ah)));
            let congruence_proof_34 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift one_b, 0, 1))), dah_b, d_ahb,
                (call int_double_mul, (var ah), bb));
            let congruence_proof_45 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift d_ahb, 0, 1), (var t))), one_b, bb,
                (call int_mul_one_left, bb));
            let congruence_proof_56 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift bb, 0, 1))), d_ahb, d_rh,
                (cong int_type, int_type, (decl core.int_double), ahb, (var rh), (var eh)));
            (trans_chain int_type, (call core.int_mul, (var a), bb), [(call core.int_mul, oah, bb), congruence_proof_01],
                [(call core.int_mul, dah1, bb), e12],
                [(call core.int_add, dah_b, one_b), (call int_mul_distrib_add_right, dah, one, bb)],
                [(call core.int_add, d_ahb, one_b), congruence_proof_34], [(call core.int_add, d_ahb, bb), congruence_proof_45],
                [(call core.int_add, d_rh, bb), congruence_proof_56],
                [(call core.int_add, (var drh), bb), (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift bb, 0, 1))), d_rh, (var drh),
                        (var ed))],
                [(var r), (var er)])
        }
    }?;

    // int_double_mul_step : Π(a b r : Int). Id Int (int_mul a b) r -> Id Int (int_mul (int_double a) b) (int_double r)
    let int_double_mul_step = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            r: int_type,
            h: (id int_type, (call core.int_mul, (var a), (var y)), (var r)),
        ]
        => (id int_type, (call core.int_mul, (call core.int_double, (var a)), (var y)), (call core.int_double, (var r)))
        := {
            let ay = (call core.int_mul, (var a), (var y));
            (trans int_type, (call core.int_mul, (call core.int_double, (var a)), (var y)), (call core.int_double, ay),
                (call core.int_double, (var r)), (call int_double_mul, (var a), (var y)),
                (cong int_type, int_type, (decl core.int_double), ay, (var r), (var h)))
        }
    }?;

    Some(IntegerMulLaws {
        int_mul_zero_right,
        int_mul_succ_right,
        int_mul_pred_right,
        int_mul_zero_left,
        int_mul_one_right,
        int_mul_one_left,
        int_mul_distrib_add,
        int_mul_neg_right,
        int_mul_succ_left,
        int_mul_pred_left,
        int_mul_comm,
        int_mul_distrib_add_right,
        int_double_mul,
        int_mul_nonneg_nat,
        int_mul_le_mono_right,
        int_mul_le_mono_left,
        int_mul_monotone_pos,
        int_mul_antitone_neg,
        int_mul_neg_left,
        int_mul_assoc,
        int_mul_interval_lower,
        int_mul_interval_upper,
        int_mul_step_double,
        int_mul_step_odd,
        int_double_mul_step,
    })
}
